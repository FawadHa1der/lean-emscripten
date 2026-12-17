import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Encoding.Hash
import LeanEmscripten.Config
import LeanEmscripten.Process
import LeanEmscripten.Settings
import LeanEmscripten.Cmdline
import LeanEmscripten.Cache
import LeanEmscripten.AbiFingerprint
import LeanEmscripten.SysIO

namespace LeanEmscripten

/-!
# Complete Pure Lean Port Manager & Per-Port Builder (`LeanEmscripten.Ports`)

Exact Pure Lean 4 port of Emscripten 7.0.3's `tools/ports/` subsystem for all 26 official ports
plus custom `EMCC_LOCAL_PORTS` overrides:
- Exact upstream archive URLs, SHA-512 verification (via native `Encoding.sha512Hex`), and archive subdirs
- Per-port pre-generated config header copies from `EMSCRIPTEN_ROOT/tools/ports/<port>/`
- Per-port header install roots, target subdirs, and `pkg-config` `.pc` generation
- Per-port explicit source lists, exclusion lists, pthreads vs non-pthreads backends, and `-D`/`-I`/`-W` flags
- On-demand compilation via ONLY LLVM `clang`/`clang++` + `llvm-ar` (zero Python!)
-/

/-- Metadata & build recipe for an Emscripten port (mirrors `tools/ports/*.py`). -/
structure PortSpec where
  name                : String
  description         : String
  url                 : String := ""
  sha512              : String := ""
  subdir              : String := ""
  deps                : Array String := #[]
  optionKeys          : Array String := #[]
  cflags              : Array String := #[]
  libName             : String := ""
  headerOnly          : Bool := false
  hasMtVariant        : Bool := false
  jsLibs              : Array String := #[]
  -- Real per-port build recipe fields
  configCopies        : Array (String × String) := #[]  -- (relFromToolsPorts, relDestInSourceDir)
  headerSrcSubdir     : String := ""                    -- relative to sourceDir (`""` = root)
  headerInstallTarget : String := ""                    -- relative to `<sysroot>/include` (`""` = root)
  srcSubdir           : String := ""                    -- relative to sourceDir (`""` = root)
  explicitSrcs        : Array String := #[]             -- relative to `srcRoot` (if non-empty, overrides scan)
  pthreadSrcs         : Array String := #[]             -- appended when PTHREADS=1
  nonPthreadSrcs      : Array String := #[]             -- appended when PTHREADS=0
  excludeFiles        : Array String := #[]             -- basenames (with or without `.c`/`.cpp`) to skip
  excludeDirs         : Array String := #[]             -- directory names to skip
  buildFlags          : Array String := #[]             -- per-port compile flags (`-D...`, `-Wno-...`, etc.)
  pthreadFlags        : Array String := #[]
  nonPthreadFlags     : Array String := #[]
  extraIncludeSubdirs : Array String := #[]             -- relative to `sourceDir`
  sysrootIncludeDirs  : Array String := #[]             -- relative to `<sysroot>/include` (added to `-isystem`/`-I`)
  pkgConfigName       : String := ""
  pkgConfigVersion    : String := ""
  pkgConfigFlags      : String := ""
  deriving Repr, Inhabited

/-- Complete catalog of all 26 official upstream Emscripten 7.0.3 ports with real build recipes. -/
def allOfficialPorts : Array PortSpec := #[
  { name := "zlib", description := "zlib compression library",
    url := "https://github.com/madler/zlib/archive/refs/tags/v1.4.tar.gz",
    sha512 := "67f3ce120210a69aa05cece6f76d5f45b50d947c095169f0d699732d0182d7d04aec1af56a3fc6bbcc2af91a57e099cd73980b17f7d96ad90aeabbeaafbf1cbc",
    subdir := "zlib-1.4",
    libName := "libz.a", cflags := #["-sUSE_ZLIB=1"],
    configCopies := #[("zlib/zconf.h", "zconf.h")],
    explicitSrcs := #[
      "adler32.c", "compress.c", "crc32.c", "deflate.c", "gzclose.c", "gzlib.c",
      "gzread.c", "gzwrite.c", "infback.c", "inffast.c", "inflate.c", "inftrees.c",
      "trees.c", "uncompr.c", "zutil.c"
    ],
    buildFlags := #["-Wno-deprecated-non-prototype"],
    pkgConfigName := "zlib", pkgConfigVersion := "1.4", pkgConfigFlags := "-sUSE_ZLIB" },

  { name := "libpng", description := "libpng PNG image library",
    url := "https://storage.googleapis.com/webassembly/emscripten-ports/libpng-1.6.59.tar.gz",
    sha512 := "e14302d87864432d747896e3944a6416d4b5f3059f538cfe615ddbe1d0084d4a02d4df3ef2761b02c839858625bed57d873198792c3583029c619e1cf8c4561b",
    subdir := "libpng-1.6.59",
    deps := #["zlib"], libName := "libpng.a", hasMtVariant := true, cflags := #["-sUSE_LIBPNG=1"],
    configCopies := #[("libpng/pnglibconf.h", "pnglibconf.h")],
    excludeFiles := #["pngtest.c", "pngtest"],
    excludeDirs := #["scripts", "contrib", "tests", "ci"],
    pkgConfigName := "libpng", pkgConfigVersion := "1.6.59", pkgConfigFlags := "-sUSE_LIBPNG" },

  { name := "libjpeg", description := "libjpeg JPEG image library",
    url := "https://storage.googleapis.com/webassembly/emscripten-ports/jpegsrc.v9f.tar.gz",
    sha512 := "7f733d79cf176c690dcf127352f9aa7ec48000455944f286faae606cdeada6f6865b4a3f9f01bda8947b5b1089bb3e52d2b56879b6e871279ec5cbd1829304dc",
    subdir := "jpeg-9f",
    libName := "libjpeg.a", cflags := #["-sUSE_LIBJPEG=1"],
    configCopies := #[("libjpeg/jconfig.h", "jconfig.h")],
    excludeFiles := #[
      "ansi2knr.c", "cjpeg.c", "cjpegalt.c", "ckconfig.c", "djpeg.c", "djpegalt.c", "example.c",
      "jmemansi.c", "jmemdos.c", "jmemmac.c", "jmemname.c", "jpegtran.c", "rdjpgcom.c", "wrjpgcom.c"
    ],
    pkgConfigName := "libjpeg", pkgConfigVersion := "9f", pkgConfigFlags := "-sUSE_LIBJPEG" },

  { name := "ogg", description := "Ogg media container library",
    url := "https://github.com/xiph/ogg/releases/download/v1.3.5/libogg-1.3.5.zip",
    sha512 := "e7b5f5d469090b66dbb33634591ae6de41af3a5644c10488e59ba7428ed78912e208a2c0fbb5003ec5b7eb2a0102a2f85cecb21fa9512d790139ecc45b6d03f4",
    subdir := "libogg-1.3.5",
    libName := "libogg.a", cflags := #["-sUSE_OGG=1"],
    configCopies := #[("ogg/config_types.h", "include/ogg/config_types.h")],
    headerSrcSubdir := "include/ogg", headerInstallTarget := "ogg",
    srcSubdir := "src", extraIncludeSubdirs := #["include"],
    pkgConfigName := "ogg", pkgConfigVersion := "1.3.5", pkgConfigFlags := "-sUSE_OGG" },

  { name := "vorbis", description := "Vorbis audio codec library",
    url := "https://github.com/xiph/vorbis/releases/download/v1.3.7/libvorbis-1.3.7.zip",
    sha512 := "10edd193f44f2b2d6085672e257b5be11066f5db27348d4cab53789bf9e8739c2df2cd7f42b83e4edbab53e10b5dc84320d6aab1deac0d8e18196a8a88b19b77",
    subdir := "libvorbis-1.3.7",
    deps := #["ogg"], libName := "libvorbis.a", cflags := #["-sUSE_VORBIS=1"],
    headerSrcSubdir := "include/vorbis", headerInstallTarget := "vorbis",
    srcSubdir := "lib", extraIncludeSubdirs := #["include", "lib"],
    excludeFiles := #["psytune.c", "barkmel.c", "tone.c", "misc.c", "psytune", "barkmel", "tone", "misc"],
    pkgConfigName := "vorbis", pkgConfigVersion := "1.3.7", pkgConfigFlags := "-sUSE_VORBIS" },

  { name := "freetype", description := "FreeType font rendering engine",
    url := "https://github.com/freetype/freetype/archive/VER-2-14-3.zip",
    sha512 := "460ea4dc9cc879822556d801341a1cf3efcd57a13cd4da64169603ea98873337dd19e3c8c6d9054b27d10acbbaa8d5c59b7f560c697b98dc2640bcd88f57554a",
    subdir := "freetype-VER-2-14-3",
    deps := #["zlib"], libName := "libfreetype.a", cflags := #["-sUSE_FREETYPE=1"],
    headerSrcSubdir := "include", headerInstallTarget := "freetype2",
    sysrootIncludeDirs := #["freetype2"],
    explicitSrcs := #[
      "builds/unix/ftsystem.c", "src/autofit/autofit.c", "src/base/ftbase.c", "src/base/ftbbox.c",
      "src/base/ftbdf.c", "src/base/ftbitmap.c", "src/base/ftcid.c", "src/base/ftdebug.c",
      "src/base/ftfstype.c", "src/base/ftgasp.c", "src/base/ftglyph.c", "src/base/ftgxval.c",
      "src/base/ftinit.c", "src/base/ftmm.c", "src/base/ftotval.c", "src/base/ftpatent.c",
      "src/base/ftpfr.c", "src/base/ftstroke.c", "src/base/ftsynth.c", "src/base/fttype1.c",
      "src/base/ftwinfnt.c", "src/bdf/bdf.c", "src/bzip2/ftbzip2.c", "src/cache/ftcache.c",
      "src/cff/cff.c", "src/cid/type1cid.c", "src/gzip/ftgzip.c", "src/lzw/ftlzw.c",
      "src/pcf/pcf.c", "src/pfr/pfr.c", "src/psaux/psaux.c", "src/pshinter/pshinter.c",
      "src/psnames/psnames.c", "src/raster/raster.c", "src/sdf/sdf.c", "src/sfnt/sfnt.c",
      "src/smooth/smooth.c", "src/svg/svg.c", "src/truetype/truetype.c", "src/type1/type1.c",
      "src/type42/type42.c", "src/winfonts/winfnt.c"
    ],
    extraIncludeSubdirs := #["include", "src/truetype", "src/sfnt", "src/autofit", "src/smooth", "src/raster", "src/psaux", "src/psnames"],
    buildFlags := #["-DFT2_BUILD_LIBRARY", "-DFT_CONFIG_OPTION_SYSTEM_ZLIB", "-DHAVE_UNISTD_H", "-DHAVE_FCNTL_H", "-Wno-unsequenced"],
    pkgConfigName := "freetype2", pkgConfigVersion := "26.2.20", pkgConfigFlags := "-sUSE_FREETYPE" },

  { name := "harfbuzz", description := "HarfBuzz text shaping library",
    url := "https://github.com/harfbuzz/harfbuzz/releases/download/3.2.0/harfbuzz-3.2.0.tar.xz",
    sha512 := "c9d88068d8017046842f444f02f31dbae109026ede943aaf265db5508de8b4b2be84203950f274a237f515bf7cbd361629d2032c6e8ee8f50354b430bba3a8ca",
    subdir := "harfbuzz-3.2.0",
    deps := #["freetype"], libName := "libharfbuzz.a", hasMtVariant := true, cflags := #["-sUSE_HARFBUZZ=1"],
    headerSrcSubdir := "src", headerInstallTarget := "harfbuzz",
    srcSubdir := "src", sysrootIncludeDirs := #["harfbuzz", "freetype2", "freetype2/config"],
    explicitSrcs := #[
      "hb-aat-layout.cc", "hb-aat-map.cc", "hb-blob.cc", "hb-buffer-serialize.cc", "hb-buffer.cc",
      "hb-common.cc", "hb-draw.cc", "hb-face.cc", "hb-fallback-shape.cc", "hb-font.cc", "hb-map.cc",
      "hb-number.cc", "hb-ot-cff1-table.cc", "hb-ot-cff2-table.cc", "hb-ot-color.cc", "hb-ot-face.cc",
      "hb-ot-font.cc", "hb-ot-layout.cc", "hb-ot-map.cc", "hb-ot-math.cc", "hb-ot-meta.cc",
      "hb-ot-metrics.cc", "hb-ot-name.cc", "hb-ot-shape-complex-arabic.cc", "hb-ot-shape-complex-default.cc",
      "hb-ot-shape-complex-hangul.cc", "hb-ot-shape-complex-hebrew.cc", "hb-ot-shape-complex-indic-table.cc",
      "hb-ot-shape-complex-indic.cc", "hb-ot-shape-complex-khmer.cc", "hb-ot-shape-complex-myanmar.cc",
      "hb-ot-shape-complex-syllabic.cc", "hb-ot-shape-complex-thai.cc", "hb-ot-shape-complex-use.cc",
      "hb-ot-shape-complex-vowel-constraints.cc", "hb-ot-shape-fallback.cc", "hb-ot-shape-normalize.cc",
      "hb-ot-shape.cc", "hb-ot-tag.cc", "hb-ot-var.cc", "hb-set.cc", "hb-shape-plan.cc", "hb-shape.cc",
      "hb-shaper.cc", "hb-static.cc", "hb-style.cc", "hb-ucd.cc", "hb-unicode.cc", "hb-ft.cc"
    ],
    buildFlags := #[
      "-DHAVE_FREETYPE", "-DHAVE_ATEXIT", "-DHAVE_FALLBACK", "-DHAVE_FT_SET_VAR_BLEND_COORDINATES",
      "-DHAVE_INTEL_ATOMIC_PRIMITIVES", "-DHAVE_MMAP", "-DHAVE_MPROTECT", "-DHAVE_OT",
      "-DHAVE_STRTOD_L", "-DHAVE_SYSCONF", "-DHAVE_UCDN", "-DHAVE_UNIST_H", "-DHAVE_XLOCALE_H",
      "-DHAVE_SYS_MMAN_H", "-DHAVE_UNISTD_H", "-fno-rtti", "-fno-exceptions", "-O3", "-DNDEBUG",
      "-Wno-nontrivial-memaccess", "-DHB_NO_PRAGMA_GCC_DIAGNOSTIC_ERROR", "-DHB_NO_PRAGMA_GCC_DIAGNOSTIC_WARNING"
    ],
    pthreadFlags := #["-DHAVE_PTHREAD"], nonPthreadFlags := #["-DHB_NO_MT"],
    pkgConfigName := "harfbuzz", pkgConfigVersion := "3.2.0", pkgConfigFlags := "-sUSE_HARFBUZZ" },

  { name := "sdl2", description := "Simple DirectMedia Layer 2",
    url := "https://github.com/libsdl-org/SDL/archive/release-2.32.10.zip",
    sha512 := "001738b610b42a8f8badfd6af3402f0a1a8601034adef0b8c702dd2b1951dc1b71b733a6779d97499b6f7314d226ec0c8dcffeb753f35a5c51e995ca20bdd459",
    subdir := "SDL-release-2.32.10",
    libName := "libSDL2.a", hasMtVariant := true, cflags := #["-sUSE_SDL=2", "-D_REENTRANT"],
    jsLibs := #["libegl.js", "libwebgl.js", "libhtml5_webgl.js"],
    headerSrcSubdir := "include", headerInstallTarget := "SDL2",
    srcSubdir := "src", sysrootIncludeDirs := #["SDL2"],
    explicitSrcs := #[
      "SDL.c", "SDL_assert.c", "SDL_dataqueue.c", "SDL_error.c", "SDL_guid.c", "SDL_hints.c",
      "SDL_list.c", "SDL_log.c", "SDL_utils.c", "atomic/SDL_atomic.c", "atomic/SDL_spinlock.c",
      "audio/SDL_audio.c", "audio/SDL_audiocvt.c", "audio/SDL_audiodev.c", "audio/SDL_audiotypecvt.c",
      "audio/SDL_mixer.c", "audio/SDL_wave.c", "cpuinfo/SDL_cpuinfo.c", "dynapi/SDL_dynapi.c",
      "events/SDL_clipboardevents.c", "events/SDL_displayevents.c", "events/SDL_dropevents.c",
      "events/SDL_events.c", "events/SDL_gesture.c", "events/SDL_keyboard.c",
      "events/SDL_keysym_to_scancode.c", "events/SDL_scancode_tables.c", "events/SDL_mouse.c",
      "events/SDL_quit.c", "events/SDL_touch.c", "events/SDL_windowevents.c", "file/SDL_rwops.c",
      "haptic/SDL_haptic.c", "hidapi/SDL_hidapi.c", "joystick/controller_type.c",
      "joystick/SDL_gamecontroller.c", "joystick/SDL_joystick.c", "joystick/SDL_steam_virtual_gamepad.c",
      "power/SDL_power.c", "render/SDL_d3dmath.c", "render/SDL_render.c", "render/SDL_yuv_sw.c",
      "render/direct3d/SDL_render_d3d.c", "render/direct3d11/SDL_render_d3d11.c",
      "render/opengl/SDL_render_gl.c", "render/opengl/SDL_shaders_gl.c",
      "render/opengles/SDL_render_gles.c", "render/opengles2/SDL_render_gles2.c",
      "render/opengles2/SDL_shaders_gles2.c", "render/psp/SDL_render_psp.c",
      "render/software/SDL_blendfillrect.c", "render/software/SDL_blendline.c",
      "render/software/SDL_blendpoint.c", "render/software/SDL_drawline.c",
      "render/software/SDL_drawpoint.c", "render/software/SDL_render_sw.c",
      "render/software/SDL_rotate.c", "render/software/SDL_triangle.c",
      "sensor/SDL_sensor.c", "sensor/dummy/SDL_dummysensor.c",
      "stdlib/SDL_crc16.c", "stdlib/SDL_crc32.c", "stdlib/SDL_getenv.c", "stdlib/SDL_iconv.c",
      "stdlib/SDL_malloc.c", "stdlib/SDL_qsort.c", "stdlib/SDL_stdlib.c", "stdlib/SDL_string.c",
      "stdlib/SDL_strtokr.c", "thread/SDL_thread.c", "timer/SDL_timer.c",
      "video/SDL_RLEaccel.c", "video/SDL_blit.c", "video/SDL_blit_0.c", "video/SDL_blit_1.c",
      "video/SDL_blit_A.c", "video/SDL_blit_N.c", "video/SDL_blit_auto.c", "video/SDL_blit_copy.c",
      "video/SDL_blit_slow.c", "video/SDL_bmp.c", "video/SDL_clipboard.c", "video/SDL_egl.c",
      "video/SDL_fillrect.c", "video/SDL_pixels.c", "video/SDL_rect.c", "video/SDL_shape.c",
      "video/SDL_stretch.c", "video/SDL_surface.c", "video/SDL_video.c", "video/SDL_yuv.c",
      "video/emscripten/SDL_emscriptenevents.c", "video/emscripten/SDL_emscriptenframebuffer.c",
      "video/emscripten/SDL_emscriptenmouse.c", "video/emscripten/SDL_emscriptenopengles.c",
      "video/emscripten/SDL_emscriptenvideo.c", "audio/emscripten/SDL_emscriptenaudio.c",
      "video/dummy/SDL_nullevents.c", "video/dummy/SDL_nullframebuffer.c",
      "video/dummy/SDL_nullvideo.c", "video/yuv2rgb/yuv_rgb_std.c",
      "audio/disk/SDL_diskaudio.c", "audio/dummy/SDL_dummyaudio.c", "loadso/dlopen/SDL_sysloadso.c",
      "power/emscripten/SDL_syspower.c", "joystick/emscripten/SDL_sysjoystick.c",
      "filesystem/emscripten/SDL_sysfilesystem.c", "timer/unix/SDL_systimer.c",
      "haptic/dummy/SDL_syshaptic.c", "main/dummy/SDL_dummy_main.c",
      "locale/SDL_locale.c", "locale/emscripten/SDL_syslocale.c",
      "misc/SDL_url.c", "misc/emscripten/SDL_sysurl.c"
    ],
    pthreadSrcs := #["thread/pthread/SDL_syscond.c", "thread/pthread/SDL_sysmutex.c", "thread/pthread/SDL_syssem.c", "thread/pthread/SDL_systhread.c", "thread/pthread/SDL_systls.c"],
    nonPthreadSrcs := #["thread/generic/SDL_syscond.c", "thread/generic/SDL_sysmutex.c", "thread/generic/SDL_syssem.c", "thread/generic/SDL_systhread.c", "thread/generic/SDL_systls.c"],
    pkgConfigName := "sdl2", pkgConfigVersion := "2.32.10", pkgConfigFlags := "-sUSE_SDL=2" },

  { name := "sdl2_image", description := "SDL2 image loading library",
    url := "https://github.com/libsdl-org/SDL_image/archive/refs/tags/release-2.6.0.zip",
    sha512 := "2175d11a90211871f2289c8d57b31fe830e4b46af7361925c2c30cd521c1c677d2ee244feb682b6d3909cf085129255934751848fc81b480ea410952d990ffe0",
    subdir := "SDL_image-release-2.6.0",
    deps := #["sdl2", "libpng", "libjpeg"], optionKeys := #["formats"],
    libName := "libSDL2_image.a", hasMtVariant := true, cflags := #["-sUSE_SDL_IMAGE=2"],
    headerInstallTarget := "SDL2", sysrootIncludeDirs := #["SDL2"],
    explicitSrcs := #[
      "IMG.c", "IMG_bmp.c", "IMG_gif.c", "IMG_jpg.c", "IMG_lbm.c", "IMG_pcx.c", "IMG_png.c",
      "IMG_pnm.c", "IMG_qoi.c", "IMG_svg.c", "IMG_tga.c", "IMG_tif.c", "IMG_webp.c", "IMG_xcf.c",
      "IMG_xpm.c", "IMG_xv.c", "IMG_stb.c"
    ],
    buildFlags := #["-DLOAD_BMP", "-DLOAD_GIF", "-DLOAD_JPG", "-DLOAD_PNG", "-DLOAD_TGA", "-DLOAD_SVG", "-Wno-format-security", "-Wno-unsequenced"],
    pkgConfigName := "SDL2_image", pkgConfigVersion := "2.6.0", pkgConfigFlags := "-sUSE_SDL_IMAGE=2" },

  { name := "sdl2_mixer", description := "SDL2 multi-channel audio mixer",
    url := "https://github.com/libsdl-org/SDL_mixer/archive/release-2.8.0.zip",
    sha512 := "494ccd74540f74e717f7e4f1dc7f96398c0f4b1883ab00c4a76b0c7239bd2c185cb4358a35ef47819c49e7c14dac7c37b98a29c7b5237478121571f5e7ac4dfc",
    subdir := "SDL_mixer-release-2.8.0",
    deps := #["sdl2", "ogg", "vorbis", "mpg123", "libmodplug"], optionKeys := #["formats"],
    libName := "libSDL2_mixer.a", hasMtVariant := true, cflags := #["-sUSE_SDL_MIXER=2"],
    headerSrcSubdir := "include", headerInstallTarget := "SDL2", srcSubdir := "src",
    extraIncludeSubdirs := #["include", "src", "src/codecs"], sysrootIncludeDirs := #["SDL2"],
    buildFlags := #["-DMUSIC_WAV", "-DMUSIC_OGG", "-DMUSIC_MP3_MPG123", "-DMUSIC_MOD_MODPLUG"],
    pkgConfigName := "SDL2_mixer", pkgConfigVersion := "2.8.0", pkgConfigFlags := "-sUSE_SDL_MIXER=2" },

  { name := "sdl2_ttf", description := "SDL2 TrueType font library",
    url := "https://github.com/libsdl-org/SDL_ttf/archive/release-2.20.2.zip",
    sha512 := "8a625d29bef2ab7cbfe2143136a303c0fdb066ecd802d6c725de1b73ad8b056908cb524fe58f38eaee9f105471d2af50bbcb17911d46506dbcf573db218b3685",
    subdir := "SDL_ttf-release-2.20.2",
    deps := #["sdl2", "freetype", "harfbuzz"],
    libName := "libSDL2_ttf.a", hasMtVariant := true, cflags := #["-sUSE_SDL_TTF=2"],
    headerInstallTarget := "SDL2", sysrootIncludeDirs := #["SDL2", "freetype2", "harfbuzz"],
    explicitSrcs := #["SDL_ttf.c"],
    buildFlags := #["-DTTF_USE_HARFBUZZ=1"],
    pkgConfigName := "SDL2_ttf", pkgConfigVersion := "2.20.2", pkgConfigFlags := "-sUSE_SDL_TTF=2" },

  { name := "sdl2_net", description := "SDL2 networking library",
    url := "https://github.com/emscripten-ports/SDL2_net/archive/version_2.zip",
    sha512 := "317b22ad9b6b2f7b40fac7b7c426da2fa2da1803bbe58d480631f1e5b190d730763f2768c77c72affa806c69a1e703f401b15a1be3ec611cd259950d5ebc3711",
    subdir := "SDL2_net-version_2",
    deps := #["sdl2"], libName := "libSDL2_net.a", cflags := #["-sUSE_SDL_NET=2"],
    headerInstallTarget := "SDL2", sysrootIncludeDirs := #["SDL2"],
    excludeFiles := #["chatd.c", "chat.cpp", "showinterfaces.c"],
    pkgConfigName := "SDL2_net", pkgConfigVersion := "2", pkgConfigFlags := "-sUSE_SDL_NET=2" },

  { name := "sdl2_gfx", description := "SDL2 graphics primitives library",
    url := "https://github.com/svn2github/sdl2_gfx/archive/2b147ffef10ec541d3eace326eafe11a54e635f8.zip",
    sha512 := "f39f1f50a039a1667fe92b87d28548d32adcf0eb8526008656de5315039aa21f29d230707caa47f80f6b3a412a577698cd4bbfb9458bb92ac47e6ba993b8efe6",
    subdir := "sdl2_gfx-2b147ffef10ec541d3eace326eafe11a54e635f8",
    deps := #["sdl2"], libName := "libSDL2_gfx.a", cflags := #["-sUSE_SDL_GFX=2"],
    headerInstallTarget := "SDL2", sysrootIncludeDirs := #["SDL2"],
    excludeDirs := #["test"],
    pkgConfigName := "SDL2_gfx", pkgConfigVersion := "1.0.4", pkgConfigFlags := "-sUSE_SDL_GFX=2" },

  { name := "sdl3", description := "Simple DirectMedia Layer 3",
    url := "https://github.com/libsdl-org/SDL/archive/release-3.4.2.zip",
    sha512 := "a17fe538993a3956e0b85fda21e7b431244e803a5facb35bb7a2bfd9ee23f1aac65838ed3225f526b81410cae7c23da7c40693c2e791385281f0764239116bce",
    subdir := "SDL-release-3.4.2",
    libName := "libSDL3.a", hasMtVariant := true, jsLibs := #["libegl.js", "libwebgl.js", "libhtml5_webgl.js"],
    configCopies := #[("sdl3/SDL_build_config.h", "include/SDL3/SDL_build_config.h")],
    headerSrcSubdir := "include/SDL3", headerInstallTarget := "SDL3",
    srcSubdir := "src", extraIncludeSubdirs := #["include", "src"], sysrootIncludeDirs := #["SDL3"],
    pkgConfigName := "sdl3", pkgConfigVersion := "3.4.2", pkgConfigFlags := "-sUSE_SDL=3" },

  { name := "sdl3_ttf", description := "SDL3 TrueType font library",
    url := "https://github.com/libsdl-org/SDL_ttf/archive/release-3.2.2.zip",
    sha512 := "c5f34d1b79492e0341c91687cde9ec315f5d6544c7ebaa7ef5d092e77ccfc363a0e702ba9c43bfa0926c54420843ccfb98b81362985fd7b4a67d09a7852b90ba",
    subdir := "SDL_ttf-release-3.2.2",
    deps := #["sdl3", "freetype", "harfbuzz"], libName := "libSDL3_ttf.a", hasMtVariant := true,
    headerSrcSubdir := "include/SDL3_ttf", headerInstallTarget := "SDL3_ttf", srcSubdir := "src",
    sysrootIncludeDirs := #["SDL3", "SDL3_ttf", "freetype2", "harfbuzz"],
    buildFlags := #["-DTTF_USE_HARFBUZZ=1"] },

  { name := "bzip2", description := "bzip2 compression library",
    url := "https://github.com/emscripten-ports/bzip2/archive/1.0.6.zip",
    sha512 := "512cbfde5144067f677496452f3335e9368fd5d7564899cb49e77847b9ae7dca598218276637cbf5ec524523be1e8ace4ad36a148ef7f4badf3f6d5a002a4bb2",
    subdir := "bzip2-1.0.6",
    libName := "libbz2.a", cflags := #["-sUSE_BZIP2=1"],
    explicitSrcs := #["blocksort.c", "compress.c", "decompress.c", "huffman.c", "randtable.c", "bzlib.c", "crctable.c"],
    pkgConfigName := "bzip2", pkgConfigVersion := "1.0.6", pkgConfigFlags := "-sUSE_BZIP2" },

  { name := "bullet", description := "Bullet 3D physics engine",
    url := "https://github.com/emscripten-ports/bullet/archive/version_1.zip",
    sha512 := "3922486816cf7d99ee02c3c1ef63d94290e8ed304016dd9927137d04206e7674d9df8773a4abb7bb57783d0a5107ad0f893aa87acfb34f7b316eec22ca55a536",
    subdir := "Bullet-version_1",
    libName := "libbullet.a", cflags := #["-sUSE_BULLET=1"],
    headerSrcSubdir := "bullet/src", headerInstallTarget := "bullet",
    srcSubdir := "bullet/src", sysrootIncludeDirs := #["bullet"],
    excludeDirs := #["MiniCL"],
    buildFlags := #["-Wno-single-bit-bitfield-constant-conversion", "-Wno-int-to-void-pointer-cast", "-std=gnu++14"],
    pkgConfigName := "bullet", pkgConfigVersion := "version_1", pkgConfigFlags := "-sUSE_BULLET" },

  { name := "boost_headers", description := "Boost C++ header-only libraries",
    url := "https://github.com/emscripten-ports/boost/releases/download/boost-1.83.0/boost-headers-1.83.0.zip",
    sha512 := "82e3a64e55caac0254f9e6b179437ad9421943b8f73957285978dad16c24dcae6372c464909fdc085b9790662b6a3af5163140b1e456705e80fda51c5fe3c243",
    headerOnly := true, cflags := #["-sUSE_BOOST_HEADERS=1", "-DBOOST_ALL_NO_LIB"],
    headerSrcSubdir := "boost", headerInstallTarget := "boost" },

  { name := "giflib", description := "GIFLIB image library",
    url := "https://storage.googleapis.com/webassembly/emscripten-ports/giflib-5.2.1.tar.gz",
    sha512 := "4550e53c21cb1191a4581e363fc9d0610da53f7898ca8320f0d3ef6711e76bdda2609c2df15dc94c45e28bff8de441f1227ec2da7ea827cb3c0405af4faa4736",
    subdir := "giflib-5.2.1",
    libName := "libgif.a", cflags := #["-sUSE_GIFLIB=1"],
    excludeFiles := #[
      "giffix.c", "gifecho.c", "giffilter.c", "gifcolor.c", "gifinto.c", "gifsponge.c",
      "gif2rgb.c", "gifbg.c", "gifbuild.c", "gifclrmp.c", "gifhisto.c", "giftext.c", "giftool.c", "gifwedge.c"
    ],
    pkgConfigName := "giflib", pkgConfigVersion := "5.2.1", pkgConfigFlags := "-sUSE_GIFLIB" },

  { name := "icu", description := "International Components for Unicode",
    url := "https://github.com/unicode-org/icu/releases/download/release-68-2/icu4c-68_2-src.tgz",
    sha512 := "12c3db5966c234c94e7918fb8acc8bd0838edc36a620f3faa788e7ff27b06f1aa431eb117401026e3963622b9323212f444b735d5c9dd3d0b82d772a4834b993",
    subdir := "icu",
    libName := "libicuuc.a", cflags := #["-sUSE_ICU=1"],
    headerSrcSubdir := "source/common/unicode", headerInstallTarget := "unicode",
    srcSubdir := "source/common",
    extraIncludeSubdirs := #["source/common", "source/i18n"],
    buildFlags := #["-DU_COMMON_IMPLEMENTATION", "-DU_STATIC_IMPLEMENTATION", "-DU_HAVE_ELF_H=0"] },

  { name := "libmodplug", description := "ModPlug tracker music library",
    url := "https://github.com/Konstanty/libmodplug/archive/d1b97ed0020bc620da059d1c7b81bece3574403e.zip",
    sha512 := "f770031ad6c2152cbed8c8eab8edf2be1d27f9e74bc255a9930c17019944ee5fdda5308ea992c66a78af9fe1d8dca090f6c956910ce323f8728247c10e44036b",
    subdir := "libmodplug-d1b97ed0020bc620da059d1c7b81bece3574403e",
    libName := "libmodplug.a", cflags := #["-sUSE_MODPLUG=1"],
    configCopies := #[("libmodplug/config.h", "src/config.h")],
    headerSrcSubdir := "src", headerInstallTarget := "libmodplug",
    srcSubdir := "src", extraIncludeSubdirs := #["src", "src/libmodplug"],
    buildFlags := #["-DHAVE_CONFIG_H", "-DHAVE_SETENV", "-DHAVE_SINF"],
    pkgConfigName := "libmodplug", pkgConfigVersion := "0.8.9", pkgConfigFlags := "-sUSE_MODPLUG" },

  { name := "mpg123", description := "mpg123 MP3 decoder library",
    url := "https://www.mpg123.de/download/mpg123-1.26.2.tar.bz2",
    sha512 := "aa63fcb08b243a1e09f7701b3d84a19d7412a87253d54d49f014fdb9e75bbc81d152a41ed750fccde901453929b2a001585a7645351b41845ad205c17a73dcc9",
    subdir := "mpg123-1.26.2",
    libName := "libmpg123.a", cflags := #["-sUSE_MPG123=1"],
    configCopies := #[("mpg123/config.h", "src/config.h"), ("mpg123/mpg123.h", "src/libmpg123/mpg123.h")],
    headerSrcSubdir := "src/libmpg123",
    explicitSrcs := #[
      "src/libmpg123/dct64.c", "src/libmpg123/equalizer.c", "src/libmpg123/feature.c",
      "src/libmpg123/format.c", "src/libmpg123/frame.c", "src/libmpg123/icy.c",
      "src/libmpg123/icy2utf8.c", "src/libmpg123/id3.c", "src/libmpg123/index.c",
      "src/libmpg123/layer1.c", "src/libmpg123/layer2.c", "src/libmpg123/layer3.c",
      "src/libmpg123/lfs_alias.c", "src/libmpg123/libmpg123.c", "src/libmpg123/ntom.c",
      "src/libmpg123/optimize.c", "src/libmpg123/parse.c", "src/libmpg123/readers.c",
      "src/libmpg123/stringbuf.c", "src/libmpg123/synth.c", "src/libmpg123/synth_8bit.c",
      "src/libmpg123/synth_real.c", "src/libmpg123/synth_s32.c", "src/libmpg123/tabinit.c",
      "src/compat/compat.c", "src/compat/compat_dl.c", "src/compat/compat_str.c"
    ],
    extraIncludeSubdirs := #["src", "src/compat", "src/libmpg123"],
    buildFlags := #["-DOPT_GENERIC", "-DREAL_IS_FLOAT", "-fomit-frame-pointer", "-finline-functions", "-ffast-math"],
    pkgConfigName := "mpg123", pkgConfigVersion := "1.26.2", pkgConfigFlags := "-sUSE_MPG123" },

  { name := "regal", description := "Regal OpenGL emulation library",
    url := "https://github.com/emscripten-ports/regal/archive/version_7.zip",
    sha512 := "a921dab254f21cf5d397581c5efe58faf147c31527228b4fb34aed75164c736af4b3347092a8d9ec1249160230fa163309a87a20c2b9ceef8554566cc215de9d",
    subdir := "regal-version_7",
    libName := "libregal.a", hasMtVariant := true, cflags := #["-sUSE_REGAL=1"],
    headerSrcSubdir := "include", srcSubdir := "src/regal", extraIncludeSubdirs := #["include", "src/regal"] },

  { name := "sqlite3", description := "SQLite 3 embedded SQL database",
    url := "https://www.sqlite.org/2022/sqlite-amalgamation-3390000.zip",
    sha512 := "cbaf4adb3e404d9aa403b34f133c5beca5f641ae1e23f84dbb021da1fb9efdc7c56b5922eb533ae5cb6d26410ac60cb3f026085591bc83ebc1c225aed0cf37ca",
    subdir := "sqlite-amalgamation-3390000",
    libName := "libsqlite3.a", hasMtVariant := true, cflags := #["-sUSE_SQLITE3=1"],
    excludeFiles := #["shell.c"],
    buildFlags := #[
      "-DSTDC_HEADERS=1", "-DHAVE_SYS_TYPES_H=1", "-DHAVE_SYS_STAT_H=1", "-DHAVE_STDLIB_H=1",
      "-DHAVE_STRING_H=1", "-DHAVE_MEMORY_H=1", "-DHAVE_STRINGS_H=1", "-DHAVE_INTTYPES_H=1",
      "-DHAVE_STDINT_H=1", "-DHAVE_UNISTD_H=1", "-DHAVE_FDATASYNC=1", "-DHAVE_USLEEP=1",
      "-DHAVE_LOCALTIME_R=1", "-DHAVE_GMTIME_R=1", "-DHAVE_DECL_STRERROR_R=1", "-DHAVE_STRERROR_R=1",
      "-DHAVE_POSIX_FALLOCATE=1", "-DSQLITE_OMIT_LOAD_EXTENSION=1", "-DSQLITE_ENABLE_MATH_FUNCTIONS=1",
      "-DSQLITE_ENABLE_FTS4=1", "-DSQLITE_ENABLE_FTS5=1", "-DSQLITE_ENABLE_RTREE=1",
      "-DSQLITE_ENABLE_GEOPOLY=1", "-DSQLITE_OMIT_POPEN=1"
    ],
    pthreadFlags := #["-DSQLITE_THREADSAFE=1"], nonPthreadFlags := #["-DSQLITE_THREADSAFE=0"],
    pkgConfigName := "sqlite3", pkgConfigVersion := "3.39.0", pkgConfigFlags := "-sUSE_SQLITE3" },

  { name := "cocos2d", description := "Cocos2d-x game engine",
    url := "https://github.com/emscripten-ports/Cocos2d/archive/version_3_5.zip",
    sha512 := "78d2a4e3c5ce3c2b22ddfb81d935e2cb07c213e341eb3b38831a9ebc97b299bdc70941812f8dc71f29de0fedea47b1077cb637961db9a4614b49703b7e30f79f",
    subdir := "Cocos2d-version_3_5",
    deps := #["libpng", "zlib"], libName := "libcocos2d.a", cflags := #["-sUSE_COCOS2D=3"],
    headerSrcSubdir := "cocos2dx/include", headerInstallTarget := "cocos2d",
    srcSubdir := "cocos2dx",
    extraIncludeSubdirs := #[
      "cocos2dx", "cocos2dx/include", "cocos2dx/kazmath/include",
      "cocos2dx/platform/emscripten", "cocos2dx/platform/third_party/emscripten",
      "external/chipmunk/include/chipmunk"
    ],
    sysrootIncludeDirs := #["cocos2d"],
    excludeDirs := #["proj.android", "proj.ios", "proj.linux", "proj.mac", "proj.win32", "proj.marmalade", "proj.blackberry", "proj.tizen"],
    buildFlags := #[
      "-w", "-D__CC_PLATFORM_FILEUTILS_CPP__", "-DCC_ENABLE_CHIPMUNK_INTEGRATION",
      "-DCC_KEYBOARD_SUPPORT", "-DGL_ES=1", "-DNDEBUG", "-DCP_USE_DOUBLES=0", "-std=c++14"
    ] },

  { name := "emdawnwebgpu", description := "Dawn WebGPU C/C++ implementation",
    url := "https://github.com/google/dawn/releases/download/v20261105.214757/emdawnwebgpu_pkg-v20261105.214757.zip",
    sha512 := "ad5cfd55ee87d4b878360a180295e368eca53677c97029e7ab40f6a1b655b41d40579f3290edc9d4ba4d48246367860c893dd475bb0a71dd78c491a0e69a364c",
    subdir := "emdawnwebgpu_pkg",
    optionKeys := #["cpp_bindings"],
    libName := "libemdawnwebgpu.a", hasMtVariant := true,
    headerSrcSubdir := "webgpu/include", headerInstallTarget := "",
    srcSubdir := "webgpu/src",
    extraIncludeSubdirs := #["webgpu/include", "webgpu_cpp/include"],
    buildFlags := #["-std=c++17"] },

  { name := "contrib.lua", description := "Lua embeddable scripting language (contrib)",
    url := "https://www.lua.org/ftp/lua-5.5.0.tar.gz",
    sha512 := "3253d2cdc929da6438095a30d66ef16a1abdbb0ada8fee238705b3b38492f14be9553640fdca6b25661e01155ba5582032e0a2ef064e4c283e85efc0a128cabe",
    subdir := "lua-5.5.0",
    libName := "liblua.a", hasMtVariant := true,
    headerSrcSubdir := "src", headerInstallTarget := "",
    srcSubdir := "src",
    explicitSrcs := #[
      "lapi.c", "lcode.c", "lctype.c", "ldebug.c", "ldo.c", "ldump.c", "lfunc.c", "lgc.c",
      "llex.c", "lmem.c", "lobject.c", "lopcodes.c", "lparser.c", "lstate.c", "lstring.c",
      "ltable.c", "ltm.c", "lundump.c", "lvm.c", "lzio.c", "lauxlib.c", "lbaselib.c",
      "lcorolib.c", "ldblib.c", "liolib.c", "lmathlib.c", "loadlib.c", "loslib.c",
      "lstrlib.c", "ltablib.c", "lutf8lib.c", "linit.c"
    ],
    pkgConfigName := "lua", pkgConfigVersion := "5.5.0", pkgConfigFlags := "--use-port=contrib.lua" },

  { name := "contrib.libwebp", description := "WebP image encoder/decoder library (contrib)",
    url := "https://storage.googleapis.com/downloads.webmproject.org/releases/webp/libwebp-1.6.0.tar.gz",
    sha512 := "5c159d9760efcb92749092536daada22c0a73c20926c76097a5f0448ddbf874cf761324ca97925ca5f578b30477564b2b072b47667e504673797128b31cafcbf",
    subdir := "libwebp-1.6.0",
    libName := "libwebp.a", hasMtVariant := true,
    headerSrcSubdir := "src/webp", headerInstallTarget := "webp",
    srcSubdir := "",
    extraIncludeSubdirs := #[".", "src", "sharpyuv"],
    excludeDirs := #["cmake", "doc", "examples", "extras", "gradle", "imageio", "infra", "m4", "man", "swig", "tests", "webp_js"],
    pthreadFlags := #["-DWEBP_USE_THREAD"],
    pkgConfigName := "libwebp", pkgConfigVersion := "1.6.0", pkgConfigFlags := "--use-port=contrib.libwebp" },

  { name := "contrib.glfw3", description := "Emscripten C++ port of GLFW 3.5 (contrib)",
    url := "https://github.com/pongasoft/emscripten-glfw/releases/download/v3.5.1.20261109/emscripten-glfw3-3.5.1.20261109.zip",
    sha512 := "e4b26b5d627476fb14ea900ebc3a4050c124e1f8fd5a600a887850ceed7d9ed8dd617ac16c7d1181839a26c553d8775093996d9c747e322d84a3236a9ca22791",
    subdir := "",
    optionKeys := #["disableWarning", "disableJoystick", "disableMultiWindow", "useEmscriptenAsyncify"],
    libName := "libglfw3.a", hasMtVariant := true,
    headerSrcSubdir := "include", headerInstallTarget := "",
    srcSubdir := "src/cpp",
    extraIncludeSubdirs := #["include", "src/cpp"],
    buildFlags := #["-std=c++17"],
    pkgConfigName := "glfw3", pkgConfigVersion := "3.5.1", pkgConfigFlags := "--use-port=contrib.glfw3" }
]

def portsByName : Std.HashMap String PortSpec := Id.run do
  let mut m : Std.HashMap String PortSpec := {}
  for p in allOfficialPorts do
    m := m.insert p.name p
  return m

/-- Parsed `--use-port=name:k1=v1:k2=v2` request. -/
structure PortRequest where
  name    : String
  options : Std.HashMap String String := {}
  deriving Inhabited

/-- Parse a `--use-port=` specification string. -/
def parsePortSpec (raw : String) : PortRequest := Id.run do
  let parts := raw.splitOn ":"
  let name := parts.headD ""
  let mut opts : Std.HashMap String String := {}
  for kv in parts.tailD [] do
    match kv.splitOn "=" with
    | [k, v] => opts := opts.insert k v
    | [k] => opts := opts.insert k "true"
    | _ => pure ()
  return { name := name, options := opts }

/-- Parse `EMCC_LOCAL_PORTS` env var (`port1=/path1,port2=/path2`). -/
def parseLocalPortsEnv : IO (Std.HashMap String System.FilePath) := do
  let mut m : Std.HashMap String System.FilePath := {}
  match ← IO.getEnv "EMCC_LOCAL_PORTS" with
  | none => return m
  | some raw =>
    for item in raw.splitOn "," do
      let t := strTrim item
      match t.splitOn "=" with
      | [k, v] => m := m.insert (strTrim k) (System.FilePath.mk (strTrim v))
      | _ => pure ()
    return m

/-- Compute the active requested ports from Settings (`USE_ZLIB`, `USE_SDL`, etc.) and `--use-port`. -/
def getRequestedPorts (s : SettingsManager) (usePorts : Array String) : Array PortRequest := Id.run do
  let mut reqs : Array PortRequest := #[]
  let mut seen : Std.HashSet String := {}
  let add (nm : String) (reqs : Array PortRequest) (seen : Std.HashSet String) : Array PortRequest × Std.HashSet String :=
    if seen.contains nm then (reqs, seen) else (reqs.push { name := nm }, seen.insert nm)

  for raw in usePorts do
    let pr := parsePortSpec raw
    if !pr.name.isEmpty && !seen.contains pr.name then
      reqs := reqs.push pr
      seen := seen.insert pr.name

  let settingPortMap : Array (String × Int × String) := #[
    ("USE_ZLIB", 1, "zlib"),
    ("USE_BZIP2", 1, "bzip2"),
    ("USE_LIBJPEG", 1, "libjpeg"),
    ("USE_LIBPNG", 1, "libpng"),
    ("USE_OGG", 1, "ogg"),
    ("USE_VORBIS", 1, "vorbis"),
    ("USE_BULLET", 1, "bullet"),
    ("USE_FREETYPE", 1, "freetype"),
    ("USE_HARFBUZZ", 1, "harfbuzz"),
    ("USE_SDL", 2, "sdl2"),
    ("USE_SDL", 3, "sdl3"),
    ("USE_SDL_IMAGE", 2, "sdl2_image"),
    ("USE_SDL_TTF", 2, "sdl2_ttf"),
    ("USE_SDL_NET", 2, "sdl2_net"),
    ("USE_SDL_MIXER", 2, "sdl2_mixer"),
    ("USE_SDL_GFX", 2, "sdl2_gfx"),
    ("USE_MPG123", 1, "mpg123"),
    ("USE_GIFLIB", 1, "giflib"),
    ("USE_MODPLUG", 1, "libmodplug"),
    ("USE_REGAL", 1, "regal"),
    ("USE_BOOST_HEADERS", 1, "boost_headers"),
    ("USE_ICU", 1, "icu"),
    ("USE_SQLITE3", 1, "sqlite3"),
    ("USE_COCOS2D", 3, "cocos2d")
  ]
  for (sk, expected, pName) in settingPortMap do
    if s.getInt sk == expected then
      let (r', s') := add pName reqs seen
      reqs := r'; seen := s'
  return reqs

/-- Lookup a port spec in the official catalog, or synthesize one for an `EMCC_LOCAL_PORTS` custom port. -/
def lookupPortSpec (nm : String) (localPorts : Std.HashMap String System.FilePath := {}) : Option PortSpec :=
  match portsByName.get? nm with
  | some sp => some sp
  | none =>
    if localPorts.contains nm then
      some { name := nm, description := s!"local port ({nm})", libName := s!"lib{nm}.a" }
    else none

/-- Resolve active `formats` option list for `sdl2_image` or `sdl2_mixer` (combining `--use-port` options & settings). -/
def effectivePortFormats (s : SettingsManager) (specName : String)
    (reqOpt : Option PortRequest := none) : Array String := Id.run do
  let mut fmts : Std.HashSet String := {}
  if let some req := reqOpt then
    if let some raw := req.options.get? "formats" then
      for item in raw.splitOn "," do
        let f := (strTrim item).toLower
        if !f.isEmpty then fmts := fmts.insert f
  if specName == "sdl2_image" then
    for item in s.getList "SDL2_IMAGE_FORMATS" do
      let f := (strTrim item).toLower
      if !f.isEmpty then fmts := fmts.insert f
  else if specName == "sdl2_mixer" then
    for item in s.getList "SDL2_MIXER_FORMATS" do
      let f := (strTrim item).toLower
      if !f.isEmpty then fmts := fmts.insert f
  return fmts.toList.toArray.qsort (· < ·)

/-- Compute effective dependencies for a port, honoring dynamic `formats=` options when provided. -/
def effectivePortDeps (sOpt : Option SettingsManager) (spec : PortSpec)
    (reqOpt : Option PortRequest := none) : Array String :=
  match sOpt with
  | none => spec.deps
  | some s =>
    if spec.name == "sdl2_image" then
      let fmts := effectivePortFormats s "sdl2_image" reqOpt
      if fmts.isEmpty then spec.deps
      else
        let d1 := if fmts.contains "png" then #["sdl2", "libpng"] else #["sdl2"]
        if fmts.contains "jpg" then d1.push "libjpeg" else d1
    else if spec.name == "sdl2_mixer" then
      let fmts := effectivePortFormats s "sdl2_mixer" reqOpt
      if fmts.isEmpty then spec.deps
      else Id.run do
        let mut ds := #["sdl2"]
        if fmts.contains "ogg" then ds := ds.push "vorbis"
        if fmts.contains "mp3" then ds := ds.push "mpg123"
        if fmts.contains "mod" then ds := ds.push "libmodplug"
        return ds
    else spec.deps

/-- Topologically resolve all transitive port dependencies (dependencies before dependents). -/
def resolvePortOrder (reqs : Array PortRequest) (localPorts : Std.HashMap String System.FilePath := {})
    (sOpt : Option SettingsManager := none) : Array PortSpec := Id.run do
  let mut reqByName : Std.HashMap String PortRequest := {}
  for r in reqs do reqByName := reqByName.insert r.name r
  let mut visited : Std.HashSet String := {}
  let mut out : Array PortSpec := #[]
  let mut stack : Array (String × Bool) := reqs.reverse.map fun r => (r.name, false)
  while !stack.isEmpty do
    let some (nm, isPost) := stack.back?
      | break
    stack := stack.pop
    if isPost then
      if let some sp := lookupPortSpec nm localPorts then
        if !out.any (fun p => p.name == nm) then
          out := out.push sp
    else if !visited.contains nm then
      visited := visited.insert nm
      stack := stack.push (nm, true)
      if let some sp := lookupPortSpec nm localPorts then
        let deps := effectivePortDeps sOpt sp (reqByName.get? nm)
        for d in deps.reverse do
          if !visited.contains d then
            stack := stack.push (d, false)
  return out

/--
Compute variant- and ABI-aware library filename (`libSDL2_image-jpg-png-mt.a`, `libz-legeh-legacysjlj.a`, etc.)
keyed through `PortAbiKey.toArchiveSuffix` so distinct ABI settings never poison the port cache (`#50`, `#51`).
-/
def portEffectiveLibName (s : SettingsManager) (spec : PortSpec)
    (reqOpt : Option PortRequest := none) : String := Id.run do
  if !spec.libName.endsWith ".a" then return spec.libName
  let mut stem := unsuffixed spec.libName
  if spec.name == "sdl2_image" || spec.name == "sdl2_mixer" then
    let fmts := effectivePortFormats s spec.name reqOpt
    if !fmts.isEmpty then
      stem := stem ++ "-" ++ ("-".intercalate fmts.toList)
  else if spec.name == "emdawnwebgpu" then
    if let some req := reqOpt then
      if req.options.get? "cpp_bindings" == some "false" then
        stem := stem ++ "-nocpp"
  let abiKey := (AbiFingerprint.fromSettings s {}).toPortAbiKey
  let effKey : PortAbiKey :=
    if !spec.hasMtVariant && abiKey.threadMode == .pthreads then
      -- Still isolate pthreads/shared-memory atomic object code for all ports so -pthread builds never mix with single-threaded builds
      abiKey
    else
      abiKey
  stem := stem ++ effKey.toArchiveSuffix
  return stem ++ ".a"

/-- Compute per-port compile flags driven by `--use-port=name:k=v` options and settings. -/
def portOptionFlags (s : SettingsManager) (spec : PortSpec)
    (reqOpt : Option PortRequest := none) : Array String := Id.run do
  if spec.name == "sdl2_image" then
    let fmts := effectivePortFormats s "sdl2_image" reqOpt
    if fmts.isEmpty then return spec.buildFlags
    let mut fs : Array String := #["-Wno-format-security", "-Wno-unsequenced"]
    for f in fmts do
      fs := fs.push s!"-DLOAD_{f.toUpper}"
    return fs
  else if spec.name == "sdl2_mixer" then
    let fmts := effectivePortFormats s "sdl2_mixer" reqOpt
    if fmts.isEmpty then return spec.buildFlags
    let mut fs : Array String := #["-DMUSIC_WAV", "-Wno-unsequenced"]
    if fmts.contains "ogg" then fs := fs.push "-DMUSIC_OGG"
    if fmts.contains "mp3" then fs := fs.push "-DMUSIC_MP3_MPG123"
    if fmts.contains "mod" then fs := fs.push "-DMUSIC_MOD_MODPLUG"
    if fmts.contains "mid" then fs := fs.push "-DMUSIC_MID_TIMIDITY"
    return fs
  else if spec.name == "contrib.glfw3" then
    let mut fs := spec.buildFlags
    if let some req := reqOpt then
      if req.options.get? "disableWarning" == some "true" then fs := fs.push "-DEMSCRIPTEN_GLFW3_DISABLE_WARNING"
      if req.options.get? "disableJoystick" == some "true" then fs := fs.push "-DEMSCRIPTEN_GLFW3_DISABLE_JOYSTICK"
      if req.options.get? "disableMultiWindow" == some "true" then fs := fs.push "-DEMSCRIPTEN_GLFW3_DISABLE_MULTI_WINDOW_SUPPORT"
    return fs
  else
    return spec.buildFlags

/-- Resolve the unpacked source root directory inside `<cache>/ports/<name>` (respecting `spec.subdir`). -/
private def resolvePortSourceDir (baseDir : System.FilePath) (spec : PortSpec) : IO System.FilePath := do
  if !spec.subdir.isEmpty then
    let sub := baseDir / spec.subdir
    if ← sub.isDir then return sub
  return baseDir

/-- Verify an unpacked port directory actually contains its expected header/source subtrees (self-heals corrupt legacy caches). -/
private def isPortTreeIntact (portDir : System.FilePath) (spec : PortSpec) : IO Bool := do
  if !(← portDir.isDir) then return false
  let srcDir ← resolvePortSourceDir portDir spec
  if !spec.headerSrcSubdir.isEmpty && !(← (srcDir / spec.headerSrcSubdir).isDir) then
    return false
  if !spec.srcSubdir.isEmpty && !(← (srcDir / spec.srcSubdir).isDir) then
    return false
  if let some (firstSrc : String) := spec.explicitSrcs[0]? then
    let srcRoot := if spec.srcSubdir.isEmpty then srcDir else srcDir / spec.srcSubdir
    if !(← isRegularFile (srcRoot / System.FilePath.mk firstSrc)) then
      return false
  return true

/--
Fetch, SHA-512 verify, and atomically unpack a port archive into `<cache>/ports/<name>` under `cache.lock`
(enforcing `FROZEN_CACHE` and temp-dir extract-and-rename so concurrent readers never observe partial trees — `#51`).
-/
def retrievePort (cfg : Config) (cache : Cache) (spec : PortSpec) : IO System.FilePath := do
  let localPorts ← parseLocalPortsEnv
  if let some lp := localPorts.get? spec.name then
    return ← resolvePortSourceDir lp spec
  let portDir := cache.rootDir / "ports" / spec.name
  if ← isPortTreeIntact portDir spec then
    return ← resolvePortSourceDir portDir spec
  if cache.frozenCache then
    throw (IO.userError s!"FROZEN_CACHE is set, but port '{spec.name}' is not present in cache")
  if spec.url.isEmpty then
    throw (IO.userError s!"port '{spec.name}' has no local cache or download URL (set EMCC_LOCAL_PORTS={spec.name}=/path)")
  cache.lock.withLock do
    if ← isPortTreeIntact portDir spec then
      return ← resolvePortSourceDir portDir spec
    let portsRoot := cache.rootDir / "ports"
    safeEnsureDirs portsRoot
    let archiveExt :=
      if spec.url.endsWith ".zip" then ".zip"
      else if spec.url.endsWith ".tar.xz" then ".tar.xz"
      else if spec.url.endsWith ".tar.bz2" then ".tar.bz2"
      else if spec.url.endsWith ".tgz" then ".tgz"
      else ".tar.gz"
    let archivePath := portsRoot / (spec.name ++ archiveExt)
    let pid ← IO.Process.getPID
    if !(← isRegularFile archivePath) then
      let archiveTmp := System.FilePath.mk (archivePath.toString ++ s!".tmp.{pid}")
      try
        checkCall cfg "curl" #["-fsSL", "-o", archiveTmp.toString, spec.url]
        if !spec.sha512.isEmpty then
          let data ← IO.FS.readBinFile archiveTmp
          let actual := Encoding.sha512Hex data
          if actual.toLower != spec.sha512.toLower then
            throw (IO.userError s!"port '{spec.name}' SHA-512 mismatch: expected {spec.sha512}, got {actual}")
        IO.FS.rename archiveTmp archivePath
      catch e =>
        try IO.FS.removeFile archiveTmp catch _ => pure ()
        throw e
    else if !spec.sha512.isEmpty then
      let data ← IO.FS.readBinFile archivePath
      let actual := Encoding.sha512Hex data
      if actual.toLower != spec.sha512.toLower then
        throw (IO.userError s!"port '{spec.name}' SHA-512 mismatch: expected {spec.sha512}, got {actual}")
    let stageDir := portsRoot / s!"{spec.name}.tmp.{pid}"
    removeRecursive stageDir
    safeEnsureDirs stageDir
    try
      if archiveExt == ".zip" then
        checkCall cfg "unzip" #["-q", "-o", archivePath.toString, "-d", stageDir.toString]
      else
        checkCall cfg "tar" #["-xf", archivePath.toString, "-C", stageDir.toString]
      if ← portDir.pathExists then
        removeRecursive portDir
      IO.FS.rename stageDir portDir
    catch e =>
      removeRecursive stageDir
      throw e
    resolvePortSourceDir portDir spec

/-- Copy pre-generated config headers from `EMSCRIPTEN_ROOT/tools/ports/...` into the unpacked port source tree. -/
private def applyPortConfigCopies (cfg : Config) (spec : PortSpec) (sourceDir : System.FilePath) : IO Unit := do
  for (relSrc, relDst) in spec.configCopies do
    let srcPath := cfg.pathFromRoot ("tools/ports/" ++ relSrc)
    let dstPath := sourceDir / relDst
    if ← isRegularFile srcPath then
      safeEnsureDirs (System.FilePath.mk (pathDirname dstPath.toString))
      copyFile srcPath dstPath

/-- Generate a `pkg-config` `.pc` file under `<sysroot>/lib/pkgconfig/<name>.pc`. -/
private def writePortPkgConfig (cache : Cache) (spec : PortSpec) : IO Unit := do
  if spec.pkgConfigName.isEmpty || cache.frozenCache then return
  let pcDir := cache.rootDir / "sysroot" / "lib" / "pkgconfig"
  safeEnsureDirs pcDir
  let pcPath := pcDir / (spec.pkgConfigName ++ ".pc")
  let content :=
    s!"Name: {spec.pkgConfigName}\nDescription: {spec.description}\nVersion: {spec.pkgConfigVersion}\nLibs: {spec.pkgConfigFlags}\nCflags: {spec.pkgConfigFlags}\n"
  writeFileAtomic pcPath content.toUTF8

/-- Fuel-bounded recursive copy of public header files (`*.h`, `*.hpp`, `*.hh`) from `srcDir` into `dstDir`. -/
private def copyPortHeadersFuel : Nat → System.FilePath → System.FilePath → Bool → IO Unit
  | 0, _, _, _ => pure ()
  | fuel + 1, srcDir, dstDir, recursive => do
    if !(← srcDir.isDir) then return
    safeEnsureDirs dstDir
    for entry in (← srcDir.readDir) do
      let nm := entry.fileName
      if nm.startsWith "." || nm == "test" || nm == "tests" || nm == "examples" || nm == "doc" || nm == "contrib" then
        continue
      if ← entry.path.isDir then
        if recursive then copyPortHeadersFuel fuel entry.path (dstDir / nm) true
      else if nm.endsWith ".h" || nm.endsWith ".hpp" || nm.endsWith ".hh" then
        copyFile entry.path (dstDir / nm)

private def copyPortHeaders (srcDir dstDir : System.FilePath) (recursive : Bool := true) : IO Unit :=
  copyPortHeadersFuel 64 srcDir dstDir recursive

/-- Fuel-bounded recursive collector of C/C++ source files for a port (honoring `excludeDirs` and `excludeFiles`). -/
private def collectPortSourcesFuel : Nat → System.FilePath → Array String → Array String → IO (Array System.FilePath)
  | 0, _, _, _ => pure #[]
  | fuel + 1, dir, excludeDirs, excludeFiles => do
    if !(← dir.isDir) then return #[]
    let defaultSkipDirs : Array String := #["test", "tests", "example", "examples", "bench", "benchmark", "demo", "contrib", "doc", "docs"]
    let mut out : Array System.FilePath := #[]
    let entries := (← dir.readDir).qsort fun a b => a.fileName < b.fileName
    for entry in entries do
      let nm := entry.fileName
      if nm.startsWith "." then continue
      if ← entry.path.isDir then
        if defaultSkipDirs.contains nm || excludeDirs.contains nm then continue
        out := out ++ (← collectPortSourcesFuel fuel entry.path excludeDirs excludeFiles)
      else if nm.endsWith ".c" || nm.endsWith ".cc" || nm.endsWith ".cpp" || nm.endsWith ".cxx" then
        let stem := unsuffixedBasename nm
        if excludeFiles.contains nm || excludeFiles.contains stem then continue
        out := out.push entry.path
    return out

private def collectPortSources (dir : System.FilePath)
    (excludeDirs excludeFiles : Array String) : IO (Array System.FilePath) :=
  collectPortSourcesFuel 64 dir excludeDirs excludeFiles

/-- Install headers (and config copies + pkg-config) from a port directory into `<sysroot>/include`. -/
def installPortHeaders (cfg : Config) (cache : Cache) (spec : PortSpec) (sourceDir : System.FilePath) : IO Unit := do
  if cache.frozenCache then return
  applyPortConfigCopies cfg spec sourceDir
  let hasInc ← (sourceDir / "include").isDir
  let hdrSrc :=
    if !spec.headerSrcSubdir.isEmpty then sourceDir / spec.headerSrcSubdir
    else if hasInc then sourceDir / "include"
    else sourceDir
  if !spec.headerInstallTarget.isEmpty then
    copyPortHeaders hdrSrc (cache.getIncludeDir / spec.headerInstallTarget) true
  else
    -- Install top-level headers into `<sysroot>/include` AND `<sysroot>/include/<port>`
    if ← hdrSrc.isDir then
      safeEnsureDirs cache.getIncludeDir
      for entry in (← hdrSrc.readDir) do
        let nm := entry.fileName
        if !(← entry.path.isDir) && (nm.endsWith ".h" || nm.endsWith ".hpp") then
          copyFile entry.path (cache.getIncludeDir / nm)
    copyPortHeaders hdrSrc (cache.getIncludeDir / spec.name) true
  -- Extra per-port header subtrees
  if spec.name == "contrib.libwebp" then
    let syuvSrc := sourceDir / "sharpyuv"
    let syuvDst := cache.getIncludeDir / "webp" / "sharpyuv"
    safeEnsureDirs syuvDst
    for hdr in #["sharpyuv.h", "sharpyuv_csp.h"] do
      if ← isRegularFile (syuvSrc / hdr) then
        copyFile (syuvSrc / hdr) (syuvDst / hdr)
  else if spec.name == "emdawnwebgpu" then
    if ← (sourceDir / "webgpu" / "include" / "webgpu").isDir then
      copyPortHeaders (sourceDir / "webgpu" / "include" / "webgpu") (cache.getIncludeDir / "webgpu") true
    if ← (sourceDir / "webgpu_cpp" / "include" / "webgpu").isDir then
      copyPortHeaders (sourceDir / "webgpu_cpp" / "include" / "webgpu") (cache.getIncludeDir / "webgpu") true
  writePortPkgConfig cache spec

/--
Build a port's static archive (`lib<port>.a`) from source using ONLY LLVM `clang`/`clang++` + `llvm-ar`
(100% Pure Lean, zero Python!), following its exact upstream recipe, `AbiFingerprint`, `FROZEN_CACHE`,
and atomic temp-file publish (`#50`, `#51`).
-/
def buildPort (cfg : Config) (cache : Cache) (s : SettingsManager) (opts : EmccOptions)
    (spec : PortSpec) (force : Bool := false) (reqOpt : Option PortRequest := none) : IO (Option System.FilePath) := do
  let effLib := portEffectiveLibName s spec reqOpt
  let libPath := cache.getLibName s opts effLib
  let hdrDir := cache.getIncludeDir / (if !spec.headerInstallTarget.isEmpty then spec.headerInstallTarget else spec.name)
  if !force && !spec.headerOnly && !spec.libName.isEmpty && (← isRegularFile libPath) && (cache.frozenCache || (← hdrDir.isDir)) then
    return some libPath

  let sourceDir ← retrievePort cfg cache spec
  installPortHeaders cfg cache spec sourceDir
  if spec.headerOnly || spec.libName.isEmpty then
    return none

  if !force && (← isRegularFile libPath) then
    return some libPath
  if cache.frozenCache then
    throw (IO.userError s!"FROZEN_CACHE is set, but port library '{effLib}' is not present in cache")

  cache.lock.withLock do
    if !force && (← isRegularFile libPath) then
      return some libPath

    let hasSrc ← (sourceDir / "src").isDir
    let srcRoot :=
      if !spec.srcSubdir.isEmpty then sourceDir / spec.srcSubdir
      else if spec.name == "contrib.libwebp" then sourceDir
      else if spec.explicitSrcs.isEmpty && hasSrc then sourceDir / "src"
      else sourceDir

    let srcs : Array System.FilePath ←
      if !spec.explicitSrcs.isEmpty then do
        let mut list := spec.explicitSrcs
        if s.getBool "PTHREADS" then list := list ++ spec.pthreadSrcs
        else list := list ++ spec.nonPthreadSrcs
        let mut paths : Array System.FilePath := #[]
        for rel in list do
          let p := srcRoot / rel
          if ← isRegularFile p then paths := paths.push p
        pure paths
      else
        collectPortSources srcRoot spec.excludeDirs spec.excludeFiles

    if srcs.isEmpty then
      return none

    let fp := AbiFingerprint.fromSettings s opts
    let buildDir := cache.rootDir / "ports-builds" / (unsuffixedBasename effLib)
    safeEnsureDirs buildDir
    safeEnsureDirs (System.FilePath.mk (pathDirname libPath.toString))

    let mut commonFlags : Array String := #[
      "-target", fp.targetTriple,
      s!"--sysroot={cache.rootDir / "sysroot"}",
      "-O2",
      "-Wno-unused-command-line-argument",
      "-I" ++ sourceDir.toString,
      "-I" ++ (sourceDir / "include").toString,
      "-I" ++ (cache.getIncludeDir / spec.name).toString,
      "-I" ++ cache.getIncludeDir.toString
    ]
    for sub in spec.extraIncludeSubdirs do
      commonFlags := commonFlags.push ("-I" ++ (sourceDir / sub).toString)
    for sub in spec.sysrootIncludeDirs do
      commonFlags := commonFlags.push ("-I" ++ (cache.getIncludeDir / sub).toString)
    commonFlags := commonFlags ++ portOptionFlags s spec reqOpt
    if fp.pic then
      commonFlags := commonFlags ++ #["-fPIC", "-fvisibility=default"]
    match fp.threadMode with
    | .pthreads =>
      commonFlags := commonFlags ++ #["-pthread", "-matomics", "-mbulk-memory"] ++ spec.pthreadFlags
    | .wasmWorkers =>
      commonFlags := commonFlags ++ #["-matomics", "-mbulk-memory"] ++ spec.pthreadFlags
    | .single =>
      commonFlags := commonFlags ++ spec.nonPthreadFlags
    match fp.longjmpMode with
    | .emscripten =>
      commonFlags := commonFlags ++ #["-mllvm", "-enable-emscripten-sjlj"]
    | .wasmLegacy =>
      commonFlags := commonFlags ++ #["-mllvm", "-wasm-enable-sjlj", "-mexception-handling", "-mllvm", "-wasm-use-legacy-eh"]
    | .wasmExnref =>
      commonFlags := commonFlags ++ #["-mllvm", "-wasm-enable-sjlj", "-mexception-handling", "-mllvm", "-wasm-use-legacy-eh=false"]
    | .none => pure ()
    match fp.lto with
    | .thin => commonFlags := commonFlags.push "-flto=thin"
    | .full => commonFlags := commonFlags.push "-flto"
    | .none => pure ()

    let mut objs : Array String := #[]
    for idx in [:srcs.size] do
      if let some src := srcs[idx]? then
        let isCxx := src.toString.endsWith ".cpp" || src.toString.endsWith ".cc" || src.toString.endsWith ".cxx"
        let objPath := buildDir / s!"{idx}_{unsuffixedBasename src.toString}.o"
        let compiler := cfg.clangTool isCxx
        let mut cmd := commonFlags
        if isCxx then
          cmd := cmd ++ #[
            "-I" ++ (cache.getIncludeDir / "c++" / "v1").toString
          ] ++ (match fp.ehMode with
            | .none => #["-fno-exceptions"]
            | .emscripten => #["-femscripten-exceptions"]
            | .wasmLegacy => #["-fwasm-exceptions", "-mllvm", "-wasm-use-legacy-eh"]
            | .wasmExnref => #["-fwasm-exceptions", "-mllvm", "-wasm-use-legacy-eh=0"]) ++
            (if fp.rtti then #["-frtti"] else #["-fno-rtti"])
        cmd := cmd ++ #["-c", src.toString, "-o", objPath.toString]
        checkCall cfg compiler cmd
        objs := objs.push objPath.toString

    let pid ← IO.Process.getPID
    let stageLib := System.FilePath.mk (libPath.toString ++ s!".tmp.{pid}")
    try
      removeRecursive stageLib
      checkCall cfg (cfg.llvmTool "llvm-ar") (#["rcs", stageLib.toString] ++ objs)
      IO.FS.rename stageLib libPath
    catch e =>
      try IO.FS.removeFile stageLib catch _ => pure ()
      throw e
    return some libPath

/-- Print `--show-ports` catalog to stdout. -/
def showPorts : IO Unit := do
  IO.println "Available ports:"
  for p in allOfficialPorts do
    let depNote := if p.deps.isEmpty then "" else s!" (deps: {", ".intercalate p.deps.toList})"
    IO.println s!"    {p.name} ({p.description}){depNote}"

/-- Clear `<cache>/ports` and port libraries (`--clear-ports`). -/
def clearPorts (cache : Cache) : IO Unit := do
  cache.lock.withLock do
    removeRecursive (cache.rootDir / "ports")
    removeRecursive (cache.rootDir / "ports-builds")

/-- Add compile flags for all active ports (`-I<sysroot>/include/<port>`, etc.). -/
def portsAddCflags (cache : Cache) (s : SettingsManager) (usePorts : Array String) : Array String := Id.run do
  let reqs := getRequestedPorts s usePorts
  let ordered := resolvePortOrder reqs {} (some s)
  let mut flags : Array String := #[]
  for p in ordered do
    let incDir := cache.getIncludeDir / p.name
    flags := flags.push ("-I" ++ incDir.toString)
    for sub in p.sysrootIncludeDirs do
      flags := flags.push ("-isystem") |>.push (cache.getIncludeDir / sub).toString
    if p.name == "boost_headers" then
      flags := flags.push "-DBOOST_ALL_NO_LIB"
  return dedupPreserveOrder flags

/-- Prepare headers (fetching & installing on-demand if needed) & return extra `-I` flags prior to compilation. -/
def portsPrepareHeaders (cfg : Config) (cache : Cache) (s : SettingsManager) (usePorts : Array String) : IO (Array String) := do
  let reqs := getRequestedPorts s usePorts
  if reqs.isEmpty then return #[]
  let localPorts ← parseLocalPortsEnv
  let ordered := resolvePortOrder reqs localPorts (some s)
  let mut flags : Array String := #[]
  for p in ordered do
    let mut pDirOpt : Option System.FilePath := none
    if let some lp := localPorts.get? p.name then
      pDirOpt := some (← resolvePortSourceDir lp p)
    else
      let cachedDir := cache.rootDir / "ports" / p.name
      if ← isPortTreeIntact cachedDir p then
        pDirOpt := some (← resolvePortSourceDir cachedDir p)
      else if !cfg.skipSubprocs && !p.url.isEmpty then
        pDirOpt := some (← retrievePort cfg cache p)
    if let some pDir := pDirOpt then
      installPortHeaders cfg cache p pDir
      flags := flags.push ("-I" ++ (cache.getIncludeDir / p.name).toString)
      if p.headerInstallTarget.isEmpty then
        flags := flags.push ("-I" ++ pDir.toString)
        if ← (pDir / "include").isDir then
          flags := flags.push ("-I" ++ (pDir / "include").toString)
      else
        flags := flags.push ("-I" ++ (cache.getIncludeDir / p.headerInstallTarget).toString)
    else
      flags := flags.push ("-I" ++ (cache.getIncludeDir / p.name).toString)
    for sub in p.sysrootIncludeDirs do
      flags := flags.push ("-I" ++ (cache.getIncludeDir / sub).toString)
    if p.name == "boost_headers" then
      flags := flags.push "-DBOOST_ALL_NO_LIB"
  return dedupPreserveOrder flags

/-- Collect (and build on-demand from `EMCC_LOCAL_PORTS`, cache, or official upstream URL) port `.a` paths for `wasm-ld`. -/
def portsGetLibs (cfg : Config) (cache : Cache) (s : SettingsManager) (opts : EmccOptions) (usePorts : Array String) : IO (Array String) := do
  let reqs := getRequestedPorts s usePorts
  if reqs.isEmpty then return #[]
  let mut reqByName : Std.HashMap String PortRequest := {}
  for r in reqs do reqByName := reqByName.insert r.name r
  let localPorts ← parseLocalPortsEnv
  let ordered := resolvePortOrder reqs localPorts (some s)
  let mut libs : Array String := #[]
  for p in ordered do
    if !p.headerOnly && !p.libName.isEmpty then
      let reqOpt := reqByName.get? p.name
      let effLib := portEffectiveLibName s p reqOpt
      let libPath := cache.getLibName s opts effLib
      let hasLocal := localPorts.contains p.name
      let hasCachedSrc ← (cache.rootDir / "ports" / p.name).isDir
      if ← isRegularFile libPath then
        if hasLocal then
          if let some built ← buildPort cfg cache s opts p true reqOpt then
            libs := libs.push built.toString
          else
            libs := libs.push libPath.toString
        else
          libs := libs.push libPath.toString
      else if hasLocal || hasCachedSrc || (!cfg.skipSubprocs && !p.url.isEmpty) then
        if let some built ← buildPort cfg cache s opts p false reqOpt then
          libs := libs.push built.toString
  -- Reverse so dependents precede their dependencies for GNU/LLD archive resolution (e.g., libpng before libz!)
  return libs.reverse

/-- Apply port linker setup (`JS_LIBRARIES` additions, etc.) to `SettingsManager`. -/
def portsLinkerSetup (s : SettingsManager) (usePorts : Array String) : SettingsManager := Id.run do
  let reqs := getRequestedPorts s usePorts
  let ordered := resolvePortOrder reqs {} (some s)
  let mut cur := s
  let mut jsLibs := cur.getList "JS_LIBRARIES"
  for p in ordered do
    for jl in p.jsLibs do
      if !jsLibs.contains jl then jsLibs := jsLibs.push jl
  cur := cur.setRaw "JS_LIBRARIES" (.list jsLibs)
  return cur

end LeanEmscripten
