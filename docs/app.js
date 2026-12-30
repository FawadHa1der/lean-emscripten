/* ==========================================================================
   Elastic Linear Stack — Interactive Diagrams & Execution Simulator
   Pure vanilla ES6+, zero external dependencies.
   ========================================================================== */

(function () {
  "use strict";

  /* ------------------------------------------------------------------------
     0. Reading Progress & Active Section Highlight
     ------------------------------------------------------------------------ */
  const progressBar = document.getElementById("readingProgress");
  const navLinks = Array.from(document.querySelectorAll(".nav-links a"));
  const sections = navLinks
    .map((a) => document.querySelector(a.getAttribute("href")))
    .filter(Boolean);

  function updateScrollUi() {
    const scrollTop = window.scrollY;
    const docHeight = Math.max(1, document.documentElement.scrollHeight - window.innerHeight);
    if (progressBar) {
      progressBar.style.width = Math.min(100, (scrollTop / docHeight) * 100).toFixed(2) + "%";
    }
    let currentId = sections[0] ? sections[0].id : "";
    for (const sec of sections) {
      if (sec.getBoundingClientRect().top <= 140) {
        currentId = sec.id;
      }
    }
    for (const a of navLinks) {
      a.classList.toggle("active", a.getAttribute("href") === "#" + currentId);
    }
  }
  window.addEventListener("scroll", updateScrollUi, { passive: true });
  updateScrollUi();

  /* ------------------------------------------------------------------------
     1. Interactive Diagram 1: The Three Stacks in WebAssembly
     ------------------------------------------------------------------------ */
  (function initThreeStacks() {
    const stage = document.getElementById("threeStacksStage");
    if (!stage) return;

    let mode = "standard"; // "standard" | "elastic"
    const D_SEG = 128;
    const BROWSER_LIMIT_FRAMES = 1200; // ~512 KiB / ~440 B native frame
    const FRAME_BYTES_NATIVE = 440;
    const FRAME_BYTES_SPILL = 48;
    const SLAB_BYTES = 1048576; // 1 MiB

    const slider = document.getElementById("depthSlider");
    const depthVal = document.getElementById("depthSliderVal");
    const dsegInfo = document.getElementById("dsegInfo");
    const segCountVal = document.getElementById("segCountVal");

    const cardNative = document.getElementById("cardNative");
    const fillNative = document.getElementById("fillNative");
    const capNative = document.getElementById("capNative");

    const fillMem0 = document.getElementById("fillMem0");
    const capMem0 = document.getElementById("capMem0");

    const fillMem1 = document.getElementById("fillMem1");
    const capMem1 = document.getElementById("capMem1");

    const banner = document.getElementById("threeStacksBanner");

    stage.querySelectorAll("[data-mode]").forEach((btn) => {
      btn.addEventListener("click", () => {
        stage.querySelectorAll("[data-mode]").forEach((b) => {
          b.classList.remove("active");
          b.setAttribute("aria-selected", "false");
        });
        btn.classList.add("active");
        btn.setAttribute("aria-selected", "true");
        mode = btn.dataset.mode;
        render();
      });
    });

    slider.addEventListener("input", render);

    function formatBytes(b) {
      if (b === 0) return "0 B";
      if (b < 1024) return b + " B";
      if (b < 1048576) return (b / 1024).toFixed(1) + " KiB";
      return (b / 1048576).toFixed(2) + " MiB";
    }

    function render() {
      const depth = parseInt(slider.value, 10);
      depthVal.textContent = depth.toLocaleString();

      const mem0LimitBytes = 8 * 1048576; // 8 MiB DEFAULT_PTHREAD_STACK_SIZE

      if (mode === "standard") {
        dsegInfo.style.display = "none";
        const crashed = depth > BROWSER_LIMIT_FRAMES;
        const effectiveDepth = crashed ? BROWSER_LIMIT_FRAMES : depth;
        const mem0UsedBytes = effectiveDepth * 64;
        const mem0Pct = Math.min(95, Math.max(3, (mem0UsedBytes / mem0LimitBytes) * 100));
        fillMem0.style.height = mem0Pct.toFixed(1) + "%";
        capMem0.innerHTML =
          `__stack_pointer used${crashed ? " at crash" : ""}: <strong>${formatBytes(mem0UsedBytes)}</strong> / 8.00 MiB<br>` +
          `Elastic Stack writes to memory[0]: <strong>0 bytes</strong>`;

        const nativeBytes = depth * FRAME_BYTES_NATIVE;
        const pct = Math.min(100, (depth / (BROWSER_LIMIT_FRAMES / 0.82)) * 100);

        fillNative.style.height = Math.max(3, pct).toFixed(1) + "%";
        fillNative.className = "meter-fill " + (crashed ? "native-crash" : "native-ok");
        cardNative.classList.toggle("crashed", crashed);

        capNative.innerHTML =
          `Needed native frames: <strong>${depth.toLocaleString()}</strong> (~${formatBytes(nativeBytes)})<br>` +
          `Status: <strong>${crashed ? "OVERFLOWED (> 512 KiB)" : "Within browser budget"}</strong>`;

        fillMem1.style.height = "0%";
        capMem1.innerHTML = `Not allocated (single-memory Emscripten build).<br>Spilled frames: <strong>0</strong>`;

        if (crashed) {
          banner.className = "crash-banner err";
          banner.innerHTML =
            `<span>✗ CRASH at depth ${BROWSER_LIMIT_FRAMES.toLocaleString()}: <strong>RangeError: Maximum call stack size exceeded</strong></span>` +
            `<span>memory[0] still had ${formatBytes(mem0LimitBytes - mem0UsedBytes)} free!</span>`;
        } else {
          banner.className = "crash-banner ok";
          banner.innerHTML =
            `<span>✓ Running natively (depth ${depth.toLocaleString()} ≤ ${BROWSER_LIMIT_FRAMES.toLocaleString()} browser cliff)</span>` +
            `<span>Try sliding past 1,200 →</span>`;
        }
      } else {
        dsegInfo.style.display = "flex";
        const mem0UsedBytes = depth * 64;
        const mem0Pct = Math.min(95, Math.max(3, (mem0UsedBytes / mem0LimitBytes) * 100));
        fillMem0.style.height = mem0Pct.toFixed(1) + "%";
        capMem0.innerHTML =
          `__stack_pointer used: <strong>${formatBytes(mem0UsedBytes)}</strong> / 8.00 MiB<br>` +
          `Elastic Stack writes to memory[0]: <strong>0 bytes</strong>`;

        const segIdx = Math.floor((depth - 1) / D_SEG);
        const nativeInSeg = ((depth - 1) % D_SEG) + 1;
        const spilledFrames = Math.max(0, depth - nativeInSeg);
        const spilledBytes = spilledFrames === 0 ? 0 : 256 + spilledFrames * FRAME_BYTES_SPILL + segIdx * 4;
        const slabs = spilledBytes === 0 ? 0 : Math.ceil(spilledBytes / SLAB_BYTES);
        const allocatedBytes = slabs * SLAB_BYTES;
        const maxCapBytes = 64 * 1048576;

        segCountVal.textContent = "#" + (segIdx + 1) + " (gSegDepth=" + segIdx + ")";

        // Native stack oscillates safely within [1..D_SEG] — tiny fraction of 1,200 cliff!
        const nativePct = (nativeInSeg / (BROWSER_LIMIT_FRAMES / 0.82)) * 100;
        fillNative.style.height = Math.max(3, nativePct).toFixed(1) + "%";
        fillNative.className = "meter-fill native-ok";
        cardNative.classList.remove("crashed");

        capNative.innerHTML =
          `Native frames: <strong>${nativeInSeg} / ${D_SEG}</strong> (~${formatBytes(nativeInSeg * FRAME_BYTES_NATIVE)})<br>` +
          `Bounded <code>O(D_seg)</code> — <strong>${((nativeInSeg / BROWSER_LIMIT_FRAMES) * 100).toFixed(1)}%</strong> of browser cliff`;

        const capPct = (spilledBytes / maxCapBytes) * 100;
        fillMem1.style.height = (spilledFrames === 0 ? 0 : Math.max(3, capPct)).toFixed(1) + "%";
        capMem1.innerHTML =
          `Spilled frames: <strong>${spilledFrames.toLocaleString()}</strong> (<code>gSp</code> = ${formatBytes(spilledBytes)}, ${capPct.toFixed(1)}% of 64 MiB cap)<br>` +
          `Slabs grown (<code>memory.grow $1</code> × 16 pages): <strong>${slabs} × 1 MiB</strong> (${formatBytes(allocatedBytes)})`;

        banner.className = "crash-banner ok";
        banner.innerHTML =
          `<span>✓ SAFE at depth ${depth.toLocaleString()}: native depth capped at <strong>${nativeInSeg} ≤ ${D_SEG}</strong> (${segIdx} spilled segments)</span>` +
          `<span>Zero memory[0] writes · Pthread-isolated</span>`;
      }
    }

    render();
  })();

  /* ------------------------------------------------------------------------
     2. Interactive Diagram 2: Call-Graph & Target Selection Explorer
     ------------------------------------------------------------------------ */
  (function initCallGraph() {
    const stage = document.getElementById("callGraphStage");
    if (!stage) return;

    const svg = document.getElementById("callGraphSvg");
    const inspector = document.getElementById("cgInspector");
    const footer = document.getElementById("cgFooter");

    let mode = "indirect"; // "indirect" | "ignore" | "only"
    let selectedId = "eval";

    const nodes = [
      { id: "entry",   label: "main_entry",   sub: "export",          x: 75,  y: 70,  kind: "fn" },
      { id: "eval",    label: "eval_expr",    sub: "direct cycle",    x: 245, y: 70,  kind: "fn" },
      { id: "apply",   label: "apply_fn",     sub: "direct cycle",    x: 430, y: 70,  kind: "fn" },
      { id: "bridge",  label: "dispatch",     sub: "calls table",     x: 245, y: 195, kind: "fn" },
      { id: "hub",     label: "Sig Hub (i32→i32)", sub: "virtual O(V+E)", x: 430, y: 195, kind: "hub" },
      { id: "closure", label: "user_closure", sub: "in elem table",   x: 595, y: 195, kind: "fn" },
      { id: "leaf",    label: "hash_u64",     sub: "pure leaf",       x: 85,  y: 320, kind: "fn" },
      { id: "cb",      label: "js_callback",  sub: "import / cb",     x: 280, y: 320, kind: "fn" },
      { id: "refFn",   label: "gc_node_ref",  sub: "((ref $node))→i32", x: 525, y: 320, kind: "fn" }
    ];

    const edges = [
      { from: "entry",   to: "eval",    type: "direct" },
      { from: "eval",    to: "apply",   type: "direct", curve: -24 },
      { from: "apply",   to: "eval",    type: "direct", curve: 24 },
      { from: "eval",    to: "bridge",  type: "direct" },
      { from: "bridge",  to: "hub",     type: "indirect" },
      { from: "hub",     to: "closure", type: "indirect" },
      { from: "closure", to: "apply",   type: "direct", curve: -22 },
      { from: "eval",    to: "leaf",    type: "direct" },
      { from: "bridge",  to: "cb",      type: "direct" },
      { from: "cb",      to: "eval",    type: "reenter", curve: -45 },
      { from: "apply",   to: "refFn",   type: "direct", curve: -18 },
      { from: "refFn",   to: "apply",   type: "reenter", curve: -18 }
    ];

    function classifyNode(id) {
      if (id === "hub") {
        if (mode === "indirect") {
          return {
            role: "hub",
            badge: "Virtual Signature Hub (O(V+E))",
            detail: "Synthesized vertex <code>nDef + sigId</code> in <code>Target.lean</code>. Replaces an <code>O(N²)</code> indirect call clique with <code>O(V + E)</code> edges connecting <code>call_indirect</code> callers to address-taken callees of matching signature."
          };
        }
        return {
          role: "untouched",
          badge: mode === "ignore" ? "Hub Disabled (IGNORE_INDIRECT=1)" : "Short-Circuited (ELASTIC_STACK_ONLY)",
          detail: mode === "ignore"
            ? "Indirect edges are omitted from SCC analysis. Calls from targets through <code>call_indirect</code> are routed via one tiny <code>depthIsoIndirect</code> helper per signature."
            : "Call-graph &amp; Tarjan SCC construction is completely skipped in <code>O(N)</code>! Every target in <code>m.elements</code> gets <code>exportWrapOf</code> (<code>alwaysRoot=true</code>) and indirect sites use <code>depthIsoIndirect</code>."
        };
      }

      if (id === "eval" || id === "apply") {
        return {
          role: "target",
          badge: "Instrumented Target (in finalTargetSet)",
          detail: id === "eval"
            ? "Part of the recursive SCC <code>{eval_expr ↔ apply_fn}</code>. Flattened by <code>flattenToASStmt</code>, wrapped with a 4-state prologue/epilogue, and reachable via <code>export_wrap</code> from uninstrumented callers."
            : "Mutually recursive with <code>eval_expr</code>. Shares the exact same <code>memory[1]</code> spill stack and 64-way chunked trampoline dispatcher."
        };
      }

      if (id === "bridge") {
        if (mode === "indirect") {
          return {
            role: "target",
            badge: "Instrumented Target (Indirect SCC Member)",
            detail: "In Default Indirect-SCC mode, <code>eval → dispatch → SigHub → user_closure → apply → eval</code> forms one giant SCC, pulling <code>dispatch</code> into <code>finalTargetSet</code>."
          };
        }
        if (mode === "ignore") {
          return {
            role: "depthIso",
            badge: "Depth-Isolated Non-Target (depthIsoWrap)",
            detail: "Not part of a direct-call cycle, but <code>canReenter[dispatch] == true</code> (it calls <code>js_callback</code> &amp; indirect table which can re-enter <code>eval_expr</code>). Wrapped in <code>depthIsoWrap</code> (saves &amp; zeroes <code>gDepth</code> before calling)."
          };
        }
        return {
          role: "depthIso",
          badge: "Depth-Isolated Non-Target (depthIsoWrap)",
          detail: "Excluded from <code>ELASTIC_STACK_ONLY=eval*,apply*</code>, yet <code>canReenter[dispatch] == true</code>. Calls from <code>eval_expr → dispatch</code> automatically go through <code>depthIsoWrap</code> so any re-entry into <code>eval_expr</code> starts a clean root trampoline!"
        };
      }

      if (id === "closure") {
        if (mode === "indirect") {
          return {
            role: "target",
            badge: "Instrumented Target (Pulled via Sig Hub)",
            detail: "Registered in <code>m.elements</code> with signature <code>(i32)→i32</code>. Connected via the Virtual Sig Hub, so it is instrumented and its table slot becomes <code>table_wrap</code>. On large runtimes (100k+ closures), this causes binary bloat!"
          };
        }
        return {
          role: "untouched",
          badge: "Untouched Zero-Overhead Closure",
          detail: "Left 100% unmodified at full native speed! Because <code>forceRootTableWrap = true</code>, any call from <code>user_closure → apply_fn</code> hits <code>export_wrap</code> cleanly without wrapping 100,000+ table closures."
        };
      }

      if (id === "entry") {
        return {
          role: "untouched",
          badge: "Untouched Acyclic Entry Point",
          detail: "Calls <code>eval_expr</code> from outside the target set. Its direct call is redirected to <code>export_wrap_eval</code> (<code>alwaysRoot = true</code>), installing the flat trampoline loop whenever a spill occurs."
        };
      }

      if (id === "leaf") {
        return {
          role: "untouched",
          badge: "Untouched Zero-Overhead Leaf (canReenter = false)",
          detail: "<code>computeCanReenterTarget</code> proves <code>hash_u64</code> makes zero calls to targets, imports, or indirect tables. It is <strong>not</strong> wrapped in <code>depthIsoWrap</code>—zero extra frames and zero overhead!"
        };
      }

      if (id === "cb") {
        if (mode === "indirect") {
          return {
            role: "depthIso",
            badge: "Depth-Isolated Import / Callback (depthIsoWrap)",
            detail: "In Default Indirect-SCC mode, <code>dispatch</code> is in <code>finalTargetSet</code> and calls <code>js_callback</code> directly. Because external imports have <code>canReenter = true</code>, <code>ElasticStack.lean:306-309</code> wraps <code>js_callback</code> in <code>depthIsoWrap</code>."
          };
        }
        return {
          role: "untouched",
          badge: "Untouched (Already Isolated at dispatch Boundary)",
          detail: "<code>ElasticStack.lean:302-309</code> only wraps direct non-target callees of <code>finalTargetList</code>. Since <code>dispatch</code> is not a target here, <code>eval_expr → dispatch</code> already zeroes <code>gDepth</code> via <code>depthIsoWrap</code>, so <code>js_callback</code> needs no redundant wrapper!"
        };
      }

      // refFn — concrete WasmGC typed ref ((ref $node)) in cycle {apply_fn ↔ gc_node_ref}
      if (mode === "only") {
        return {
          role: "depthIso",
          badge: "Depth-Isolated Outside Whitelist (depthIsoWrap)",
          detail: "Excluded from <code>ELASTIC_STACK_ONLY=eval*,apply*</code>. <code>apply_fn → gc_node_ref</code> gets <code>depthIsoWrap</code> and <code>gc_node_ref → apply_fn</code> enters via <code>export_wrap</code>. (Note: standard <code>funcref</code>/<code>externref</code>/<code>exnref</code> signatures are now <strong>fully spillable</strong> via <code>RefSpillTable</code> staging; only concrete WasmGC <code>(ref $t)</code> cycles cannot be spilled.)"
        };
      }
      return {
        role: "dropped",
        badge: "Fail-Closed Auto-SCC Cycle (WasmGC (ref $node))",
        detail: "Takes a concrete WasmGC typed ref <code>(ref $node)</code> (which has no default null value for a side table) inside cycle <code>apply_fn ↔ gc_node_ref</code>. Instead of silently dropping it and breaking spilling, <code>findUnspillableCycleFuncs</code> now <strong>fails closed at link time</strong> (Theorem <code>ES-17</code>), directing users to <code>ELASTIC_STACK_EXCLUDE</code> or <code>ELASTIC_STACK_ONLY</code>. By contrast, <code>funcref</code>, <code>externref</code>, and <code>exnref</code> cycles are now <strong>fully spillable</strong> via <code>RefSpillTable</code> staging (Issues #59 &amp; #61)!"
      };
    }

    const styles = {
      target:    { fill: "#f0fdfa", stroke: "#0f766e", text: "#0f766e" },
      hub:       { fill: "#eff6ff", stroke: "#1d4ed8", text: "#1d4ed8" },
      depthIso:  { fill: "#fff7ed", stroke: "#c2410c", text: "#c2410c" },
      untouched: { fill: "#f8fafc", stroke: "#64748b", text: "#334155" },
      dropped:   { fill: "#fef2f2", stroke: "#b91c1c", text: "#b91c1c" }
    };

    function render() {
      const nodeById = Object.fromEntries(nodes.map((n) => [n.id, n]));
      let html = `
        <defs>
          <marker id="arr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
            <path d="M 0 1.5 L 9 5 L 0 8.5 z" fill="#787166"></path>
          </marker>
          <marker id="arr-ind" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
            <path d="M 0 1.5 L 9 5 L 0 8.5 z" fill="#1d4ed8"></path>
          </marker>
          <marker id="arr-re" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
            <path d="M 0 1.5 L 9 5 L 0 8.5 z" fill="#c2410c"></path>
          </marker>
        </defs>`;

      // Edges
      for (const e of edges) {
        const a = nodeById[e.from];
        const b = nodeById[e.to];
        const isIndirectEdge = e.type === "indirect";
        const dimmed = isIndirectEdge && mode !== "indirect";
        const dx = b.x - a.x;
        const dy = b.y - a.y;
        const dist = Math.hypot(dx, dy) || 1;
        const padA = a.kind === "hub" ? 36 : 58;
        const padB = b.kind === "hub" ? 38 : 62;
        const sx = a.x + (dx / dist) * Math.min(padA, dist * 0.35);
        const sy = a.y + (dy / dist) * Math.min(26, dist * 0.35);
        const ex = b.x - (dx / dist) * Math.min(padB, dist * 0.35);
        const ey = b.y - (dy / dist) * Math.min(28, dist * 0.35);

        let d;
        if (e.curve) {
          const mx = (sx + ex) / 2 - (dy / dist) * e.curve;
          const my = (sy + ey) / 2 + (dx / dist) * e.curve;
          d = `M ${sx.toFixed(1)} ${sy.toFixed(1)} Q ${mx.toFixed(1)} ${my.toFixed(1)} ${ex.toFixed(1)} ${ey.toFixed(1)}`;
        } else {
          d = `M ${sx.toFixed(1)} ${sy.toFixed(1)} L ${ex.toFixed(1)} ${ey.toFixed(1)}`;
        }

        const stroke = e.type === "reenter" ? "#c2410c" : isIndirectEdge ? "#1d4ed8" : "#8c8478";
        const dash = e.type === "reenter" || isIndirectEdge ? 'stroke-dasharray="5 4"' : "";
        const marker = e.type === "reenter" ? "url(#arr-re)" : isIndirectEdge ? "url(#arr-ind)" : "url(#arr)";
        const opacity = dimmed ? "0.22" : "0.85";

        html += `<path d="${d}" fill="none" stroke="${stroke}" stroke-width="1.65" ${dash} opacity="${opacity}" marker-end="${marker}"></path>`;
      }

      // Nodes
      for (const n of nodes) {
        const info = classifyNode(n.id);
        const st = styles[info.role];
        const isSel = n.id === selectedId;
        const sw = isSel ? 2.8 : 1.5;

        if (n.kind === "hub") {
          html += `
            <g class="cg-node" data-node="${n.id}" transform="translate(${n.x}, ${n.y})">
              <rect x="-66" y="-24" width="132" height="48" rx="24" fill="${st.fill}" stroke="${st.stroke}" stroke-width="${sw}" stroke-dasharray="4 3"></rect>
              <text text-anchor="middle" y="-2" font-family="JetBrains Mono, monospace" font-size="10.5" font-weight="600" fill="${st.text}">${n.label}</text>
              <text text-anchor="middle" y="13" font-family="Inter, sans-serif" font-size="9.5" fill="#524d46">${n.sub}</text>
            </g>`;
        } else {
          html += `
            <g class="cg-node" data-node="${n.id}" transform="translate(${n.x}, ${n.y})">
              <rect x="-62" y="-24" width="124" height="48" rx="8" fill="${st.fill}" stroke="${st.stroke}" stroke-width="${sw}"></rect>
              <text text-anchor="middle" y="-2" font-family="JetBrains Mono, monospace" font-size="11" font-weight="600" fill="${st.text}">${n.label}</text>
              <text text-anchor="middle" y="13" font-family="Inter, sans-serif" font-size="9.5" fill="#524d46">${n.sub}</text>
            </g>`;
        }
      }

      svg.innerHTML = html;

      svg.querySelectorAll(".cg-node").forEach((g) => {
        g.addEventListener("click", () => {
          selectedId = g.dataset.node;
          render();
        });
      });

      // Inspector panel
      const selNode = nodeById[selectedId];
      const selInfo = classifyNode(selectedId);
      const st = styles[selInfo.role];
      inspector.innerHTML = `
        <div style="font-family:var(--font-mono);font-size:0.74rem;font-weight:700;color:${st.text};text-transform:uppercase;letter-spacing:0.04em;margin-bottom:0.35rem;">
          Selected Node
        </div>
        <div style="font-family:var(--font-mono);font-size:1.05rem;font-weight:700;margin-bottom:0.45rem;">
          ${selNode.label}
        </div>
        <div style="display:inline-block;font-size:0.76rem;font-weight:600;padding:0.2rem 0.55rem;border-radius:4px;background:${st.fill};color:${st.text};border:1px solid ${st.stroke};margin-bottom:0.8rem;">
          ${selInfo.badge}
        </div>
        <p style="font-size:0.86rem;color:var(--ink-secondary);margin:0;">${selInfo.detail}</p>
      `;

      // Mode summary footer
      const modeSummaries = {
        indirect: "<strong>Default Indirect-SCC Mode:</strong> 4 spillable targets (<code>eval_expr</code>, <code>apply_fn</code>, <code>dispatch</code>, <code>user_closure</code>); <code>js_callback</code> gets <code>depthIsoWrap</code>; pure leaf <code>hash_u64</code> gets zero wrappers. Concrete WasmGC cycle <code>gc_node_ref</code> fails closed (Theorem <code>ES-17</code>) unless excluded; standard <code>funcref</code>/<code>externref</code>/<code>exnref</code> cycles spill cleanly via <code>RefSpillTable</code>.",
        ignore: "<strong><code>-sELASTIC_STACK_IGNORE_INDIRECT=1</code>:</strong> 2 direct-SCC targets (<code>eval_expr</code>, <code>apply_fn</code>). <code>user_closure</code> stays 100% untouched; <code>dispatch</code> gets <code>depthIsoWrap</code> (already isolating <code>js_callback</code>); <code>hash_u64</code> gets zero wrappers. Concrete WasmGC cycle <code>gc_node_ref</code> fails closed unless excluded.",
        only: "<strong><code>-sELASTIC_STACK_ONLY=eval*,apply*</code>:</strong> O(N) surgical selection—exact 2 targets instrumented (protected from <code>-O2</code> inlining by <code>ES-19</code>), zero call-graph blowup, <code>gc_node_ref</code> &amp; <code>dispatch</code> safely depth-isolated, <code>return_call_indirect</code> preserved, and link fails closed if any glob matches 0 functions."
      };
      footer.innerHTML = modeSummaries[mode];
    }

    stage.querySelectorAll("[data-cg-mode]").forEach((btn) => {
      btn.addEventListener("click", () => {
        stage.querySelectorAll("[data-cg-mode]").forEach((b) => {
          b.classList.remove("active");
          b.setAttribute("aria-selected", "false");
        });
        btn.classList.add("active");
        btn.setAttribute("aria-selected", "true");
        mode = btn.dataset.cgMode;
        render();
      });
    });

    render();
  })();

  /* ------------------------------------------------------------------------
     3. Interactive Diagram 3: Transformation Anatomy Tabs
     ------------------------------------------------------------------------ */
  (function initAnatomyTabs() {
    const stage = document.getElementById("anatomyStage");
    if (!stage) return;
    const tabs = stage.querySelectorAll(".code-tab");
    const panes = stage.querySelectorAll(".code-pane");
    tabs.forEach((tab) => {
      tab.addEventListener("click", () => {
        tabs.forEach((t) => {
          t.classList.remove("active");
          t.setAttribute("aria-selected", "false");
        });
        panes.forEach((p) => p.classList.remove("active"));
        tab.classList.add("active");
        tab.setAttribute("aria-selected", "true");
        const target = document.getElementById(tab.dataset.tab);
        if (target) target.classList.add("active");
      });
    });
  })();

  /* ------------------------------------------------------------------------
     4. Centerpiece: Live Elastic Stack Execution Simulator
        Exact deterministic trace builder for 3 scenarios & D_seg in {2,3,4}
     ------------------------------------------------------------------------ */
  (function initSimulator() {
    const stage = document.getElementById("simStage");
    if (!stage) return;

    const CODE_LINES = [
      { id: "wrap",     text: "export_wrap: save gDepth; gDepth = 0; call root" },
      { id: "pro_inc",  text: "prologue [gState==0]: gDepth < D_seg → gDepth++" },
      { id: "leaf_hit", text: "depth_hit: stage args → mem1[0]; gState=1; ret 0" },
      { id: "call",     text: "call_site [callIdx=1]: $retTmp = call callee" },
      { id: "unwind",   text: "shared_epilogue [gState==1]: PUSH frame → mem1; ret 0" },
      { id: "tramp_go", text: "trampoline: push rootFnId; loop dispatch($curFn)" },
      { id: "base",     text: "base_case / exn: return value (or throw Wasm exn)" },
      { id: "tramp_rw", text: "trampoline: pop rootFnId; gState=2|3; rewind root" },
      { id: "pro_rew",  text: "prologue [gState==2|3]: POP frame from memory[1]" },
      { id: "leaf_res", text: "leaf_resume: gState=0; load mem1[0] / throw_ref!" },
      { id: "ret",      text: "normal_ret: compute result; gDepth=entryDepth; ret" }
    ];

    const SCENARIO_FORMULAS = {
      sum:    "<code>sum(n) = n ? n + sum(n - 1) : 0</code> → <code>sum(7) = 28</code>",
      mutual: "<code>even_sum(n) = n ? n + odd_sum(n-1) : 0</code> · <code>odd_sum(n) = 1 + even_sum(n-1)</code> → <code>even_sum(6) = 15</code>",
      throw:  "<code>try { worker(5)..worker(1) throws cpp_err(404) } catch (e) { return e + 1000 }</code> → <code>1404</code> (Modern Exnref EH)"
    };

    const STATE_LABELS = {
      0: { short: "0 (Norm)",  badge: "NORMAL",       cls: "s0" },
      1: { short: "1 (Unw)",   badge: "UNWIND",       cls: "s1" },
      2: { short: "2 (Rew)",   badge: "REWIND-RET",   cls: "s2" },
      3: { short: "3 (Throw)", badge: "REWIND-THROW", cls: "s3" }
    };

    const ARG_BUF = 256;
    const FRAME_SIZE = 24; // [callIdx(4) | isLeaf(4) | n(4) | ret(4) | s0(4) | s1(4)]
    const MARKER_SIZE = 4;

    function buildTrace(scenario, dSeg) {
      const steps = [];
      let gState = 0;
      let gDepth = 0;
      let gSegDepth = 0;
      let gNextFn = "—";
      let gIsLeaf = 0;
      let gSp = ARG_BUF;
      let gPendingExn = "null";
      let staging = "empty";
      let resultBadge = "running…";

      // Native call stack entries: { kind: "wrapper"|"trampoline"|"target", label, meta, status }
      const nativeStack = [];
      // Spill memory entries: { kind: "marker"|"frame", text, addr }
      const spillStack = [];

      function logicalDepth() {
        const activeTargets = nativeStack.filter((f) => f.kind === "target").length;
        const spilledTargets = spillStack.filter((f) => f.kind === "frame").length;
        return activeTargets + spilledTargets;
      }

      function nativeTargetDepth() {
        return nativeStack.filter((f) => f.kind === "target").length;
      }

      function snap(lineId, narration) {
        steps.push({
          gState,
          gDepth,
          gSegDepth,
          gNextFn,
          gIsLeaf,
          gSp,
          gPendingExn,
          staging,
          resultBadge,
          lineId,
          narration,
          nativeStack: nativeStack.map((x) => ({ ...x })),
          spillStack: spillStack.map((x) => ({ ...x })),
          natDepth: nativeTargetDepth(),
          logDepth: logicalDepth()
        });
      }

      const startN = scenario === "sum" ? 7 : 6;

      function fnNameFor(n) {
        if (scenario === "sum") return "sum";
        if (scenario === "mutual") return n % 2 === 0 ? "even_sum" : "odd_sum";
        return n === 6 ? "try_root" : "worker";
      }

      function fnIdLabelFor(fn) {
        if (fn === "sum" || fn === "even_sum" || fn === "try_root") return `#0 (${fn})`;
        return `#1 (${fn})`;
      }

      function combineVal(n, childVal) {
        if (scenario === "sum") return n + childVal;
        if (scenario === "mutual") return n % 2 === 0 ? childVal + n : childVal + 1;
        return childVal + 1;
      }

      // Step 0: JS enters export_wrap
      const rootFn = fnNameFor(startN);
      nativeStack.push({ kind: "wrapper", label: `export_wrap_${rootFn}(${startN})`, meta: "root boundary" });
      snap("wrap", `Host JS calls export ${rootFn}(${startN}). export_wrap saves caller gDepth, zeroes gDepth=0, and invokes instrumented ${rootFn}(${startN}).`);

      const segments = [];
      let curRootFn = rootFn;
      let curArgN = startN;
      let inTrampoline = false;
      let finalReturnValue = null;

      function runNormalSegment(argN) {
        let curN = argN;
        const localFrames = [];
        while (true) {
          const fn = fnNameFor(curN);
          if (gDepth >= dSeg) {
            // HIT CEILING!
            gNextFn = fnIdLabelFor(fn);
            gIsLeaf = 1;
            gState = 1;
            staging = `arg0 = ${curN}`;
            snap("leaf_hit", `DEPTH CEILING HIT! ${fn}(${curN}) sees gDepth=${gDepth} ≥ D_seg=${dSeg}. Stages arg0=${curN} into mem1[0], sets gNextFn=${gNextFn}, gIsLeaf=1, gState=1 (UNWIND), and returns dummy 0 immediately.`);

            // Unwind every frame in localFrames (deepest first -> LIFO!)
            // Pop native frame & restore gDepth/gIsLeaf atomically with the memory[1] push so frames are never double-counted!
            const spilledHere = [];
            while (localFrames.length > 0) {
              const f = localFrames.pop();
              const isLeafFrame = gIsLeaf;
              const addr = gSp;
              gSp += FRAME_SIZE;
              spillStack.push({
                kind: "frame",
                addr,
                fn: f.fn,
                n: f.n,
                isLeaf: isLeafFrame,
                text: `${f.fn}(n=${f.n}) · callIdx=1 · isLeaf=${isLeafFrame}`
              });
              spilledHere.push({ fn: f.fn, n: f.n, isLeaf: isLeafFrame });
              nativeStack.pop();
              gDepth = f.entryDepth;
              gIsLeaf = 0;
              snap("unwind", `Shared unwind epilogue in ${f.fn}(${f.n}): pushes [callIdx=1, isLeaf=${isLeafFrame}, n=${f.n}] to memory[1] @ ${addr}B (gSp→${gSp}B), resets gIsLeaf=0, restores gDepth=${gDepth}, and pops native stack returning dummy 0.`);
            }
            return { outcome: "spilled", nextN: curN, spilledFrames: spilledHere };
          }

          // Enter frame normally
          const entryDepth = gDepth;
          gDepth = entryDepth + 1;
          localFrames.push({ fn, n: curN, entryDepth });
          nativeStack.push({
            kind: "target",
            label: `${fn}(${curN})`,
            meta: `depth ${gDepth}/${dSeg}`,
            status: "normal"
          });
          snap("pro_inc", `Normal entry into ${fn}(${curN}): gDepth=${entryDepth} < D_seg=${dSeg}, increments gDepth→${gDepth}.`);

          if (scenario === "throw" && curN === 1) {
            nativeStack[nativeStack.length - 1].status = "throwing";
            snap("base", `EXCEPTION THROWN inside ${fn}(1)! Executes Wasm throw $cpp_err(404). Uncaught frames unwind directly off the native stack to the trampoline's try_table catch_all_ref (gDepth stays ${gDepth} until caught)!`);
            while (localFrames.length > 0) {
              localFrames.pop();
              nativeStack.pop();
            }
            return { outcome: "thrown", payload: 404 };
          }

          if (curN === 0) {
            let retVal = 0;
            snap("base", `Base case reached in ${fn}(0)! Returns 0 directly—now unwinding this final native segment normally.`);
            while (localFrames.length > 0) {
              const f = localFrames.pop();
              if (f.n !== 0) {
                retVal = combineVal(f.n, retVal);
              }
              nativeStack.pop();
              gDepth = f.entryDepth;
              snap("ret", `Normal return from ${f.fn}(${f.n}) → ${retVal}. Restores gDepth=${gDepth}.`);
            }
            return { outcome: "returned", value: retVal };
          }

          snap("call", `${fn}(${curN}) reaches guarded call site [callIdx=1] and calls ${fnNameFor(curN - 1)}(${curN - 1}).`);
          curN -= 1;
        }
      }

      // Run initial root segment
      let res = runNormalSegment(curArgN);

      if (res.outcome === "spilled") {
        const markerAddr = gSp;
        gSp += MARKER_SIZE;
        spillStack.push({
          kind: "marker",
          addr: markerAddr,
          text: `rootFnId = ${fnIdLabelFor(curRootFn)} (seg #0)`
        });
        gSegDepth += 1;
        segments.push({ rootFn: curRootFn, frames: res.spilledFrames });

        nativeStack.push({ kind: "trampoline", label: "__elastic_trampoline()", meta: "flat O(1) loop" });
        inTrampoline = true;
        snap("tramp_go", `export_wrap sees gState==1! Pushes rootFnId=${fnIdLabelFor(curRootFn)} marker @ ${markerAddr}B, increments gSegDepth→${gSegDepth}, and calls flat iterative __elastic_trampoline(${gNextFn}).`);

        curRootFn = fnNameFor(res.nextN);
        curArgN = res.nextN;

        while (true) {
          gState = 0;
          gDepth = 0;
          gNextFn = "—";
          snap("tramp_go", `Trampoline sets gDepth=0, gState=0 and dispatches ${fnIdLabelFor(curRootFn)} via 64-way br_table chunk, loading arg0=${curArgN} from Staging Area mem1[0].`);
          staging = "empty";

          const segRes = runNormalSegment(curArgN);

          if (segRes.outcome === "spilled") {
            const mAddr = gSp;
            gSp += MARKER_SIZE;
            spillStack.push({
              kind: "marker",
              addr: mAddr,
              text: `rootFnId = ${fnIdLabelFor(curRootFn)} (seg #${segments.length})`
            });
            gSegDepth += 1;
            segments.push({ rootFn: curRootFn, frames: segRes.spilledFrames });
            curRootFn = fnNameFor(segRes.nextN);
            curArgN = segRes.nextN;
            snap("tramp_go", `Child segment ALSO hit D_seg=${dSeg}! Trampoline pushes rootFnId=${fnIdLabelFor(segments[segments.length - 1].rootFn)} @ ${mAddr}B (gSegDepth→${gSegDepth}) and loops iteratively—zero extra trampoline stack frames!`);
            continue;
          }

          let curVal = segRes.outcome === "returned" ? segRes.value : null;
          let isThrow = segRes.outcome === "thrown";
          let exnPayload = segRes.outcome === "thrown" ? segRes.payload : null;

          if (isThrow) {
            gPendingExn = `exnref(#${exnPayload})`;
            staging = "empty (Exnref uses $gPendingExn)";
            gState = 3;
            snap("tramp_rw", `Trampoline's catch_all_ref catches cpp_err(${exnPayload})! Stashes the exnref in $gPendingExn (mem1[0] untouched) and prepares curState=3 (REWIND-THROW).`);
          } else {
            staging = `ret0 = ${curVal}`;
            gState = 2;
            snap("tramp_rw", `Child segment finished with result ${curVal}! Chunk dispatcher stores ${curVal} into Staging Area mem1[0]. Trampoline prepares curState=2 (REWIND-RET).`);
          }

          while (segments.length > 0) {
            const parentSeg = segments.pop();
            spillStack.pop();
            gSp -= MARKER_SIZE;
            gSegDepth -= 1;
            gDepth = 0;
            snap("tramp_rw", `Trampoline pops rootFnId=${fnIdLabelFor(parentSeg.rootFn)} marker (gSp→${gSp}B, gSegDepth→${gSegDepth}), zeroes gDepth=0, and re-enters ${parentSeg.rootFn} in ${isThrow ? "REWIND-THROW (gState=3)" : "REWIND-RET (gState=2)"} mode.`);

            const rebuilt = [];
            for (let idx = parentSeg.frames.length - 1; idx >= 0; idx--) {
              const f = parentSeg.frames[idx];
              const entryDepth = gDepth;
              spillStack.pop();
              gSp -= FRAME_SIZE;
              gDepth = entryDepth + 1;
              rebuilt.push({ ...f, entryDepth });
              nativeStack.push({
                kind: "target",
                label: `${f.fn}(${f.n})`,
                meta: `rewound · isLeaf=${f.isLeaf}`,
                status: isThrow ? "throwing" : "rewinding"
              });
              snap("pro_rew", `Rewind prologue of ${f.fn}(${f.n}): pops frame from memory[1] (gSp→${gSp}B, callIdx=1, isLeaf=${f.isLeaf}), increments gDepth→${gDepth}, jumps straight to callIdx=1.`);
            }

            const leafFrame = rebuilt[rebuilt.length - 1];
            if (isThrow) {
              gState = 0;
              snap("leaf_res", `Leaf frame ${leafFrame.fn}(${leafFrame.n}) sees isLeaf==1 & gState==3! Resets gState=0 and calls $__rethrow_pending() → throw_ref $gPendingExn right at callIdx=1 inside the original Wasm try scope!`);
              let caught = false;
              while (rebuilt.length > 0) {
                const f = rebuilt.pop();
                if (f.fn === "try_root") {
                  caught = true;
                  gPendingExn = "null";
                  staging = "empty";
                  curVal = exnPayload + 1000;
                  // emitRestoreDepthInCatch sets gDepth := entryDepth + 1 (Codegen.lean:157-158)!
                  gDepth = f.entryDepth + 1;
                  nativeStack[nativeStack.length - 1].status = "normal";
                  nativeStack[nativeStack.length - 1].meta = "CATCH handler!";
                  snap("ret", `C++ catch(cpp_err) in try_root(6) CATCHES cpp_err(${exnPayload}) across spilled segments! Runs emitRestoreDepthInCatch (gDepth→${gDepth}) and computes recovery return ${curVal}.`);
                  nativeStack.pop();
                  gDepth = f.entryDepth;
                  snap("ret", `try_root(6) exits normally returning ${curVal} (gDepth restored to ${gDepth}).`);
                  isThrow = false;
                  break;
                } else {
                  nativeStack.pop();
                  // Note: uncaught Wasm frames skip normalRet, so gDepth stays stale until caught or trampoline resets it!
                  snap("base", `Exception unwinds past uncaught ${f.fn}(${f.n}) (running any RAII catch_all cleanup; gDepth remains ${gDepth} until a catch handler or trampoline resets it).`);
                }
              }
              if (!caught) {
                gState = 3;
                snap("tramp_rw", `No handler in this segment — trampoline's catch_all_ref catches cpp_err(${exnPayload}) again and sets curState=3 to rewind the next outer segment!`);
              }
            } else {
              gState = 0;
              staging = "empty";
              nativeStack[nativeStack.length - 1].status = "normal";
              snap("leaf_res", `Leaf frame ${leafFrame.fn}(${leafFrame.n}) sees isLeaf==1 & gState==2! Resets gState=0, loads staged child result ${curVal} from mem1[0], and resumes normal execution!`);

              while (rebuilt.length > 0) {
                const f = rebuilt.pop();
                curVal = combineVal(f.n, curVal);
                nativeStack.pop();
                gDepth = f.entryDepth;
                snap("ret", `${f.fn}(${f.n}) completes normally → ${curVal} (gDepth restored to ${gDepth}).`);
              }

              if (segments.length > 0) {
                staging = `ret0 = ${curVal}`;
                gState = 2;
                snap("tramp_rw", `Parent segment completed with result ${curVal}! Chunk dispatcher stages ${curVal} into mem1[0] and returns to trampoline to rewind the next outer segment.`);
              }
            }
          }

          finalReturnValue = curVal;
          break;
        }

        if (inTrampoline) {
          nativeStack.pop();
        }
      } else {
        finalReturnValue = res.value;
      }

      nativeStack.pop();
      gState = 0;
      gDepth = 0;
      gSegDepth = 0;
      staging = "empty";
      resultBadge = `returned ${finalReturnValue}`;
      snap("ret", `DONE! export_wrap returns final result ${finalReturnValue} to host JS. Native stack depth NEVER exceeded D_seg=${dSeg}, memory[1] is completely empty (gSp=${ARG_BUF}B), and memory[0] was never touched.`);

      return steps;
    }

    // State & DOM refs
    let scenario = "sum";
    let dSeg = 3;
    let speedMs = 650;
    let trace = [];
    let stepIdx = 0;
    let timer = null;

    const formulaEl = document.getElementById("simScenarioFormula");
    const playBtn = document.getElementById("simPlayBtn");
    const prevBtn = document.getElementById("simPrevBtn");
    const nextBtn = document.getElementById("simNextBtn");
    const resetBtn = document.getElementById("simResetBtn");
    const dsegSlider = document.getElementById("simDseg");
    const dsegVal = document.getElementById("simDsegVal");

    const narrative = document.getElementById("simNarrative");
    const phaseBadge = document.getElementById("simPhaseBadge");
    const narrationText = document.getElementById("simNarrationText");
    const stepCounter = document.getElementById("simStepCounter");

    const regEls = {
      gState: document.getElementById("regState"),
      gDepth: document.getElementById("regDepth"),
      gSegDepth: document.getElementById("regSegDepth"),
      gNextFn: document.getElementById("regNextFn"),
      gIsLeaf: document.getElementById("regIsLeaf"),
      gSp: document.getElementById("regSp"),
      gPendingExn: document.getElementById("regExn")
    };

    const nativeCountEl = document.getElementById("simNativeCount");
    const ceilingLabel = document.getElementById("simCeilingLabel");
    const nativeStackEl = document.getElementById("simNativeStack");
    const spillCountEl = document.getElementById("simSpillCount");
    const stagingEl = document.getElementById("simStaging");
    const spillListEl = document.getElementById("simSpillList");
    const codeTraceEl = document.getElementById("simCodeTrace");
    const resultBadgeEl = document.getElementById("simResultBadge");
    const sparkSvg = document.getElementById("simSparkSvg");
    const peakStatsEl = document.getElementById("simPeakStats");

    function stopPlay() {
      if (timer) {
        clearInterval(timer);
        timer = null;
      }
      playBtn.textContent = "▶ Play";
    }

    function startPlay() {
      if (stepIdx >= trace.length - 1) {
        stepIdx = 0;
        renderStep();
      }
      playBtn.textContent = "⏸ Pause";
      timer = setInterval(() => {
        if (stepIdx < trace.length - 1) {
          stepIdx++;
          renderStep();
          if (stepIdx >= trace.length - 1) stopPlay();
        } else {
          stopPlay();
        }
      }, speedMs);
    }

    function rebuild() {
      stopPlay();
      trace = buildTrace(scenario, dSeg);
      stepIdx = 0;
      dsegVal.textContent = String(dSeg);
      ceilingLabel.textContent = `max target depth = ${dSeg}`;
      if (formulaEl) formulaEl.innerHTML = SCENARIO_FORMULAS[scenario];
      renderStep();
    }

    function renderSparkline() {
      const n = trace.length;
      if (n < 2) return;
      const w = 900;
      const h = 92;
      const padT = 10;
      const padB = 14;
      const maxLog = Math.max(dSeg + 1, ...trace.map((s) => s.logDepth));
      const xOf = (i) => (i / (n - 1)) * (w - 20) + 10;
      const yOf = (v) => h - padB - (v / maxLog) * (h - padT - padB);

      let natPts = "";
      let logPts = "";
      let peakNat = 0;
      let peakLog = 0;
      for (let i = 0; i <= stepIdx; i++) {
        const s = trace[i];
        peakNat = Math.max(peakNat, s.natDepth);
        peakLog = Math.max(peakLog, s.logDepth);
        natPts += `${xOf(i).toFixed(1)},${yOf(s.natDepth).toFixed(1)} `;
        logPts += `${xOf(i).toFixed(1)},${yOf(s.logDepth).toFixed(1)} `;
      }

      const dSegY = yOf(dSeg).toFixed(1);
      const curX = xOf(stepIdx).toFixed(1);
      const curNatY = yOf(trace[stepIdx].natDepth).toFixed(1);
      const curLogY = yOf(trace[stepIdx].logDepth).toFixed(1);

      sparkSvg.innerHTML = `
        <line x1="10" y1="${dSegY}" x2="${w - 10}" y2="${dSegY}" stroke="#b91c1c" stroke-width="1.2" stroke-dasharray="5 4" opacity="0.7"></line>
        <text x="${w - 14}" y="${Math.max(11, parseFloat(dSegY) - 3)}" text-anchor="end" font-family="JetBrains Mono, monospace" font-size="10" fill="#b91c1c">D_seg = ${dSeg}</text>
        <polyline points="${logPts.trim()}" fill="none" stroke="#64748b" stroke-width="1.8" stroke-dasharray="4 3"></polyline>
        <polyline points="${natPts.trim()}" fill="none" stroke="#0f766e" stroke-width="2.4"></polyline>
        <circle cx="${curX}" cy="${curLogY}" r="3.5" fill="#64748b"></circle>
        <circle cx="${curX}" cy="${curNatY}" r="4.5" fill="#0f766e"></circle>
      `;
      peakStatsEl.textContent = `Peak Native: ${peakNat} (≤ ${dSeg}) · Peak Logical: ${peakLog}`;
    }

    function renderStep() {
      const s = trace[stepIdx];
      const prev = stepIdx > 0 ? trace[stepIdx - 1] : null;
      const stInfo = STATE_LABELS[s.gState];

      narrative.className = "sim-narrative " + stInfo.cls;
      phaseBadge.textContent = stInfo.badge;
      narrationText.textContent = s.narration;
      stepCounter.textContent = `Step ${stepIdx + 1} / ${trace.length}`;

      const regValues = {
        gState: stInfo.short,
        gDepth: `${s.gDepth} / ${dSeg}`,
        gSegDepth: String(s.gSegDepth),
        gNextFn: s.gNextFn,
        gIsLeaf: String(s.gIsLeaf),
        gSp: `${s.gSp} B`,
        gPendingExn: s.gPendingExn
      };
      const prevValues = prev ? {
        gState: STATE_LABELS[prev.gState].short,
        gDepth: `${prev.gDepth} / ${dSeg}`,
        gSegDepth: String(prev.gSegDepth),
        gNextFn: prev.gNextFn,
        gIsLeaf: String(prev.gIsLeaf),
        gSp: `${prev.gSp} B`,
        gPendingExn: prev.gPendingExn
      } : null;

      for (const key of Object.keys(regEls)) {
        regEls[key].textContent = regValues[key];
        const cell = regEls[key].closest(".reg-cell");
        cell.classList.toggle("changed", Boolean(prevValues && prevValues[key] !== regValues[key]));
      }

      nativeCountEl.textContent = `target depth ${s.natDepth}/${dSeg}`;
      if (s.nativeStack.length === 0) {
        nativeStackEl.innerHTML = `<div class="spill-empty">Native Wasm stack unwound cleanly (returned to JS)</div>`;
      } else {
        nativeStackEl.innerHTML = s.nativeStack
          .map((f) => {
            const extra = f.status && f.status !== "normal" ? " " + f.status : "";
            return `<div class="frame-box ${f.kind}${extra}"><span>${f.label}</span><span class="frame-meta">${f.meta}</span></div>`;
          })
          .join("");
      }

      const frameCount = s.spillStack.filter((x) => x.kind === "frame").length;
      const markerCount = s.spillStack.filter((x) => x.kind === "marker").length;
      spillCountEl.textContent = `${frameCount} frames · ${markerCount} markers`;
      stagingEl.textContent = s.staging;

      if (s.spillStack.length === 0) {
        spillListEl.innerHTML = `<div class="spill-empty">memory[1] spill stack empty (gSp = ${ARG_BUF} B)</div>`;
      } else {
        spillListEl.innerHTML = s.spillStack
          .map((entry, idx) => {
            const isTop = idx === s.spillStack.length - 1;
            const cls = entry.kind === "marker" ? "spill-entry marker" : "spill-entry" + (isTop ? " top" : "");
            const ptr = isTop ? " ◀ gSp" : "";
            return `<div class="${cls}"><div>@${entry.addr}B${ptr}</div><div>${entry.text}</div></div>`;
          })
          .join("");
      }

      resultBadgeEl.textContent = s.resultBadge;
      codeTraceEl.innerHTML = CODE_LINES.map((ln) => {
        const isActive = ln.id === s.lineId;
        return `<div class="trace-line ${stInfo.cls}${isActive ? " active" : ""}">${isActive ? "▸ " : "  "}${ln.text}</div>`;
      }).join("");

      prevBtn.disabled = stepIdx === 0;
      nextBtn.disabled = stepIdx >= trace.length - 1;

      renderSparkline();
    }

    playBtn.addEventListener("click", () => {
      if (timer) stopPlay();
      else startPlay();
    });
    prevBtn.addEventListener("click", () => {
      stopPlay();
      if (stepIdx > 0) { stepIdx--; renderStep(); }
    });
    nextBtn.addEventListener("click", () => {
      stopPlay();
      if (stepIdx < trace.length - 1) { stepIdx++; renderStep(); }
    });
    resetBtn.addEventListener("click", () => {
      stopPlay();
      stepIdx = 0;
      renderStep();
    });
    dsegSlider.addEventListener("input", () => {
      dSeg = parseInt(dsegSlider.value, 10);
      rebuild();
    });

    stage.querySelectorAll("[data-scenario]").forEach((btn) => {
      btn.addEventListener("click", () => {
        stage.querySelectorAll("[data-scenario]").forEach((b) => {
          b.classList.remove("active");
          b.setAttribute("aria-selected", "false");
        });
        btn.classList.add("active");
        btn.setAttribute("aria-selected", "true");
        scenario = btn.dataset.scenario;
        rebuild();
      });
    });

    stage.querySelectorAll("[data-speed]").forEach((btn) => {
      btn.addEventListener("click", () => {
        stage.querySelectorAll("[data-speed]").forEach((b) => b.classList.remove("active"));
        btn.classList.add("active");
        speedMs = parseInt(btn.dataset.speed, 10);
        if (timer) {
          stopPlay();
          startPlay();
        }
      });
    });

    rebuild();
  })();
})();
