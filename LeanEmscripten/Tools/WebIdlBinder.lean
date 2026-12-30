import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Config

namespace LeanEmscripten.Tools

/-- Extended attribute on an IDL interface, method, attribute, or parameter (`[Const]`, `[Prefix="ns::"]`, etc.). -/
structure IdlExtAttr where
  name  : String
  value : Option String := none
  deriving Repr, BEq, Inhabited

/-- Parsed WebIDL type reference. -/
structure IdlType where
  name    : String
  isArray : Bool := false
  deriving Repr, BEq, Inhabited

/-- Parameter of a WebIDL method or constructor. -/
structure IdlParam where
  name       : String
  ty         : IdlType
  isOptional : Bool := false
  attrs      : Array IdlExtAttr := #[]
  deriving Repr, Inhabited

/-- Member of a WebIDL interface (method or attribute). -/
inductive IdlMember where
  | method (name : String) (retType : IdlType) (params : Array IdlParam) (attrs : Array IdlExtAttr)
  | attr   (name : String) (ty : IdlType) (isReadonly : Bool) (attrs : Array IdlExtAttr)
  deriving Repr, Inhabited

/-- Top-level WebIDL declaration. -/
inductive IdlDecl where
  | iface      (name : String) (parent : Option String) (attrs : Array IdlExtAttr) (members : Array IdlMember)
  | implements (child : String) (parent : String)
  | enumDecl   (name : String) (values : Array String)
  deriving Repr, Inhabited

private def hasAttr (attrs : Array IdlExtAttr) (nm : String) : Bool :=
  attrs.any fun a => a.name == nm

private def getAttrVal? (attrs : Array IdlExtAttr) (nm : String) : Option String :=
  (attrs.find? fun a => a.name == nm).bind (·.value)

/-- Tokenize WebIDL source (stripping `//` and `/* ... */` comments). -/
private def lexWebIdl (src : String) : Array String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut toks : Array String := #[]
  let mut i := 0
  while i < n do
    let c := cs[i]!
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' then
      i := i + 1
    else if c == '/' && i + 1 < n && cs[i + 1]! == '/' then
      i := i + 2
      while i < n && cs[i]! != '\n' do i := i + 1
    else if c == '/' && i + 1 < n && cs[i + 1]! == '*' then
      i := i + 2
      while i + 1 < n && !(cs[i]! == '*' && cs[i + 1]! == '/') do i := i + 1
      i := min n (i + 2)
    else if c == '"' then
      let mut s : Array Char := #['"']
      i := i + 1
      while i < n && cs[i]! != '"' do
        if cs[i]! == '\\' && i + 1 < n then s := s.push cs[i + 1]!; i := i + 2
        else s := s.push cs[i]!; i := i + 1
      s := s.push '"'
      if i < n then i := i + 1
      toks := toks.push (String.ofList s.toList)
    else if c.isAlpha || c == '_' then
      let start := i
      while i < n && (cs[i]!.isAlphanum || cs[i]! == '_' || cs[i]! == '-') do i := i + 1
      toks := toks.push (String.ofList (cs.extract start i).toList)
    else if c.isDigit then
      let start := i
      while i < n && (cs[i]!.isAlphanum || cs[i]! == '.') do i := i + 1
      toks := toks.push (String.ofList (cs.extract start i).toList)
    else
      toks := toks.push (String.singleton c)
      i := i + 1
  return toks

/-- Recursive-descent WebIDL parser producing typed `Array IdlDecl`. -/
def parseWebIdl (src : String) : Except String (Array IdlDecl) := Id.run do
  let toks := lexWebIdl src
  let n := toks.size
  let mut pos := 0

  let stripQuotes (s : String) : String :=
    if s.length >= 2 && s.startsWith "\"" && s.endsWith "\"" then strDropEnd (strDrop s 1) 1 else s

  let parseExtAttrs (p0 : Nat) : Array IdlExtAttr × Nat := Id.run do
    let mut p := p0
    let mut out : Array IdlExtAttr := #[]
    if p < n && toks[p]! == "[" then
      p := p + 1
      while p < n && toks[p]! != "]" do
        let nm := toks[p]!; p := p + 1
        let mut val : Option String := none
        if p < n && toks[p]! == "=" then
          p := p + 1
          if p < n then
            val := some (stripQuotes toks[p]!)
            p := p + 1
        out := out.push { name := nm, value := val }
        if p < n && toks[p]! == "," then p := p + 1
      if p < n && toks[p]! == "]" then p := p + 1
    return (out, p)

  let parseType (p0 : Nat) : IdlType × Nat := Id.run do
    let mut p := p0
    let mut parts : Array String := #[]
    if p < n && (toks[p]! == "unsigned" || toks[p]! == "unrestricted") then
      parts := parts.push toks[p]!; p := p + 1
    if p < n then
      parts := parts.push toks[p]!; p := p + 1
    if parts.back? == some "long" && p < n && toks[p]! == "long" then
      parts := parts.push "long"; p := p + 1
    let mut isArr := false
    if p + 1 < n && toks[p]! == "[" && toks[p + 1]! == "]" then
      isArr := true; p := p + 2
    return ({ name := " ".intercalate parts.toList, isArray := isArr }, p)

  let mut decls : Array IdlDecl := #[]
  while pos < n do
    let (topAttrs, p1) := parseExtAttrs pos
    pos := p1
    if pos >= n then break
    let kw := toks[pos]!
    if kw == "interface" then
      pos := pos + 1
      if pos >= n then break
      let ifaceName := toks[pos]!; pos := pos + 1
      let mut parent : Option String := none
      if pos < n && toks[pos]! == ":" then
        pos := pos + 1
        if pos < n then parent := some toks[pos]!; pos := pos + 1
      if pos < n && toks[pos]! == "{" then pos := pos + 1
      let mut members : Array IdlMember := #[]
      while pos < n && toks[pos]! != "}" do
        let (mAttrs, mp1) := parseExtAttrs pos
        pos := mp1
        if pos >= n || toks[pos]! == "}" then break
        let mut isReadonly := false
        if toks[pos]! == "readonly" then isReadonly := true; pos := pos + 1
        if pos < n && toks[pos]! == "attribute" then
          pos := pos + 1
          let (ty, tp1) := parseType pos; pos := tp1
          let mut isArr := ty.isArray
          let nm := if pos < n then toks[pos]! else ""
          pos := pos + 1
          if pos < n && toks[pos]! == "[" then
            isArr := true
            while pos < n && toks[pos]! != "]" do pos := pos + 1
            if pos < n then pos := pos + 1
          if pos < n && toks[pos]! == ";" then pos := pos + 1
          members := members.push (.attr nm { ty with isArray := isArr } isReadonly mAttrs)
        else
          let (retTy, tp1) := parseType pos; pos := tp1
          let nm := if pos < n then toks[pos]! else ""
          pos := pos + 1
          let mut params : Array IdlParam := #[]
          if pos < n && toks[pos]! == "(" then
            pos := pos + 1
            while pos < n && toks[pos]! != ")" do
              let (pAttrs, pp1) := parseExtAttrs pos; pos := pp1
              let mut isOpt := false
              if pos < n && toks[pos]! == "optional" then isOpt := true; pos := pos + 1
              let (pTy, pp2) := parseType pos; pos := pp2
              let mut pName := s!"arg{params.size}"
              if pos < n && toks[pos]! != ")" && toks[pos]! != "," then
                pName := toks[pos]!
                pos := pos + 1
              if pos < n && toks[pos]! == "=" then
                pos := pos + 1
                while pos < n && toks[pos]! != "," && toks[pos]! != ")" do
                  pos := pos + 1
              params := params.push { name := pName, ty := pTy, isOptional := isOpt, attrs := pAttrs }
              if pos < n && toks[pos]! == "," then pos := pos + 1
            if pos < n && toks[pos]! == ")" then pos := pos + 1
          if pos < n && toks[pos]! == ";" then pos := pos + 1
          members := members.push (.method nm retTy params mAttrs)
      if pos < n && toks[pos]! == "}" then pos := pos + 1
      if pos < n && toks[pos]! == ";" then pos := pos + 1
      decls := decls.push (.iface ifaceName parent topAttrs members)
    else if kw == "enum" then
      pos := pos + 1
      let enumName := if pos < n then toks[pos]! else ""; pos := pos + 1
      if pos < n && toks[pos]! == "{" then pos := pos + 1
      let mut vals : Array String := #[]
      while pos < n && toks[pos]! != "}" do
        let v := stripQuotes toks[pos]!
        if v != "," && !v.isEmpty then vals := vals.push v
        pos := pos + 1
      if pos < n && toks[pos]! == "}" then pos := pos + 1
      if pos < n && toks[pos]! == ";" then pos := pos + 1
      decls := decls.push (.enumDecl enumName vals)
    else if pos + 2 < n && toks[pos + 1]! == "implements" then
      let child := toks[pos]!
      let parent := toks[pos + 2]!
      pos := pos + 3
      if pos < n && toks[pos]! == ";" then pos := pos + 1
      decls := decls.push (.implements child parent)
    else
      pos := pos + 1

  return .ok decls

/-- Map a WebIDL type name to its C++ type (`long` -> `int`, `DOMString` -> `const char*`, `VoidPtr` -> `void*`, class -> `Cls*`). -/
private def idlTypeToCpp (ty : IdlType) (attrs : Array IdlExtAttr)
    (ifaceMap : Std.HashMap String String) (enumSet : Std.HashSet String) : String :=
  let cPrefix := if hasAttr attrs "Const" then "const " else ""
  match ty.name with
  | "void" => "void"
  | "boolean" => "bool"
  | "byte" | "octet" => if ty.name == "octet" then "unsigned char" else "char"
  | "short" => "short"
  | "unsigned short" => "unsigned short"
  | "long" => "int"
  | "unsigned long" => "unsigned int"
  | "long long" => "long long"
  | "unsigned long long" => "unsigned long long"
  | "float" => "float"
  | "double" => "double"
  | "DOMString" => "const char*"
  | "VoidPtr" | "any" => cPrefix ++ "void*"
  | other =>
    if enumSet.contains other then other
    else
      let full := ifaceMap.getD other other
      if hasAttr attrs "Value" then cPrefix ++ full
      else if hasAttr attrs "Ref" then cPrefix ++ full ++ "*"
      else cPrefix ++ full ++ "*"

private def isPrimitiveIdlType (name : String) (enumSet : Std.HashSet String) : Bool :=
  #["void", "boolean", "byte", "octet", "short", "unsigned short", "long", "unsigned long",
    "long long", "unsigned long long", "float", "double", "VoidPtr", "any"].contains name ||
  enumSet.contains name

/-- Topologically order interface names so every parent interface precedes its children (`#44`).
    Fuel-bounded DFS post-order (safe even on cyclic input; directly proved in `Proofs/JsCoreAndTools.lean`). -/
def topologicalSortInterfaces (names : List String) (parentOf : String → Option String) : List String :=
  let nameSet := names
  let rec visit (fuel : Nat) (nm : String) (visited emitted : List String) : List String × List String :=
    match fuel with
    | 0 => (visited, emitted)
    | fuel + 1 =>
      if visited.contains nm then (visited, emitted)
      else
        let visited1 := nm :: visited
        let (visited2, emitted2) :=
          match parentOf nm with
          | some par =>
            if nameSet.contains par && !visited1.contains par then
              visit fuel par visited1 emitted
            else (visited1, emitted)
          | none => (visited1, emitted)
        (visited2, emitted2 ++ [nm])
  let (_, out) := names.foldl (init := ([], [])) fun (vis, em) nm =>
    visit (names.length + 1) nm vis em
  out

/-- Generate both `<out>.cpp` and `<out>.js` WebIDL bindings from parsed `Array IdlDecl`! -/
def generateWebIdlGlue (decls : Array IdlDecl) (wasm64 : Bool := false) : String × String := Id.run do
  let mut ifacePrefix : Std.HashMap String String := {}
  let mut enumSet : Std.HashSet String := {}
  let mut parentMap : Std.HashMap String String := {}

  for d in decls do
    match d with
    | .iface nm par attrs _ =>
      let pfx := (getAttrVal? attrs "Prefix").getD ""
      ifacePrefix := ifacePrefix.insert nm (pfx ++ nm)
      if let some p := par then parentMap := parentMap.insert nm p
    | .implements child par =>
      parentMap := parentMap.insert child par
    | .enumDecl nm _ =>
      enumSet := enumSet.insert nm

  let mut cppLines : Array String := #[
    "#include <emscripten.h>",
    "typedef char* charPtr;",
    "extern \"C\" {",
    ""
  ]
  let nullPtrLit := if wasm64 then "0n" else "0"
  let mut jsLines : Array String := #[
    "// WebIDL bindings generated by lean-emscripten webidl_binder.",
    "function WrapperObject() {}",
    "WrapperObject.prototype = Object.create(WrapperObject.prototype);",
    "WrapperObject.prototype.constructor = WrapperObject;",
    "WrapperObject.prototype.__class__ = WrapperObject;",
    "WrapperObject.__cache__ = {};",
    "Module['WrapperObject'] = WrapperObject;",
    "",
    "function getCache(__class__) {",
    "  return (__class__ || WrapperObject).__cache__;",
    "}",
    "Module['getCache'] = getCache;",
    "",
    "function wrapPointer(ptr, __class__) {",
    "  var cache = getCache(__class__);",
    "  var ret = cache[ptr];",
    "  if (ret) return ret;",
    "  ret = Object.create((__class__ || WrapperObject).prototype);",
    "  ret.ptr = ptr;",
    "  return cache[ptr] = ret;",
    "}",
    "Module['wrapPointer'] = wrapPointer;",
    "",
    "function castObject(obj, __class__) {",
    "  return wrapPointer(obj.ptr, __class__);",
    "}",
    "Module['castObject'] = castObject;",
    "",
    s!"Module['NULL'] = wrapPointer({nullPtrLit});",
    "",
    "function destroy(obj) {",
    "  if (!obj['__destroy__']) throw 'Error: Cannot destroy object.';",
    "  obj['__destroy__']();",
    "}",
    "Module['destroy'] = destroy;",
    "",
    "function ensureCache() {",
    "  return { prepare: () => {}, alloc: (s) => stringToUTF8OnStack(s) };",
    "}",
    "function ensureString(val) {",
    "  if (typeof val === 'string') return stringToUTF8OnStack(val);",
    "  return val;",
    "}",
    ""
  ]

  -- Emit enums
  for d in decls do
    if let .enumDecl enumName vals := d then
      for v in vals do
        let cleanSym := v.replace "::" "_"
        let fnName := s!"emscripten_enum_{enumName}_{cleanSym}"
        cppLines := cppLines.push s!"int EMSCRIPTEN_KEEPALIVE {fnName}() \{ return (int){v}; }"
        let shortName := (v.splitOn "::").getLastD v
        jsLines := jsLines.push s!"Module['{shortName}'] = () => _{fnName}();"
        jsLines := jsLines.push s!"addOnInit(() => \{ Module['{shortName}'] = _{fnName}(); });"

  -- Collect interfaces and emit in topological parent-before-child order (#44)
  let mut ifaceByName : Std.HashMap String (Array IdlExtAttr × Array IdlMember) := {}
  let mut ifaceOrder : List String := []
  for d in decls do
    if let .iface nm _ attrs members := d then
      ifaceByName := ifaceByName.insert nm (attrs, members)
      if !ifaceOrder.contains nm then ifaceOrder := ifaceOrder ++ [nm]
  let sortedIfaces := topologicalSortInterfaces ifaceOrder (fun nm => parentMap.get? nm)

  for nm in sortedIfaces do
    if let some (attrs, members) := ifaceByName.get? nm then
      let cppCls := ifacePrefix.getD nm nm
      let parOpt := parentMap.get? nm
      let protoParent := match parOpt with | some p => s!"{p}.prototype" | none => "WrapperObject.prototype"
      let noDelete := hasAttr attrs "NoDelete"

      let mut ctors : Array (Array IdlParam) := #[]
      let mut methods : Std.HashMap String (Array (IdlType × Array IdlParam × Array IdlExtAttr)) := {}
      let mut fields : Array (String × IdlType × Bool × Array IdlExtAttr) := #[]

      for m in members do
        match m with
        | .method mName retTy params mAttrs =>
          if mName == nm then
            ctors := ctors.push params
          else
            let cur := methods.getD mName #[]
            methods := methods.insert mName (cur.push (retTy, params, mAttrs))
        | .attr aName aTy isRo aAttrs =>
          fields := fields.push (aName, aTy, isRo, aAttrs)

      -- C++ constructors
      for ps in ctors do
        let fnName := s!"emscripten_bind_{nm}_{nm}_{ps.size}"
        let cppParams := ps.map fun p => s!"{idlTypeToCpp p.ty p.attrs ifacePrefix enumSet} {p.name}"
        let cppArgs := ps.map fun p =>
          if hasAttr p.attrs "Ref" then s!"*{p.name}" else p.name
        cppLines := cppLines.push s!"{cppCls}* EMSCRIPTEN_KEEPALIVE {fnName}({", ".intercalate cppParams.toList}) \{"
        cppLines := cppLines.push s!"  return new {cppCls}({", ".intercalate cppArgs.toList});"
        cppLines := cppLines.push "}"

      -- C++ destructor
      if !noDelete then
        let dtorFn := s!"emscripten_bind_{nm}___destroy___0"
        cppLines := cppLines.push s!"void EMSCRIPTEN_KEEPALIVE {dtorFn}({cppCls}* self) \{ delete self; }"

      -- JS class constructor & prototype setup (with stackSave/stackRestore when passing DOMString, #44)
      jsLines := jsLines.push s!"function {nm}() \{"
      if !ctors.isEmpty then
        jsLines := jsLines.push "  var args = Array.prototype.slice.call(arguments);"
        for ps in ctors do
          let fnName := s!"_emscripten_bind_{nm}_{nm}_{ps.size}"
          let needsStack := ps.any fun p => p.ty.name == "DOMString"
          let jsArgs := (List.range ps.size).map fun idx =>
            let p := ps.getD idx { name := "", ty := { name := "long" } }
            if p.ty.name == "DOMString" then s!"ensureString(args[{idx}])"
            else if !isPrimitiveIdlType p.ty.name enumSet then s!"(args[{idx}] && args[{idx}].ptr !== undefined ? args[{idx}].ptr : args[{idx}])"
            else s!"args[{idx}]"
          jsLines := jsLines.push s!"  if (args.length === {ps.size}) \{"
          if needsStack then
            jsLines := jsLines.push "    var sp = stackSave();"
            jsLines := jsLines.push "    try {"
            jsLines := jsLines.push s!"      this.ptr = {fnName}({", ".intercalate jsArgs});"
            jsLines := jsLines.push "    } finally { stackRestore(sp); }"
          else
            jsLines := jsLines.push s!"    this.ptr = {fnName}({", ".intercalate jsArgs});"
          jsLines := jsLines.push s!"    getCache({nm})[this.ptr] = this;"
          jsLines := jsLines.push "    return;"
          jsLines := jsLines.push "  }"
      jsLines := jsLines.push "}"
      jsLines := jsLines.push s!"{nm}.prototype = Object.create({protoParent});"
      jsLines := jsLines.push s!"{nm}.prototype.constructor = {nm};"
      jsLines := jsLines.push s!"{nm}.prototype.__class__ = {nm};"
      jsLines := jsLines.push s!"{nm}.__cache__ = \{};"
      jsLines := jsLines.push s!"Module['{nm}'] = {nm};"
      if !noDelete then
        jsLines := jsLines.push s!"{nm}.prototype['__destroy__'] = function() \{ _emscripten_bind_{nm}___destroy___0(this.ptr); };"

      -- Methods
      for (mName, overloads) in methods.toList do
        for (retTy, ps, mAttrs) in overloads do
          let fnName := s!"emscripten_bind_{nm}_{mName}_{ps.size}"
          let cppRet := idlTypeToCpp retTy mAttrs ifacePrefix enumSet
          let cppRetType := if hasAttr mAttrs "Value" && !isPrimitiveIdlType retTy.name enumSet then s!"const {ifacePrefix.getD retTy.name retTy.name}*" else cppRet
          let cppParams := #[s!"{cppCls}* self"] ++ (ps.map fun p => s!"{idlTypeToCpp p.ty p.attrs ifacePrefix enumSet} {p.name}")
          let cppArgs := ps.map fun p => if hasAttr p.attrs "Ref" then s!"*{p.name}" else p.name
          let bindTarget := (getAttrVal? mAttrs "BindTo").getD mName
          let opOpt := getAttrVal? mAttrs "Operator"
          let callExpr := match opOpt with
            | some op => s!"(*self) {op} ({", ".intercalate cppArgs.toList})"
            | none => s!"self->{bindTarget}({", ".intercalate cppArgs.toList})"
          cppLines := cppLines.push s!"{cppRetType} EMSCRIPTEN_KEEPALIVE {fnName}({", ".intercalate cppParams.toList}) \{"
          if retTy.name == "void" then
            cppLines := cppLines.push s!"  {callExpr};"
          else if hasAttr mAttrs "Value" && !isPrimitiveIdlType retTy.name enumSet then
            let fullRet := ifacePrefix.getD retTy.name retTy.name
            cppLines := cppLines.push s!"  static {fullRet} temp; return (temp = {callExpr}, &temp);"
          else if hasAttr mAttrs "Ref" then
            cppLines := cppLines.push s!"  return &({callExpr});"
          else
            cppLines := cppLines.push s!"  return {callExpr};"
          cppLines := cppLines.push "}"

        jsLines := jsLines.push s!"{nm}.prototype['{mName}'] = function() \{"
        jsLines := jsLines.push "  var self = this.ptr;"
        for (retTy, ps, _) in overloads do
          let fnName := s!"_emscripten_bind_{nm}_{mName}_{ps.size}"
          let needsStack := ps.any fun p => p.ty.name == "DOMString"
          let jsArgs := #["self"] ++ ((List.range ps.size).toArray.map fun idx =>
            let p := ps.getD idx { name := "", ty := { name := "long" } }
            if p.ty.name == "DOMString" then s!"ensureString(arguments[{idx}])"
            else if !isPrimitiveIdlType p.ty.name enumSet then s!"(arguments[{idx}] && arguments[{idx}].ptr !== undefined ? arguments[{idx}].ptr : arguments[{idx}])"
            else s!"arguments[{idx}]")
          let rawCall := s!"{fnName}({", ".intercalate jsArgs.toList})"
          let retExpr :=
            if retTy.name == "void" then rawCall
            else if retTy.name == "DOMString" then s!"UTF8ToString({rawCall})"
            else if retTy.name == "boolean" then s!"!!({rawCall})"
            else if !isPrimitiveIdlType retTy.name enumSet then s!"wrapPointer({rawCall}, {retTy.name})"
            else rawCall
          if needsStack then
            jsLines := jsLines.push s!"  if (arguments.length === {ps.size}) \{ var sp = stackSave(); try \{ return {retExpr}; } finally \{ stackRestore(sp); } }"
          else
            jsLines := jsLines.push s!"  if (arguments.length === {ps.size}) return {retExpr};"
        jsLines := jsLines.push "};"

      -- Attributes (getter + setter)
      for (aName, aTy, isRo, aAttrs) in fields do
        let getterFn := s!"emscripten_bind_{nm}_get_{aName}_0"
        let cppTy := idlTypeToCpp aTy aAttrs ifacePrefix enumSet
        cppLines := cppLines.push s!"{cppTy} EMSCRIPTEN_KEEPALIVE {getterFn}({cppCls}* self) \{ return self->{aName}; }"
        let retWrap :=
          if aTy.name == "DOMString" then s!"UTF8ToString(_{getterFn}(this.ptr))"
          else if aTy.name == "boolean" then s!"!!(_{getterFn}(this.ptr))"
          else if !isPrimitiveIdlType aTy.name enumSet then s!"wrapPointer(_{getterFn}(this.ptr), {aTy.name})"
          else s!"_{getterFn}(this.ptr)"
        jsLines := jsLines.push s!"{nm}.prototype['get_{aName}'] = function() \{ return {retWrap}; };"
        if !isRo then
          let setterFn := s!"emscripten_bind_{nm}_set_{aName}_1"
          cppLines := cppLines.push s!"void EMSCRIPTEN_KEEPALIVE {setterFn}({cppCls}* self, {cppTy} arg0) \{ self->{aName} = arg0; }"
          if aTy.name == "DOMString" then
            jsLines := jsLines.push s!"{nm}.prototype['set_{aName}'] = function(v) \{ var sp = stackSave(); try \{ _{setterFn}(this.ptr, ensureString(v)); } finally \{ stackRestore(sp); } };"
          else
            let argWrap :=
              if !isPrimitiveIdlType aTy.name enumSet then "(v && v.ptr !== undefined ? v.ptr : v)"
              else "v"
            jsLines := jsLines.push s!"{nm}.prototype['set_{aName}'] = function(v) \{ _{setterFn}(this.ptr, {argWrap}); };"
        jsLines := jsLines.push s!"Object.defineProperty({nm}.prototype, '{aName}', \{ get: {nm}.prototype['get_{aName}']{(if !isRo then s!", set: {nm}.prototype['set_{aName}']" else "")} });"

  cppLines := cppLines.push "}"
  return ("\n".intercalate cppLines.toList ++ "\n", "\n".intercalate jsLines.toList ++ "\n")

/-- CLI entrypoint for `webidl_binder` (`tools/webidl_binder.py`). -/
def runWebIdlBinder (_cfg : Config) (args : Array String) : IO UInt32 := do
  if args.size < 2 || args.contains "-h" || args.contains "--help" then
    IO.println "usage: webidl_binder IDL_FILE OUTPUT_BASE [--wasm64]"
    return 0
  let wasm64 := args.contains "--wasm64"
  let positional := args.filter (!·.startsWith "-")
  match (positional[0]? : Option String), (positional[1]? : Option String) with
  | some idlFile, some outBase =>
    let src ← IO.FS.readFile (System.FilePath.mk idlFile)
    match parseWebIdl src with
    | .error e =>
      IO.eprintln s!"webidl_binder: parse error in '{idlFile}': {e}"
      return 1
    | .ok decls =>
      let (cppCode, jsCode) := generateWebIdlGlue decls wasm64
      IO.FS.writeFile (System.FilePath.mk (outBase ++ ".cpp")) cppCode
      IO.FS.writeFile (System.FilePath.mk (outBase ++ ".js")) jsCode
      return 0
  | _, _ =>
    IO.eprintln "webidl_binder: error: expected IDL_FILE and OUTPUT_BASE"
    return 1

end LeanEmscripten.Tools
