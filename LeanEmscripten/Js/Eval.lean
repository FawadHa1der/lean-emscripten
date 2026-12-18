import Lean.Data.Json
import Std.Data.HashMap
import LeanEmscripten.Utils
import LeanEmscripten.Js.Ast
import LeanEmscripten.Js.Parser
import LeanEmscripten.Js.Manipulation

namespace LeanEmscripten.Js

def defaultEvalFuel : Nat := 4096

private def charAt (cs : Array Char) (idx : Nat) : Char :=
  cs.getD idx '\x00'

/-- ES2022 `String.prototype.substring(start, end)` semantics (#49):
    clamps negative indices to `0`, clamps values `> len` to `len`, and swaps when `start > end`. -/
def jsStringSubstring (s : String) (startOpt endOpt : Option Int) : String :=
  let cs := s.toList.toArray
  let len : Int := cs.size
  let clamp (raw : Int) : Nat := (if raw < 0 then 0 else min len raw).toNat
  let a := match startOpt with | some v => clamp v | none => 0
  let b := match endOpt with | some v => clamp v | none => cs.size
  let lo := min a b
  let hi := max a b
  String.ofList (cs.extract lo hi).toList

/-- Simple JS regex matcher supporting `^`, `$`, `.`, `\d`, `\w`, `\s`, `[...]`, `[^...]`, `*`, `+`, `?`, `|`, and `i` flag (total, zero panics). -/
private def matchRegexAtAux (altFuel : Nat) (pat : String) (flags : String) (text : String) (startIdx : Nat) : Option Nat :=
  match altFuel with
  | 0 => none
  | altFuel + 1 => Id.run do
    if pat.contains '|' then
      for branch in pat.splitOn "|" do
        if let some endPos := matchRegexAtAux altFuel branch flags text startIdx then
          return some endPos
      return none

    let ci := flags.contains 'i'
    let tChars := text.toList.toArray
    let pChars := pat.toList.toArray
    let norm (c : Char) : Char := if ci then c.toLower else c

    let matchClass (pIdx : Nat) (ch : Char) : Option (Bool × Nat) := Id.run do
      let mut i := pIdx + 1
      let mut neg := false
      if i < pChars.size && charAt pChars i == '^' then
        neg := true; i := i + 1
      let mut hit := false
      let nc := norm ch
      while i < pChars.size && charAt pChars i != ']' do
        if charAt pChars i == '\\' && i + 1 < pChars.size then
          let esc := charAt pChars (i + 1)
          let m := match esc with
            | 'd' => ch.isDigit
            | 'w' => ch.isAlphanum || ch == '_'
            | 's' => ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r'
            | other => nc == norm other
          if m then hit := true
          i := i + 2
        else if i + 2 < pChars.size && charAt pChars (i + 1) == '-' && charAt pChars (i + 2) != ']' then
          let lo := norm (charAt pChars i)
          let hi := norm (charAt pChars (i + 2))
          if lo <= nc && nc <= hi then hit := true
          i := i + 3
        else
          if nc == norm (charAt pChars i) then hit := true
          i := i + 1
      if i < pChars.size && charAt pChars i == ']' then
        return some (if neg then !hit else hit, i + 1)
      return none

    let rec go (pi ti fuel : Nat) : Option Nat :=
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        if pi >= pChars.size then some ti
        else
          let pc := charAt pChars pi
          if pc == '^' then
            if ti == 0 then go (pi + 1) ti fuel' else none
          else if pc == '$' then
            if ti == tChars.size then go (pi + 1) ti fuel' else none
          else
            let (atomPred, nextPi) : (Char → Bool) × Nat :=
              if pc == '.' then ((fun c => c != '\n'), pi + 1)
              else if pc == '\\' && pi + 1 < pChars.size then
                let esc := charAt pChars (pi + 1)
                let fn : Char → Bool := match esc with
                  | 'd' => Char.isDigit
                  | 'D' => fun c => !c.isDigit
                  | 'w' => fun c => c.isAlphanum || c == '_'
                  | 'W' => fun c => !(c.isAlphanum || c == '_')
                  | 's' => fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r'
                  | 'S' => fun c => !(c == ' ' || c == '\t' || c == '\n' || c == '\r')
                  | other => fun c => norm c == norm other
                (fn, pi + 2)
              else if pc == '[' then
                match matchClass pi 'a' with
                | some (_, endP) => ((fun c => (matchClass pi c).map (·.1) |>.getD false), endP)
                | none => ((fun c => norm c == norm pc), pi + 1)
              else
                ((fun c => norm c == norm pc), pi + 1)
            let quant := pChars.getD nextPi '\x00'
            if quant == '*' || quant == '+' || quant == '?' then
              let qNext := nextPi + 1
              let minRep := if quant == '+' then 1 else 0
              let maxRep := if quant == '?' then 1 else tChars.size - ti
              Id.run do
                let mut matched := 0
                while matched < maxRep && ti + matched < tChars.size && atomPred (charAt tChars (ti + matched)) do
                  matched := matched + 1
                let mut k := matched
                let mut found : Option Nat := none
                while k >= minRep do
                  if let some endTi := go qNext (ti + k) fuel' then
                    found := some endTi; break
                  if k == 0 then break
                  k := k - 1
                return found
            else
              if ti < tChars.size && atomPred (charAt tChars ti) then
                go nextPi (ti + 1) fuel'
              else
                none

    return go 0 startIdx (tChars.size * 4 + pChars.size * 4 + 64)

private def matchRegexAt (pat : String) (flags : String) (text : String) (startIdx : Nat) : Option Nat :=
  matchRegexAtAux 16 pat flags text startIdx

/-- Search anywhere in `text` for a regex match, returning `(startIdx, endIdx)`. -/
def regexSearch (pat flags text : String) (fromIdx : Nat := 0) : Option (Nat × Nat) := Id.run do
  let n := text.length
  if pat.startsWith "^" then
    if fromIdx == 0 then
      match matchRegexAt pat flags text 0 with
      | some e => return some (0, e)
      | none => return none
    else return none
  for i in [fromIdx:n + 1] do
    if let some e := matchRegexAt pat flags text i then
      return some (i, e)
  return none

/-- Replace first (or all if `g` flag) matches of regex `pat` with `repl`. -/
def regexReplace (pat flags text repl : String) : String := Id.run do
  let isGlobal := flags.contains 'g'
  let tChars := text.toList.toArray
  let mut out : Array Char := #[]
  let mut pos := 0
  let mut fuel := tChars.size + 2
  while pos <= tChars.size && fuel > 0 do
    fuel := fuel - 1
    match regexSearch pat flags text pos with
    | none =>
      for j in [pos:tChars.size] do out := out.push (charAt tChars j)
      break
    | some (s, e) =>
      for j in [pos:s] do out := out.push (charAt tChars j)
      for c in repl.toList do out := out.push c
      if !isGlobal then
        for j in [e:tChars.size] do out := out.push (charAt tChars j)
        break
      if e == pos then
        if pos < tChars.size then out := out.push (charAt tChars pos)
        pos := pos + 1
      else
        pos := e
  return String.ofList out.toList

/--
Arena-backed JavaScript value (reference identity via `Nat` heap handles — 100% strictly positive!).
-/
inductive JsVal where
  | undef
  | null
  | bool    (v : Bool)
  | num     (v : Float)
  | str     (v : String)
  | regex   (pat : String) (flags : String)
  | arr     (id : Nat)
  | obj     (id : Nat)
  | set     (id : Nat)
  | map     (id : Nat)
  | closure (id : Nat)
  | native  (id : Nat) (name : String)
  deriving BEq, Inhabited

/-- Stored closure payload in the JS heap. -/
structure JsClosureData where
  name      : Option String
  params    : Array (String × Bool × Option JsExpr)
  body      : Sum JsExpr (Array JsStmt)
  scopeId   : Nat
  rawSource : String

instance : Inhabited JsClosureData :=
  ⟨{ name := none, params := #[], body := .inr #[], scopeId := 0, rawSource := "" }⟩

/-- Control flow signal inside statement evaluation. -/
inductive JsFlow where
  | normal   (val : JsVal)
  | ret      (val : JsVal)
  | brk      (label : Option String)
  | cont     (label : Option String)
  | thrown   (val : JsVal)
  deriving Inhabited

/-- Format a JS Float cleanly (`42`, `0`, `-1`, `0.2`, `NaN`, `Infinity`). -/
def formatJsNumber (f : Float) : String :=
  if f.isNaN then "NaN"
  else if f.isInf then if f < 0.0 then "-Infinity" else "Infinity"
  else
    let i := f.toInt64
    if Float.ofInt i.toInt == f then toString i.toInt
    else toString f

def JsVal.isTruthy : JsVal → Bool
  | .undef => false
  | .null => false
  | .bool b => b
  | .num f => f != 0.0 && !f.isNaN
  | .str s => !s.isEmpty
  | _ => true

def JsVal.toNum : JsVal → Float
  | .undef => 0.0 / 0.0
  | .null => 0.0
  | .bool b => if b then 1.0 else 0.0
  | .num f => f
  | .str s =>
    let t := strTrim s
    if t.isEmpty then 0.0
    else match parseIntAuto t with
      | some iv => Float.ofInt iv
      | none => (parseFloat? t).getD (0.0 / 0.0)
  | _ => 0.0 / 0.0

def JsVal.toIntVal (v : JsVal) : Int :=
  let f := v.toNum
  if f.isNaN || f.isInf then 0 else f.toInt64.toInt

def JsVal.strictEq (a b : JsVal) : Bool := a == b

def JsVal.looseEq (a b : JsVal) : Bool :=
  match a, b with
  | .null, .undef | .undef, .null => true
  | .bool _, _ | _, .bool _ => a.toNum == b.toNum
  | .num _, .str _ | .str _, .num _ => a.toNum == b.toNum
  | _, _ => a == b

def JsVal.typeofStr : JsVal → String
  | .undef => "undefined"
  | .null => "object"
  | .bool _ => "boolean"
  | .num _ => "number"
  | .str _ => "string"
  | .closure _ | .native _ _ => "function"
  | _ => "object"

/-- Heap arena storing all mutable JS objects (with getter/setter property descriptors, #49),
    arrays, Sets, Maps, lexical scopes, and closures. -/
structure JsHeap where
  arrays      : Array (Array JsVal) := #[]
  objects     : Array (Array (String × JsVal)) := #[]
  objGetters  : Array (Std.HashMap String JsVal) := #[]
  objSetters  : Array (Std.HashMap String JsVal) := #[]
  sets        : Array (Array JsVal) := #[]
  maps        : Array (Array (JsVal × JsVal)) := #[]
  closures    : Array JsClosureData := #[]
  scopes      : Array (Std.HashMap String JsVal × Option Nat) := #[({}, none)]
  globalObjId : Option Nat := none
  deriving Inhabited

/-- Lexical scope + arena handle into a `JsHeap` (strictly positive, zero self-recursion!). -/
structure JsScope where
  heapRef : IO.Ref JsHeap
  rtId    : Nat
  scopeId : Nat

initialize jsNativeTables : IO.Ref (Array (Array (JsScope → JsVal → Array JsVal → IO JsVal))) ← IO.mkRef #[]

namespace JsScope

def mkRoot : IO JsScope := do
  let rtId ← jsNativeTables.modifyGet fun tbls => (tbls.size, tbls.push #[])
  return {
    heapRef := ← IO.mkRef {}
    rtId := rtId
    scopeId := 0
  }

def mkChild (sc : JsScope) : IO JsScope := do
  let newId ← sc.heapRef.modifyGet fun h =>
    (h.scopes.size, { h with scopes := h.scopes.push ({}, some sc.scopeId) })
  return { sc with scopeId := newId }

def atScope (sc : JsScope) (sid : Nat) : JsScope :=
  { sc with scopeId := sid }

def define (sc : JsScope) (k : String) (v : JsVal) : IO Unit :=
  sc.heapRef.modify fun h =>
    if hlt : sc.scopeId < h.scopes.size then
      let (m, par) := h.scopes[sc.scopeId]
      { h with scopes := h.scopes.set sc.scopeId (m.insert k v, par) hlt }
    else h

def mkNative (sc : JsScope) (name : String) (fn : JsScope → JsVal → Array JsVal → IO JsVal) : IO JsVal := do
  let id ← jsNativeTables.modifyGet fun tbls =>
    if hlt : sc.rtId < tbls.size then
      let cur := tbls[sc.rtId]
      (cur.size, tbls.set sc.rtId (cur.push fn) hlt)
    else (0, tbls)
  return JsVal.native id name

def defineNative (sc : JsScope) (name : String) (fn : JsScope → JsVal → Array JsVal → IO JsVal) : IO JsVal := do
  let v ← sc.mkNative name fn
  sc.define name v
  return v

def getNative? (sc : JsScope) (id : Nat) : IO (Option (JsScope → JsVal → Array JsVal → IO JsVal)) := do
  let tbls ← jsNativeTables.get
  return (tbls.getD sc.rtId #[])[id]?

def lookup? (sc : JsScope) (k : String) : IO (Option JsVal) := do
  let h ← sc.heapRef.get
  let rec go (sid fuel : Nat) : Option JsVal :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match h.scopes[sid]? with
      | none => none
      | some (m, par) =>
        match m.get? k with
        | some v => some v
        | none =>
          match par with
          | some pid => go pid fuel'
          | none => none
  return go sc.scopeId (h.scopes.size + 1)

def assign (sc : JsScope) (k : String) (v : JsVal) : IO Unit := do
  let h ← sc.heapRef.get
  let rec findScope (sid fuel : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | fuel' + 1 =>
      match h.scopes[sid]? with
      | none => 0
      | some (m, par) =>
        if m.contains k then sid
        else match par with
          | some pid => findScope pid fuel'
          | none => 0
  let tgt := findScope sc.scopeId (h.scopes.size + 1)
  sc.heapRef.modify fun h' =>
    if hlt : tgt < h'.scopes.size then
      let (m, par) := h'.scopes[tgt]
      { h' with scopes := h'.scopes.set tgt (m.insert k v, par) hlt }
    else h'

def mkObj (sc : JsScope) (pairs : Array (String × JsVal) := #[]) : IO JsVal := do
  let id ← sc.heapRef.modifyGet fun h =>
    (h.objects.size, {
      h with
      objects := h.objects.push pairs
      objGetters := h.objGetters.push {}
      objSetters := h.objSetters.push {}
    })
  return .obj id

def mkArr (sc : JsScope) (items : Array JsVal := #[]) : IO JsVal := do
  let id ← sc.heapRef.modifyGet fun h => (h.arrays.size, { h with arrays := h.arrays.push items })
  return .arr id

def mkSet (sc : JsScope) (items : Array JsVal := #[]) : IO JsVal := do
  let id ← sc.heapRef.modifyGet fun h => (h.sets.size, { h with sets := h.sets.push items })
  return .set id

def mkMap (sc : JsScope) (items : Array (JsVal × JsVal) := #[]) : IO JsVal := do
  let id ← sc.heapRef.modifyGet fun h => (h.maps.size, { h with maps := h.maps.push items })
  return .map id

def mkClosure (sc : JsScope) (data : JsClosureData) : IO JsVal := do
  let id ← sc.heapRef.modifyGet fun h => (h.closures.size, { h with closures := h.closures.push data })
  return .closure id

def getArr (sc : JsScope) (id : Nat) : IO (Array JsVal) :=
  return (← sc.heapRef.get).arrays.getD id #[]

def setArr (sc : JsScope) (id : Nat) (xs : Array JsVal) : IO Unit :=
  sc.heapRef.modify fun h =>
    if hlt : id < h.arrays.size then { h with arrays := h.arrays.set id xs hlt } else h

def getObjPairs (sc : JsScope) (id : Nat) : IO (Array (String × JsVal)) := do
  let h ← sc.heapRef.get
  if h.globalObjId == some id then
    if let some (m, _) := h.scopes[0]? then
      return m.toList.toArray
  return h.objects.getD id #[]

def objGetGetter? (sc : JsScope) (id : Nat) (key : String) : IO (Option JsVal) := do
  let h ← sc.heapRef.get
  return (h.objGetters.getD id {}).get? key

def objGetSetter? (sc : JsScope) (id : Nat) (key : String) : IO (Option JsVal) := do
  let h ← sc.heapRef.get
  return (h.objSetters.getD id {}).get? key

def objDefineGetter (sc : JsScope) (v : JsVal) (key : String) (fn : JsVal) : IO Unit := do
  match v with
  | .obj id =>
    sc.heapRef.modify fun h =>
      let getters' :=
        if hlt : id < h.objGetters.size then
          h.objGetters.set id ((h.objGetters[id]).insert key fn) hlt
        else h.objGetters
      -- Also record key in `objects` (if absent) so `Object.keys`/`for..in` see getter properties
      let objects' :=
        if hlt : id < h.objects.size then
          let ps := h.objects[id]
          if ps.any (fun p => p.1 == key) then h.objects
          else h.objects.set id (ps.push (key, fn)) hlt
        else h.objects
      { h with objects := objects', objGetters := getters' }
  | _ => pure ()

def objDefineSetter (sc : JsScope) (v : JsVal) (key : String) (fn : JsVal) : IO Unit := do
  match v with
  | .obj id =>
    sc.heapRef.modify fun h =>
      let setters' :=
        if hlt : id < h.objSetters.size then
          h.objSetters.set id ((h.objSetters[id]).insert key fn) hlt
        else h.objSetters
      let objects' :=
        if hlt : id < h.objects.size then
          let ps := h.objects[id]
          if ps.any (fun p => p.1 == key) then h.objects
          else h.objects.set id (ps.push (key, fn)) hlt
        else h.objects
      { h with objects := objects', objSetters := setters' }
  | _ => pure ()

def objGet (sc : JsScope) (v : JsVal) (key : String) : IO JsVal := do
  match v with
  | .obj id =>
    let h ← sc.heapRef.get
    if h.globalObjId == some id then
      if let some (m, _) := h.scopes[0]? then
        return m.getD key .undef
    let pairs := h.objects.getD id #[]
    return (pairs.find? fun p => p.1 == key).map (·.2) |>.getD .undef
  | _ => return .undef

def objSet (sc : JsScope) (v : JsVal) (key : String) (val : JsVal) : IO Unit := do
  match v with
  | .obj id =>
    sc.heapRef.modify fun h =>
      if h.globalObjId == some id then
        if hlt : 0 < h.scopes.size then
          let (m, par) := h.scopes[0]
          { h with scopes := h.scopes.set 0 (m.insert key val, par) hlt }
        else h
      else if hlt : id < h.objects.size then
        let ps := h.objects[id]
        let ps' := match ps.findIdx? (fun p => p.1 == key) with
          | some idx => ps.setIfInBounds idx (key, val)
          | none => ps.push (key, val)
        { h with objects := h.objects.set id ps' hlt }
      else h
  | _ => pure ()

def objDelete (sc : JsScope) (v : JsVal) (key : String) : IO Unit := do
  match v with
  | .obj id =>
    sc.heapRef.modify fun h =>
      if h.globalObjId == some id then
        if hlt : 0 < h.scopes.size then
          let (m, par) := h.scopes[0]
          { h with scopes := h.scopes.set 0 (m.erase key, par) hlt }
        else h
      else if hlt : id < h.objects.size then
        let g' := if hg : id < h.objGetters.size then h.objGetters.set id ((h.objGetters[id]).erase key) hg else h.objGetters
        let s' := if hs : id < h.objSetters.size then h.objSetters.set id ((h.objSetters[id]).erase key) hs else h.objSetters
        { h with objects := h.objects.set id (h.objects[id].filter fun p => p.1 != key) hlt, objGetters := g', objSetters := s' }
      else h
  | _ => pure ()

def objHas (sc : JsScope) (v : JsVal) (key : String) : IO Bool := do
  match v with
  | .obj id =>
    let h ← sc.heapRef.get
    if h.globalObjId == some id then
      if let some (m, _) := h.scopes[0]? then
        return m.contains key
    if (h.objGetters.getD id {}).contains key || (h.objSetters.getD id {}).contains key then
      return true
    return (h.objects.getD id #[]).any fun p => p.1 == key
  | _ => return false

def getSet (sc : JsScope) (id : Nat) : IO (Array JsVal) :=
  return (← sc.heapRef.get).sets.getD id #[]

def setSet (sc : JsScope) (id : Nat) (xs : Array JsVal) : IO Unit :=
  sc.heapRef.modify fun h =>
    if hlt : id < h.sets.size then { h with sets := h.sets.set id xs hlt } else h

def getMap (sc : JsScope) (id : Nat) : IO (Array (JsVal × JsVal)) :=
  return (← sc.heapRef.get).maps.getD id #[]

def setMap (sc : JsScope) (id : Nat) (ps : Array (JsVal × JsVal)) : IO Unit :=
  sc.heapRef.modify fun h =>
    if hlt : id < h.maps.size then { h with maps := h.maps.set id ps hlt } else h

def getClosure? (sc : JsScope) (id : Nat) : IO (Option JsClosureData) :=
  return (← sc.heapRef.get).closures[id]?

def toJsStringAux (fuel : Nat) (sc : JsScope) (v : JsVal) : IO String :=
  match fuel with
  | 0 => throw (IO.userError "InternalError: JS toString recursion limit exceeded")
  | fuel + 1 =>
    match v with
    | .undef => return "undefined"
    | .null => return "null"
    | .bool b => return if b then "true" else "false"
    | .num f => return formatJsNumber f
    | .str s => return s
    | .regex pat flags => return s!"/{pat}/{flags}"
    | .arr id => do
      let xs ← sc.getArr id
      let mut parts : Array String := Array.mkEmpty xs.size
      for x in xs do
        match x with
        | .null | .undef => parts := parts.push ""
        | other => parts := parts.push (← sc.toJsStringAux fuel other)
      return ",".intercalate parts.toList
    | .closure id => do
      match ← sc.getClosure? id with
      | some cd => return cd.rawSource
      | none => return "function() {}"
    | .native _ nm => return s!"function {nm}() \{ [native code] }"
    | .obj _ => return "[object Object]"
    | .set _ => return "[object Set]"
    | .map _ => return "[object Map]"

def toJsString (sc : JsScope) (v : JsVal) : IO String :=
  sc.toJsStringAux 1024 v

def jsonToJsValAux (fuel : Nat) (sc : JsScope) (j : Lean.Json) : IO JsVal :=
  match fuel with
  | 0 => throw (IO.userError "JSON.parse nesting limit exceeded")
  | fuel + 1 =>
    match j with
    | .null => return .null
    | .bool b => return .bool b
    | .num n => return .num n.toFloat
    | .str s => return .str s
    | .arr xs => do
      let mut out : Array JsVal := Array.mkEmpty xs.size
      for x in xs do out := out.push (← sc.jsonToJsValAux fuel x)
      sc.mkArr out
    | .obj kvs => do
      let mut pairs : Array (String × JsVal) := #[]
      for (k, v) in kvs.toList do
        pairs := pairs.push (k, ← sc.jsonToJsValAux fuel v)
      sc.mkObj pairs

def jsonToJsVal (sc : JsScope) (j : Lean.Json) : IO JsVal :=
  sc.jsonToJsValAux 1024 j

def jsValToJsonAux (fuel : Nat) (sc : JsScope) (v : JsVal) : IO Lean.Json :=
  match fuel with
  | 0 => throw (IO.userError "InternalError: JSON.stringify recursion limit exceeded")
  | fuel + 1 =>
    match v with
    | .undef | .null => return .null
    | .bool b => return .bool b
    | .num f =>
      let i := f.toInt64
      if Float.ofInt i.toInt == f then return Lean.toJson i.toInt
      else match Lean.JsonNumber.fromFloat? f with
        | .inr n => return .num n
        | .inl _ => return .null
    | .str s => return .str s
    | .arr id => do
      let xs ← sc.getArr id
      let mut out : Array Lean.Json := Array.mkEmpty xs.size
      for x in xs do out := out.push (← sc.jsValToJsonAux fuel x)
      return .arr out
    | .obj id => do
      let pairs ← sc.getObjPairs id
      let mut out : List (String × Lean.Json) := []
      for (k, val) in pairs do
        match val with
        | .undef | .closure _ | .native _ _ => pure ()
        | other => out := (k, ← sc.jsValToJsonAux fuel other) :: out
      return Lean.Json.mkObj out.reverse
    | _ => return .null

def jsValToJson (sc : JsScope) (v : JsVal) : IO Lean.Json :=
  sc.jsValToJsonAux 1024 v

/-- Exact port of `jsifier.mjs:stringifyWithFunctions`. -/
def stringifyWithFunctionsAux (fuel : Nat) (sc : JsScope) (v : JsVal) : IO String :=
  match fuel with
  | 0 => throw (IO.userError "InternalError: stringifyWithFunctions recursion limit exceeded")
  | fuel + 1 =>
    match v with
    | .closure id => do
      match ← sc.getClosure? id with
      | some cd => return cd.rawSource
      | none => return "function() {}"
    | .native _ nm => return s!"function {nm}() \{}"
    | .undef => return "undefined"
    | .null => return "null"
    | .bool b => return if b then "true" else "false"
    | .num f => return formatJsNumber f
    | .str s => return (Lean.Json.str s).compress
    | .regex pat flags => return s!"/{pat}/{flags}"
    | .set _ => return "new Set"
    | .map _ => return "new Map"
    | .arr id => do
      let xs ← sc.getArr id
      let mut parts : Array String := Array.mkEmpty xs.size
      for x in xs do parts := parts.push (← sc.stringifyWithFunctionsAux fuel x)
      return "[" ++ ",".intercalate parts.toList ++ "]"
    | .obj id => do
      let pairs ← sc.getObjPairs id
      let mut out := "{\n"
      for (k, val) in pairs do
        let str ← sc.stringifyWithFunctionsAux fuel val
        let isMethod := match val with
          | .closure _ => str.startsWith k || str.startsWith ("async " ++ k) || str.startsWith ("get " ++ k) || str.startsWith ("set " ++ k)
          | _ => false
        if isMethod then
          out := out ++ str ++ ",\n"
        else
          let escKey :=
            if isJsIdentifier k || isUnsignedInt k then k
            else "'" ++ k.replace "'" "\\'" ++ "'"
          out := out ++ s!"{escKey}:{str},\n"
      return out ++ "}"

def stringifyWithFunctions (sc : JsScope) (v : JsVal) : IO String :=
  sc.stringifyWithFunctionsAux 1024 v

end JsScope

private def jsParseInt (s : String) (radixOpt : Option Nat) : Float :=
  let t := strTrim s
  if t.isEmpty then 0.0 / 0.0
  else
    let (neg, rest) :=
      if t.startsWith "-" then (true, strDrop t 1)
      else if t.startsWith "+" then (false, strDrop t 1)
      else (false, t)
    let (rad, digits) :=
      if (radixOpt == none || radixOpt == some 16) && (rest.startsWith "0x" || rest.startsWith "0X") then
        (16, strDrop rest 2)
      else
        (radixOpt.getD 10, rest)
    let (acc, any) := Id.run do
      let mut acc : Int := 0
      let mut any := false
      for c in digits.toList do
        let dOpt : Option Nat :=
          if c.isDigit then some (c.toNat - '0'.toNat)
          else if 'a' <= c && c <= 'z' then some (c.toNat - 'a'.toNat + 10)
          else if 'A' <= c && c <= 'Z' then some (c.toNat - 'A'.toNat + 10)
          else none
        match dOpt with
        | some d =>
          if d < rad then
            acc := acc * rad + d; any := true
          else break
        | none => break
      return (acc, any)
    if !any then 0.0 / 0.0
    else Float.ofInt (if neg then -acc else acc)

mutual

def callJsValAux (fuel : Nat) (sc : JsScope) (callee : JsVal) (thisVal : JsVal) (args : Array JsVal) : IO JsVal := do
  match fuel with
  | 0 => throw (IO.userError "JS evaluation recursion limit exceeded in callJsVal")
  | fuel + 1 =>
    match callee with
    | .native id _ =>
      match ← sc.getNative? id with
      | some fn => fn sc thisVal args
      | none => return .undef
    | .closure id =>
      let some cd ← sc.getClosure? id | return .undef
      let child ← (sc.atScope cd.scopeId).mkChild
      child.define "this" thisVal
      child.define "arguments" (← child.mkArr args)
      for i in [:cd.params.size] do
        if let some (pName, isRest, defOpt) := cd.params[i]? then
          if isRest then
            let restItems := if i < args.size then args.extract i args.size else #[]
            child.define pName (← child.mkArr restItems)
          else
            let argVal ← match args[i]? with
              | some .undef | none =>
                match defOpt with
                | some defExpr => evalExprAux fuel child defExpr
                | none => pure .undef
              | some v => pure v
            child.define pName argVal
      match cd.body with
      | .inl expr => evalExprAux fuel child expr
      | .inr stmts =>
        match ← evalStmtsAux fuel child stmts with
        | .ret v => return v
        | .thrown v => throw (IO.userError s!"JS uncaught throw: {← child.toJsString v}")
        | _ => return .undef
    | _ => return .undef

def getPropertyAux (fuel : Nat) (sc : JsScope) (obj : JsVal) (key : String) : IO JsVal := do
  match fuel with
  | 0 => throw (IO.userError "JS evaluation recursion limit exceeded in getProperty")
  | fuel + 1 =>
    match obj with
    | .str s =>
      match key with
      | "length" => return .num (Float.ofNat s.length)
      | "startsWith" => sc.mkNative "startsWith" fun env _ args => do
        return .bool (s.startsWith (← env.toJsString (args.getD 0 .undef)))
      | "endsWith" => sc.mkNative "endsWith" fun env _ args => do
        return .bool (s.endsWith (← env.toJsString (args.getD 0 .undef)))
      | "includes" => sc.mkNative "includes" fun env _ args => do
        return .bool (strContainsSubstr s (← env.toJsString (args.getD 0 .undef)))
      | "indexOf" => sc.mkNative "indexOf" fun env _ args => do
        let sub ← env.toJsString (args.getD 0 .undef)
        if sub.isEmpty then return .num 0.0
        match s.splitOn sub with
        | [] | [_] => return .num (-1.0)
        | first :: _ => return .num (Float.ofNat first.length)
      | "trim" => sc.mkNative "trim" fun _ _ _ => return .str (strTrim s)
      | "trimStart" => sc.mkNative "trimStart" fun _ _ _ => return .str s.trimAsciiStart.toString
      | "trimEnd" => sc.mkNative "trimEnd" fun _ _ _ => return .str s.trimAsciiEnd.toString
      | "toLowerCase" => sc.mkNative "toLowerCase" fun _ _ _ => return .str s.toLower
      | "toUpperCase" => sc.mkNative "toUpperCase" fun _ _ _ => return .str s.toUpper
      | "charCodeAt" => sc.mkNative "charCodeAt" fun _ _ args => do
        let idx := (args.getD 0 (.num 0)).toIntVal
        let cs := s.toList.toArray
        if idx >= 0 then
          match cs[idx.toNat]? with
          | some ch => return .num (Float.ofNat ch.toNat)
          | none => return .num (0.0 / 0.0)
        else return .num (0.0 / 0.0)
      | "charAt" => sc.mkNative "charAt" fun _ _ args => do
        let idx := (args.getD 0 (.num 0)).toIntVal
        let cs := s.toList.toArray
        if idx >= 0 then
          match cs[idx.toNat]? with
          | some ch => return .str (String.singleton ch)
          | none => return .str ""
        else return .str ""
      | "slice" => sc.mkNative "slice" fun _ _ args => do
        let cs := s.toList.toArray
        let len : Int := cs.size
        let normIdx (raw : Int) : Nat := (if raw < 0 then max 0 (len + raw) else min len raw).toNat
        let startI := normIdx (args.getD 0 (.num 0)).toIntVal
        let endI := match args[1]? with | some .undef | none => cs.size | some v => normIdx v.toIntVal
        if endI <= startI then return .str ""
        return .str (String.ofList (cs.extract startI endI).toList)
      | "substring" => sc.mkNative "substring" fun _ _ args => do
        let sOpt := match args[0]? with | some .undef | none => none | some v => some v.toIntVal
        let eOpt := match args[1]? with | some .undef | none => none | some v => some v.toIntVal
        return .str (jsStringSubstring s sOpt eOpt)
      | "substr" => sc.mkNative "substr" fun _ _ args => do
        let cs := s.toList.toArray
        let startI := (max 0 (args.getD 0 (.num 0)).toIntVal).toNat
        let count := match args[1]? with | some .undef | none => cs.size - startI | some v => (max 0 v.toIntVal).toNat
        return .str (String.ofList (cs.extract startI (min cs.size (startI + count))).toList)
      | "split" => sc.mkNative "split" fun env _ args => do
        match (args[0]? : Option JsVal) with
        | none | some .undef => env.mkArr #[.str s]
        | some (.regex pat flags) =>
          let tChars := s.toList.toArray
          let mut parts : Array JsVal := #[]
          let mut pos := 0
          let mut loopFuel := tChars.size + 2
          while pos <= tChars.size && loopFuel > 0 do
            loopFuel := loopFuel - 1
            match regexSearch pat flags s pos with
            | none =>
              parts := parts.push (.str (String.ofList (tChars.extract pos tChars.size).toList))
              break
            | some (ms, me) =>
              parts := parts.push (.str (String.ofList (tChars.extract pos ms).toList))
              pos := if me == pos then pos + 1 else me
          env.mkArr parts
        | some sepVal =>
          let sep ← env.toJsString sepVal
          if sep.isEmpty then env.mkArr (s.toList.toArray.map fun c => .str (String.singleton c))
          else env.mkArr ((s.splitOn sep).toArray.map .str)
      | "replace" => sc.mkNative "replace" fun env _ args => do
        let replArg := args.getD 1 (.str "")
        let isCallback := match replArg with | .closure _ | .native _ _ => true | _ => false
        match (args[0]? : Option JsVal) with
        | some (.regex pat flags) =>
          if !isCallback then
            let repl ← env.toJsString replArg
            return .str (regexReplace pat flags s repl)
          else
            -- Support callback function `str.replace(re, fn)` (#49)
            let isGlobal := flags.contains 'g'
            let tChars := s.toList.toArray
            let mut out : Array Char := #[]
            let mut pos := 0
            let mut loopFuel := tChars.size + 2
            while pos <= tChars.size && loopFuel > 0 do
              loopFuel := loopFuel - 1
              match regexSearch pat flags s pos with
              | none =>
                for j in [pos:tChars.size] do out := out.push (charAt tChars j)
                break
              | some (ms, me) =>
                for j in [pos:ms] do out := out.push (charAt tChars j)
                let matched := String.ofList (tChars.extract ms me).toList
                let cbRes ← callJsValAux fuel env replArg .undef #[.str matched, .num (Float.ofNat ms), .str s]
                let replStr ← env.toJsString cbRes
                for c in replStr.toList do out := out.push c
                if !isGlobal then
                  for j in [me:tChars.size] do out := out.push (charAt tChars j)
                  break
                if me == pos then
                  if pos < tChars.size then out := out.push (charAt tChars pos)
                  pos := pos + 1
                else
                  pos := me
            return .str (String.ofList out.toList)
        | some patVal =>
          let pat ← env.toJsString patVal
          match s.splitOn pat with
          | [] | [_] => return .str s
          | first :: rest =>
            let repl ←
              if isCallback then
                let cbRes ← callJsValAux fuel env replArg .undef #[.str pat, .num (Float.ofNat first.length), .str s]
                env.toJsString cbRes
              else
                env.toJsString replArg
            return .str (first ++ repl ++ pat.intercalate rest)
        | none => return .str s
      | "replaceAll" => sc.mkNative "replaceAll" fun env _ args => do
        let repl ← env.toJsString (args.getD 1 (.str ""))
        match (args[0]? : Option JsVal) with
        | some (.regex pat flags) => return .str (regexReplace pat (flags ++ "g") s repl)
        | some patVal => return .str (s.replace (← env.toJsString patVal) repl)
        | none => return .str s
      | "match" => sc.mkNative "match" fun env _ args => do
        match (args[0]? : Option JsVal) with
        | some (.regex pat flags) =>
          match regexSearch pat flags s 0 with
          | some (ms, me) =>
            let cs := s.toList.toArray
            env.mkArr #[.str (String.ofList (cs.extract ms me).toList)]
          | none => return .null
        | some patVal =>
          let pat ← env.toJsString patVal
          if strContainsSubstr s pat then env.mkArr #[.str pat] else return .null
        | none => return .null
      | "repeat" => sc.mkNative "repeat" fun _ _ args => do
        let cnt := (max 0 (args.getD 0 (.num 0)).toIntVal).toNat
        return .str (String.join (List.replicate cnt s))
      | "toString" => sc.mkNative "toString" fun _ _ _ => return .str s
      | _ =>
        if let some idx := key.toNat? then
          let cs := s.toList.toArray
          if let some ch := cs[idx]? then return .str (String.singleton ch)
        return .undef

    | .arr id =>
      match key with
      | "length" => return .num (Float.ofNat (← sc.getArr id).size)
      | "push" => sc.mkNative "push" fun env _ args => do
        let xs := (← env.getArr id) ++ args
        env.setArr id xs
        return .num (Float.ofNat xs.size)
      | "pop" => sc.mkNative "pop" fun env _ _ => do
        let xs ← env.getArr id
        match xs.back? with
        | none => return .undef
        | some v =>
          env.setArr id xs.pop
          return v
      | "shift" => sc.mkNative "shift" fun env _ _ => do
        let xs ← env.getArr id
        match xs[0]? with
        | none => return .undef
        | some v =>
          env.setArr id (xs.extract 1 xs.size)
          return v
      | "unshift" => sc.mkNative "unshift" fun env _ args => do
        let xs := args ++ (← env.getArr id)
        env.setArr id xs
        return .num (Float.ofNat xs.size)
      | "join" => sc.mkNative "join" fun env _ args => do
        let sep ← match (args[0]? : Option JsVal) with | none | some .undef => pure "," | some v => env.toJsString v
        let xs ← env.getArr id
        let mut ss : Array String := Array.mkEmpty xs.size
        for x in xs do
          match x with | .null | .undef => ss := ss.push "" | other => ss := ss.push (← env.toJsString other)
        return .str (sep.intercalate ss.toList)
      | "includes" => sc.mkNative "includes" fun env _ args => do
        let tgt := args.getD 0 .undef
        return .bool ((← env.getArr id).any fun x => x == tgt)
      | "indexOf" => sc.mkNative "indexOf" fun env _ args => do
        let tgt := args.getD 0 .undef
        match (← env.getArr id).findIdx? (· == tgt) with
        | some i => return .num (Float.ofNat i)
        | none => return .num (-1.0)
      | "slice" => sc.mkNative "slice" fun env _ args => do
        let xs ← env.getArr id
        let len : Int := xs.size
        let normIdx (raw : Int) : Nat := (if raw < 0 then max 0 (len + raw) else min len raw).toNat
        let s := normIdx (args.getD 0 (.num 0)).toIntVal
        let e := match args[1]? with | none | some .undef => xs.size | some v => normIdx v.toIntVal
        env.mkArr (xs.extract s e)
      | "concat" => sc.mkNative "concat" fun env _ args => do
        let mut out ← env.getArr id
        for a in args do
          match a with | .arr id2 => out := out ++ (← env.getArr id2) | other => out := out.push other
        env.mkArr out
      | "map" => sc.mkNative "map" fun env _ args => do
        let fn := args.getD 0 .undef
        let xs ← env.getArr id
        let mut out : Array JsVal := Array.mkEmpty xs.size
        for i in [:xs.size] do
          let elem := xs.getD i .undef
          out := out.push (← callJsValAux fuel env fn .undef #[elem, .num (Float.ofNat i), .arr id])
        env.mkArr out
      | "filter" => sc.mkNative "filter" fun env _ args => do
        let fn := args.getD 0 .undef
        let xs ← env.getArr id
        let mut out : Array JsVal := #[]
        for i in [:xs.size] do
          let elem := xs.getD i .undef
          if (← callJsValAux fuel env fn .undef #[elem, .num (Float.ofNat i), .arr id]).isTruthy then
            out := out.push elem
        env.mkArr out
      | "forEach" => sc.mkNative "forEach" fun env _ args => do
        let fn := args.getD 0 .undef
        let xs ← env.getArr id
        for i in [:xs.size] do
          let elem := xs.getD i .undef
          let _ ← callJsValAux fuel env fn .undef #[elem, .num (Float.ofNat i), .arr id]
        return .undef
      | "some" => sc.mkNative "some" fun env _ args => do
        let fn := args.getD 0 .undef
        let xs ← env.getArr id
        for i in [:xs.size] do
          let elem := xs.getD i .undef
          if (← callJsValAux fuel env fn .undef #[elem, .num (Float.ofNat i), .arr id]).isTruthy then return .bool true
        return .bool false
      | "every" => sc.mkNative "every" fun env _ args => do
        let fn := args.getD 0 .undef
        let xs ← env.getArr id
        for i in [:xs.size] do
          let elem := xs.getD i .undef
          if !(← callJsValAux fuel env fn .undef #[elem, .num (Float.ofNat i), .arr id]).isTruthy then return .bool false
        return .bool true
      | "find" => sc.mkNative "find" fun env _ args => do
        let fn := args.getD 0 .undef
        let xs ← env.getArr id
        for i in [:xs.size] do
          let elem := xs.getD i .undef
          if (← callJsValAux fuel env fn .undef #[elem, .num (Float.ofNat i), .arr id]).isTruthy then return elem
        return .undef
      | "reduce" => sc.mkNative "reduce" fun env _ args => do
        let fn := args.getD 0 .undef
        let xs ← env.getArr id
        let mut acc := if args.size >= 2 then args.getD 1 .undef else xs.getD 0 .undef
        let startIdx := if args.size >= 2 then 0 else 1
        for i in [startIdx:xs.size] do
          acc ← callJsValAux fuel env fn .undef #[acc, xs.getD i .undef, .num (Float.ofNat i), .arr id]
        return acc
      | "flatMap" => sc.mkNative "flatMap" fun env _ args => do
        let fn := args.getD 0 .undef
        let xs ← env.getArr id
        let mut out : Array JsVal := #[]
        for i in [:xs.size] do
          let elem := xs.getD i .undef
          match ← callJsValAux fuel env fn .undef #[elem, .num (Float.ofNat i), .arr id] with
          | .arr id2 => out := out ++ (← env.getArr id2)
          | other => out := out.push other
        env.mkArr out
      | "reverse" => sc.mkNative "reverse" fun env _ _ => do
        env.setArr id (← env.getArr id).reverse
        return .arr id
      | "sort" => sc.mkNative "sort" fun env _ _ => do
        let xs ← env.getArr id
        let mut pairs : Array (String × JsVal) := Array.mkEmpty xs.size
        for x in xs do pairs := pairs.push (← env.toJsString x, x)
        env.setArr id ((pairs.qsort fun a b => a.1 < b.1).map (·.2))
        return .arr id
      | "at" => sc.mkNative "at" fun env _ args => do
        let xs ← env.getArr id
        let idx := (args.getD 0 (.num 0)).toIntVal
        let adj := if idx < 0 then (xs.size : Int) + idx else idx
        if adj >= 0 then return xs.getD adj.toNat .undef else return .undef
      | "toString" => sc.mkNative "toString" fun env _ _ => return .str (← env.toJsString (.arr id))
      | _ =>
        if let some idx := key.toNat? then return (← sc.getArr id).getD idx .undef
        return .undef

    | .set id =>
      match key with
      | "size" => return .num (Float.ofNat (← sc.getSet id).size)
      | "has" => sc.mkNative "has" fun env _ args => do
        let v := args.getD 0 .undef
        return .bool ((← env.getSet id).any (· == v))
      | "add" => sc.mkNative "add" fun env _ args => do
        let v := args.getD 0 .undef
        let xs ← env.getSet id
        if !xs.any (· == v) then env.setSet id (xs.push v)
        return .set id
      | "delete" => sc.mkNative "delete" fun env _ args => do
        let v := args.getD 0 .undef
        let xs ← env.getSet id
        let kept := xs.filter (· != v)
        env.setSet id kept
        return .bool (kept.size < xs.size)
      | "clear" => sc.mkNative "clear" fun env _ _ => do env.setSet id #[]; return .undef
      | "values" | "keys" => sc.mkNative "values" fun env _ _ => do env.mkArr (← env.getSet id)
      | "forEach" => sc.mkNative "forEach" fun env _ args => do
        let fn := args.getD 0 .undef
        for x in (← env.getSet id) do let _ ← callJsValAux fuel env fn .undef #[x, x, .set id]
        return .undef
      | _ => return .undef

    | .map id =>
      match key with
      | "size" => return .num (Float.ofNat (← sc.getMap id).size)
      | "has" => sc.mkNative "has" fun env _ args => do
        let k := args.getD 0 .undef
        return .bool ((← env.getMap id).any fun p => p.1 == k)
      | "get" => sc.mkNative "get" fun env _ args => do
        let k := args.getD 0 .undef
        return ((← env.getMap id).find? fun p => p.1 == k).map (·.2) |>.getD .undef
      | "set" => sc.mkNative "set" fun env _ args => do
        let k := args.getD 0 .undef
        let v := args.getD 1 .undef
        let ps ← env.getMap id
        let ps' := match ps.findIdx? (fun p => p.1 == k) with
          | some i => ps.setIfInBounds i (k, v)
          | none => ps.push (k, v)
        env.setMap id ps'
        return .map id
      | "delete" => sc.mkNative "delete" fun env _ args => do
        let k := args.getD 0 .undef
        let ps ← env.getMap id
        let kept := ps.filter fun p => p.1 != k
        env.setMap id kept
        return .bool (kept.size < ps.size)
      | "keys" => sc.mkNative "keys" fun env _ _ => do env.mkArr ((← env.getMap id).map (·.1))
      | "values" => sc.mkNative "values" fun env _ _ => do env.mkArr ((← env.getMap id).map (·.2))
      | _ => return .undef

    | .regex pat flags =>
      match key with
      | "test" => sc.mkNative "test" fun env _ args => do
        return .bool (regexSearch pat flags (← env.toJsString (args.getD 0 (.str ""))) 0).isSome
      | "exec" => sc.mkNative "exec" fun env _ args => do
        let s ← env.toJsString (args.getD 0 (.str ""))
        match regexSearch pat flags s 0 with
        | some (ms, me) => env.mkArr #[.str (String.ofList (s.toList.toArray.extract ms me).toList)]
        | none => return .null
      | _ => return .undef

    | .num f =>
      match key with
      | "toString" => sc.mkNative "toString" fun _ _ args => do
        let radix := (args.getD 0 (.num 10)).toIntVal
        if radix == 16 then
          let i := f.toInt64.toInt
          let hex := String.ofList (Nat.toDigits 16 i.natAbs)
          return .str (if i < 0 then "-" ++ hex else hex)
        return .str (formatJsNumber f)
      | _ => return .undef

    | .obj id =>
      if key == "hasOwnProperty" then
        sc.mkNative "hasOwnProperty" fun env _ args => do
          return .bool (← env.objHas (.obj id) (← env.toJsString (args.getD 0 .undef)))
      else
        -- Invoke real getter property descriptor if defined (#49 `setjmp__deps`!)
        match ← sc.objGetGetter? id key with
        | some getterFn => callJsValAux fuel sc getterFn (.obj id) #[]
        | none => sc.objGet (.obj id) key

    | .closure id =>
      if key == "toString" then
        sc.mkNative "toString" fun env _ _ => return .str (← env.toJsString (.closure id))
      else return .undef

    | _ => return .undef

def setPropertyAux (fuel : Nat) (sc : JsScope) (obj : JsVal) (key : String) (val : JsVal) : IO Unit := do
  match fuel with
  | 0 => throw (IO.userError "JS evaluation recursion limit exceeded in setProperty")
  | fuel + 1 =>
    match obj with
    | .obj id =>
      match ← sc.objGetSetter? id key with
      | some setterFn =>
        let _ ← callJsValAux fuel sc setterFn (.obj id) #[val]
        pure ()
      | none => sc.objSet obj key val
    | .arr id =>
      if let some idx := key.toNat? then
        let mut a ← sc.getArr id
        while a.size <= idx do a := a.push .undef
        sc.setArr id (a.setIfInBounds idx val)
    | _ => pure ()

def applyBinOpAux (fuel : Nat) (sc : JsScope) (op : String) (lv rv : JsVal) : IO JsVal := do
  match fuel with
  | 0 => throw (IO.userError "JS evaluation recursion limit exceeded in applyBinOp")
  | _ + 1 =>
    match op with
    | "+" =>
      match lv, rv with
      | .str _, _ | _, .str _ => return .str ((← sc.toJsString lv) ++ (← sc.toJsString rv))
      | _, _ => return .num (lv.toNum + rv.toNum)
    | "-" => return .num (lv.toNum - rv.toNum)
    | "*" => return .num (lv.toNum * rv.toNum)
    | "/" => return .num (lv.toNum / rv.toNum)
    | "%" =>
      let a := lv.toIntVal; let b := rv.toIntVal
      if b == 0 then return .num (0.0 / 0.0)
      else return .num (Float.ofInt (Int.tmod a b))
    | "**" => return .num (lv.toNum ^ rv.toNum)
    | "&" =>
      let a := Int32.ofInt lv.toIntVal; let b := Int32.ofInt rv.toIntVal
      return .num (Float.ofInt (a.toUInt32 &&& b.toUInt32).toInt32.toInt)
    | "|" =>
      let a := Int32.ofInt lv.toIntVal; let b := Int32.ofInt rv.toIntVal
      return .num (Float.ofInt (a.toUInt32 ||| b.toUInt32).toInt32.toInt)
    | "^" =>
      let a := Int32.ofInt lv.toIntVal; let b := Int32.ofInt rv.toIntVal
      return .num (Float.ofInt (a.toUInt32 ^^^ b.toUInt32).toInt32.toInt)
    | "<<" =>
      let a := Int32.ofInt lv.toIntVal; let b := (Int32.ofInt rv.toIntVal).toUInt32 &&& 31
      return .num (Float.ofInt (a.toUInt32 <<< b).toInt32.toInt)
    | ">>" =>
      let a := Int32.ofInt lv.toIntVal; let b := ((Int32.ofInt rv.toIntVal).toUInt32 &&& 31).toNat
      return .num (Float.ofInt (a.toInt / (1 <<< b)))
    | ">>>" =>
      let a := (Int32.ofInt lv.toIntVal).toUInt32; let b := (Int32.ofInt rv.toIntVal).toUInt32 &&& 31
      return .num (Float.ofNat (a >>> b).toNat)
    | "===" => return .bool (lv == rv)
    | "!==" => return .bool (lv != rv)
    | "==" => return .bool (lv.looseEq rv)
    | "!=" => return .bool (!lv.looseEq rv)
    | "<" =>
      match lv, rv with | .str a, .str b => return .bool (a < b) | _, _ => return .bool (lv.toNum < rv.toNum)
    | "<=" =>
      match lv, rv with | .str a, .str b => return .bool (a <= b) | _, _ => return .bool (lv.toNum <= rv.toNum)
    | ">" =>
      match lv, rv with | .str a, .str b => return .bool (a > b) | _, _ => return .bool (lv.toNum > rv.toNum)
    | ">=" =>
      match lv, rv with | .str a, .str b => return .bool (a >= b) | _, _ => return .bool (lv.toNum >= rv.toNum)
    | "in" =>
      let k ← sc.toJsString lv
      return .bool (← sc.objHas rv k)
    | "instanceof" =>
      match rv with
      | .native _ nm =>
        let ok := match nm, lv with
          | "Set", .set _ => true | "Map", .map _ => true
          | "Array", .arr _ => true | "RegExp", .regex .. => true | _, _ => false
        return .bool ok
      | _ => return .bool false
    | _ => return .undef

def evalArgsListAux (fuel : Nat) (sc : JsScope) (args : Array (Bool × JsExpr)) : IO (Array JsVal) := do
  match fuel with
  | 0 => throw (IO.userError "JS evaluation recursion limit exceeded in evalArgsList")
  | fuel + 1 =>
    let mut out : Array JsVal := Array.mkEmpty args.size
    for (isSp, e) in args do
      let v ← evalExprAux fuel sc e
      if isSp then
        match v with
        | .arr id => out := out ++ (← sc.getArr id)
        | .set id => out := out ++ (← sc.getSet id)
        | .str s => for c in s.toList do out := out.push (.str (String.singleton c))
        | other => out := out.push other
      else
        out := out.push v
    return out

def evalExprAux (fuel : Nat) (sc : JsScope) (e : JsExpr) : IO JsVal := do
  match fuel with
  | 0 => throw (IO.userError "JS evaluation recursion limit exceeded in evalExpr")
  | fuel + 1 =>
    match e with
    | .num v _ => return .num v
    | .str s => return .str s
    | .bool b => return .bool b
    | .null => return .null
    | .undef => return .undef
    | .regex pat flags => return .regex pat flags
    | .ident nm => return (← sc.lookup? nm).getD .undef
    | .thisExpr => return (← sc.lookup? "this").getD .undef
    | .template parts exprs =>
      let mut out := ""
      for i in [:parts.size] do
        out := out ++ parts.getD i ""
        if let some ex := exprs[i]? then
          let v ← evalExprAux fuel sc ex
          out := out ++ (← sc.toJsString v)
      return .str out
    | .taggedTemplate tag parts exprs =>
      let tagFn ← evalExprAux fuel sc tag
      let cooked ← sc.mkArr (parts.map .str)
      let mut callArgs : Array JsVal := #[cooked]
      for ex in exprs do
        callArgs := callArgs.push (← evalExprAux fuel sc ex)
      callJsValAux fuel sc tagFn .undef callArgs
    | .array elems => sc.mkArr (← evalArgsListAux fuel sc elems)
    | .object props =>
      let obj ← sc.mkObj #[]
      for p in props do
        match p with
        | .spread arg =>
          let sv ← evalExprAux fuel sc arg
          if let .obj sid := sv then
            for (k, v) in (← sc.getObjPairs sid) do
              match ← sc.objGetGetter? sid k with
              | some gfn =>
                let gv ← callJsValAux fuel sc gfn sv #[]
                sc.objSet obj k gv
              | none => sc.objSet obj k v
        | .prop key val kind _ =>
          let kStr ← match key with
            | .inl s => pure s
            | .inr ke => sc.toJsString (← evalExprAux fuel sc ke)
          let evaled ← evalExprAux fuel sc val
          match kind with
          | .get => sc.objDefineGetter obj kStr evaled
          | .set => sc.objDefineSetter obj kStr evaled
          | .init | .method => sc.objSet obj kStr evaled
      return obj
    | .unary op arg =>
      if op == "typeof" then
        match arg with
        | .ident nm => return .str (((← sc.lookup? nm).getD .undef).typeofStr)
        | other => return .str (← evalExprAux fuel sc other).typeofStr
      else if op == "delete" then
        match arg with
        | .member o prop _ => sc.objDelete (← evalExprAux fuel sc o) prop; return .bool true
        | .index o idx _ =>
          let ov ← evalExprAux fuel sc o
          let k ← sc.toJsString (← evalExprAux fuel sc idx)
          sc.objDelete ov k; return .bool true
        | _ => return .bool true
      else
        let v ← evalExprAux fuel sc arg
        match op with
        | "!" => return .bool (!v.isTruthy)
        | "+" => return .num v.toNum
        | "-" => return .num (-v.toNum)
        | "~" =>
          let i := Int32.ofInt v.toIntVal
          return .num (Float.ofInt (~~~i.toUInt32).toInt32.toInt)
        | "void" => return .undef
        | _ => return .undef
    | .update op isPre arg =>
      let delta : Float := if op == "++" then 1.0 else -1.0
      match arg with
      | .ident nm =>
        let old := ((← sc.lookup? nm).getD .undef).toNum
        let nxt := old + delta
        sc.assign nm (.num nxt)
        return .num (if isPre then nxt else old)
      | .member o prop _ =>
        let ov ← evalExprAux fuel sc o
        let old := (← getPropertyAux fuel sc ov prop).toNum
        let nxt := old + delta
        setPropertyAux fuel sc ov prop (.num nxt)
        return .num (if isPre then nxt else old)
      | .index o idx _ =>
        let ov ← evalExprAux fuel sc o
        let k ← sc.toJsString (← evalExprAux fuel sc idx)
        let old := (← getPropertyAux fuel sc ov k).toNum
        let nxt := old + delta
        setPropertyAux fuel sc ov k (.num nxt)
        return .num (if isPre then nxt else old)
      | _ => return .undef
    | .binary op lhs rhs =>
      if op == "&&" then
        let lv ← evalExprAux fuel sc lhs
        if !lv.isTruthy then return lv else evalExprAux fuel sc rhs
      else if op == "||" then
        let lv ← evalExprAux fuel sc lhs
        if lv.isTruthy then return lv else evalExprAux fuel sc rhs
      else if op == "??" then
        let lv ← evalExprAux fuel sc lhs
        match lv with | .null | .undef => evalExprAux fuel sc rhs | _ => return lv
      else
        applyBinOpAux fuel sc op (← evalExprAux fuel sc lhs) (← evalExprAux fuel sc rhs)
    | .cond test cons alt =>
      if (← evalExprAux fuel sc test).isTruthy then evalExprAux fuel sc cons else evalExprAux fuel sc alt
    | .seq exprs =>
      let mut last := JsVal.undef
      for ex in exprs do last ← evalExprAux fuel sc ex
      return last
    | .member obj prop _ =>
      let ov ← evalExprAux fuel sc obj
      match ov with | .null | .undef => return .undef | _ => getPropertyAux fuel sc ov prop
    | .index obj idx _ =>
      let ov ← evalExprAux fuel sc obj
      match ov with
      | .null | .undef => return .undef
      | _ => getPropertyAux fuel sc ov (← sc.toJsString (← evalExprAux fuel sc idx))
    | .call callee args _ =>
      let (thisVal, fnVal) ← match callee with
        | .member obj prop _ =>
          let ov ← evalExprAux fuel sc obj
          match ov with | .null | .undef => pure (JsVal.undef, JsVal.undef) | _ => pure (ov, ← getPropertyAux fuel sc ov prop)
        | .index obj idx _ =>
          let ov ← evalExprAux fuel sc obj
          match ov with
          | .null | .undef => pure (JsVal.undef, JsVal.undef)
          | _ =>
            let k ← sc.toJsString (← evalExprAux fuel sc idx)
            pure (ov, ← getPropertyAux fuel sc ov k)
        | _ => pure (JsVal.undef, ← evalExprAux fuel sc callee)
      match fnVal with
      | .null | .undef => return .undef
      | _ => callJsValAux fuel sc fnVal thisVal (← evalArgsListAux fuel sc args)
    | .newExpr callee args =>
      callJsValAux fuel sc (← evalExprAux fuel sc callee) .undef (← evalArgsListAux fuel sc args)
    | .assign op lhs rhs =>
      let computeNew (old : JsVal) : IO JsVal := do
        if op == "=" then evalExprAux fuel sc rhs
        else if op == "||=" then if old.isTruthy then return old else evalExprAux fuel sc rhs
        else if op == "&&=" then if !old.isTruthy then return old else evalExprAux fuel sc rhs
        else if op == "??=" then match old with | .null | .undef => evalExprAux fuel sc rhs | _ => return old
        else applyBinOpAux fuel sc (strDropEnd op 1) old (← evalExprAux fuel sc rhs)
      match lhs with
      | .ident nm =>
        let nv ← computeNew ((← sc.lookup? nm).getD .undef)
        sc.assign nm nv; return nv
      | .member obj prop _ =>
        let ov ← evalExprAux fuel sc obj
        let nv ← computeNew (← getPropertyAux fuel sc ov prop)
        setPropertyAux fuel sc ov prop nv; return nv
      | .index obj idx _ =>
        let ov ← evalExprAux fuel sc obj
        let k ← sc.toJsString (← evalExprAux fuel sc idx)
        let nv ← computeNew (← getPropertyAux fuel sc ov k)
        setPropertyAux fuel sc ov k nv; return nv
      | _ => evalExprAux fuel sc rhs
    | .funcExpr nm params body _ raw =>
      sc.mkClosure { name := nm, params := params, body := .inr body, scopeId := sc.scopeId, rawSource := raw }
    | .arrowExpr params body _ raw =>
      sc.mkClosure { name := none, params := params, body := body, scopeId := sc.scopeId, rawSource := raw }
    | .awaitExpr arg => evalExprAux fuel sc arg
    | .rawJs raw =>
      sc.mkClosure { name := none, params := #[], body := .inr #[], scopeId := sc.scopeId, rawSource := raw }

def bindLValueAux (fuel : Nat) (sc : JsScope) (lv : JsLValue) (val : JsVal) (isDecl : Bool) : IO Unit := do
  match fuel with
  | 0 => throw (IO.userError "JS evaluation recursion limit exceeded in bindLValue")
  | fuel + 1 =>
    let setter (k : String) (v : JsVal) : IO Unit :=
      if isDecl then sc.define k v else sc.assign k v
    match lv with
    | .ident nm => setter nm val
    | .arrayPat names =>
      let items : Array JsVal ← match val with
        | .arr id => sc.getArr id
        | .set id => sc.getSet id
        | _ => pure #[]
      for i in [:names.size] do
        if let some (nmOpt, isRest, defOpt) := names[i]? then
          if let some nm := nmOpt then
            if isRest then setter nm (← sc.mkArr (items.extract i items.size))
            else
              let v := items.getD i .undef
              let v' ← match v, defOpt with
                | .undef, some d => evalExprAux fuel sc d
                | _, _ => pure v
              setter nm v'
    | .objectPat props =>
      let mut consumed : Array String := #[]
      for (k, localNm, isRest, defOpt) in props do
        if isRest then
          let restObj ← sc.mkObj #[]
          if let .obj oid := val then
            for (ok, ov) in (← sc.getObjPairs oid) do
              if !consumed.contains ok then
                sc.objSet restObj ok ov
          setter localNm restObj
        else
          consumed := consumed.push k
          let v ← getPropertyAux fuel sc val k
          let v' ← match v, defOpt with
            | .undef, some d => evalExprAux fuel sc d
            | _, _ => pure v
          setter localNm v'

def evalStmtsAux (fuel : Nat) (sc : JsScope) (stmts : Array JsStmt) : IO JsFlow := do
  match fuel with
  | 0 => throw (IO.userError "JS evaluation recursion limit exceeded in evalStmts")
  | fuel + 1 =>
    for s in stmts do
      if let .funcDecl nm params body _ raw := s then
        let cv ← sc.mkClosure { name := some nm, params := params, body := .inr body, scopeId := sc.scopeId, rawSource := raw }
        sc.define nm cv
    let mut last := JsVal.undef
    for s in stmts do
      match ← evalStmtAux fuel sc s with
      | .normal v => last := v
      | flow => return flow
    return .normal last

def evalStmtAux (fuel : Nat) (sc : JsScope) (s : JsStmt) : IO JsFlow := do
  match fuel with
  | 0 => throw (IO.userError "JS evaluation recursion limit exceeded in evalStmt")
  | fuel + 1 =>
    match s with
    | .empty => return .normal .undef
    | .exprStmt e => return .normal (← evalExprAux fuel sc e)
    | .block stmts => evalStmtsAux fuel (← sc.mkChild) stmts
    | .varDecl _ decls =>
      for (lv, initOpt) in decls do
        let val ← match initOpt with | some e => evalExprAux fuel sc e | none => pure .undef
        bindLValueAux fuel sc lv val true
      return .normal .undef
    | .funcDecl nm params body _ raw =>
      let cv ← sc.mkClosure { name := some nm, params := params, body := .inr body, scopeId := sc.scopeId, rawSource := raw }
      sc.define nm cv
      return .normal .undef
    | .«if» test cons altOpt =>
      if (← evalExprAux fuel sc test).isTruthy then evalStmtAux fuel sc cons
      else match altOpt with | some alt => evalStmtAux fuel sc alt | none => return .normal .undef
    | .«while» test body =>
      let mut loopFuel : Nat := 1000000
      let mut broke := false
      while loopFuel > 0 do
        if !(← evalExprAux fuel sc test).isTruthy then broke := true; break
        loopFuel := loopFuel - 1
        match ← evalStmtAux fuel sc body with
        | .normal _ | .cont _ => pure ()
        | .brk _ => broke := true; break
        | other => return other
      if !broke && loopFuel == 0 then
        throw (IO.userError "InternalError: JS while-loop iteration limit exceeded")
      return .normal .undef
    | .doWhile body test =>
      let mut loopFuel : Nat := 1000000
      let mut broke := false
      while loopFuel > 0 do
        loopFuel := loopFuel - 1
        match ← evalStmtAux fuel sc body with
        | .normal _ | .cont _ => pure ()
        | .brk _ => broke := true; break
        | other => return other
        if !(← evalExprAux fuel sc test).isTruthy then broke := true; break
      if !broke && loopFuel == 0 then
        throw (IO.userError "InternalError: JS do-while loop iteration limit exceeded")
      return .normal .undef
    | .forLoop initOpt testOpt updOpt body =>
      let loopEnv ← sc.mkChild
      match initOpt with
      | some (.inl initS) => let _ ← evalStmtAux fuel loopEnv initS
      | some (.inr initE) => let _ ← evalExprAux fuel loopEnv initE
      | none => pure ()
      let mut loopFuel : Nat := 1000000
      let mut broke := false
      while loopFuel > 0 do
        let ok ← match testOpt with
          | some te => pure (← evalExprAux fuel loopEnv te).isTruthy
          | none => pure true
        if !ok then broke := true; break
        loopFuel := loopFuel - 1
        match ← evalStmtAux fuel loopEnv body with
        | .normal _ | .cont _ => pure ()
        | .brk _ => broke := true; break
        | other => return other
        if let some ue := updOpt then let _ ← evalExprAux fuel loopEnv ue
      if !broke && loopFuel == 0 then
        throw (IO.userError "InternalError: JS for-loop iteration limit exceeded")
      return .normal .undef
    | .forIn kindOpt lv objExpr body =>
      let ov ← evalExprAux fuel sc objExpr
      let keys : Array String ← match ov with
        | .obj id => pure ((← sc.getObjPairs id).map (·.1))
        | .arr id => pure ((Array.range (← sc.getArr id).size).map toString)
        | _ => pure #[]
      for k in keys do
        let loopEnv ← sc.mkChild
        bindLValueAux fuel loopEnv lv (.str k) kindOpt.isSome
        match ← evalStmtAux fuel loopEnv body with
        | .normal _ | .cont _ => pure ()
        | .brk _ => break
        | other => return other
      return .normal .undef
    | .forOf kindOpt lv iterExpr body =>
      let iv ← evalExprAux fuel sc iterExpr
      let elems : Array JsVal ← match iv with
        | .arr id => sc.getArr id
        | .set id => sc.getSet id
        | .map id => do
          let mut out : Array JsVal := #[]
          for (k, v) in (← sc.getMap id) do out := out.push (← sc.mkArr #[k, v])
          pure out
        | .str s => pure (s.toList.toArray.map fun c => .str (String.singleton c))
        | _ => pure #[]
      for el in elems do
        let loopEnv ← sc.mkChild
        bindLValueAux fuel loopEnv lv el kindOpt.isSome
        match ← evalStmtAux fuel loopEnv body with
        | .normal _ | .cont _ => pure ()
        | .brk _ => break
        | other => return other
      return .normal .undef
    | .«return» argOpt =>
      return .ret (← match argOpt with | some e => evalExprAux fuel sc e | none => pure .undef)
    | .«break» lbl => return .brk lbl
    | .«continue» lbl => return .cont lbl
    | .«throw» arg => return .thrown (← evalExprAux fuel sc arg)
    | .tryCatch tryB catchVar catchB finallyB =>
      let mut res ← evalStmtsAux fuel sc tryB
      match res with
      | .thrown errVal =>
        if let some cb := catchB then
          let cEnv ← sc.mkChild
          if let some cv := catchVar then cEnv.define cv errVal
          res ← evalStmtsAux fuel cEnv cb
      | _ => pure ()
      if let some fb := finallyB then let _ ← evalStmtsAux fuel sc fb
      return res
    | .«switch» disc cases =>
      let dv ← evalExprAux fuel sc disc
      let mut matched := false
      for (testOpt, stmts) in cases do
        if !matched then
          match testOpt with
          | some te => if dv == (← evalExprAux fuel sc te) then matched := true
          | none => matched := true
        if matched then
          match ← evalStmtsAux fuel sc stmts with
          | .normal _ => pure ()
          | .brk _ => break
          | other => return other
      return .normal .undef
    | .labeled _ st => evalStmtAux fuel sc st
    | .exportDecl st => evalStmtAux fuel sc st
    | .exportDefault e => return .normal (← evalExprAux fuel sc e)
    | .exportRaw _ => return .normal .undef
    | .classDecl nm raw =>
      let v ← sc.mkClosure { name := some nm, params := #[], body := .inr #[], scopeId := sc.scopeId, rawSource := raw }
      if !nm.isEmpty then sc.define nm v
      return .normal .undef
    | .importDecl _ => return .normal .undef

end

def callJsVal (sc : JsScope) (callee : JsVal) (thisVal : JsVal) (args : Array JsVal) : IO JsVal :=
  callJsValAux defaultEvalFuel sc callee thisVal args

def getProperty (sc : JsScope) (obj : JsVal) (key : String) : IO JsVal :=
  getPropertyAux defaultEvalFuel sc obj key

def setProperty (sc : JsScope) (obj : JsVal) (key : String) (val : JsVal) : IO Unit :=
  setPropertyAux defaultEvalFuel sc obj key val

def applyBinOp (sc : JsScope) (op : String) (lv rv : JsVal) : IO JsVal :=
  applyBinOpAux defaultEvalFuel sc op lv rv

def evalArgsList (sc : JsScope) (args : Array (Bool × JsExpr)) : IO (Array JsVal) :=
  evalArgsListAux defaultEvalFuel sc args

def evalExpr (sc : JsScope) (e : JsExpr) : IO JsVal :=
  evalExprAux defaultEvalFuel sc e

def bindLValue (sc : JsScope) (lv : JsLValue) (val : JsVal) (isDecl : Bool) : IO Unit :=
  bindLValueAux defaultEvalFuel sc lv val isDecl

def evalStmts (sc : JsScope) (stmts : Array JsStmt) : IO JsFlow :=
  evalStmtsAux defaultEvalFuel sc stmts

def evalStmt (sc : JsScope) (s : JsStmt) : IO JsFlow :=
  evalStmtAux defaultEvalFuel sc s

/-- Install standard JavaScript globals into `sc`. -/
def installStdJsBuiltins (sc : JsScope) : IO Unit := do
  -- Object
  let objNs ← sc.mkObj #[
    ("keys", ← sc.mkNative "keys" fun env _ args => do
      match args.getD 0 .undef with
      | .obj id => env.mkArr ((← env.getObjPairs id).map fun p => .str p.1)
      | _ => env.mkArr #[]),
    ("values", ← sc.mkNative "values" fun env _ args => do
      match args.getD 0 .undef with
      | .obj id =>
        let mut out : Array JsVal := #[]
        for (k, v) in (← env.getObjPairs id) do
          match ← env.objGetGetter? id k with
          | some gfn => out := out.push (← callJsVal env gfn (.obj id) #[])
          | none => out := out.push v
        env.mkArr out
      | _ => env.mkArr #[]),
    ("entries", ← sc.mkNative "entries" fun env _ args => do
      match args.getD 0 .undef with
      | .obj id =>
        let mut out : Array JsVal := #[]
        for (k, v) in (← env.getObjPairs id) do
          let effV ← match ← env.objGetGetter? id k with
            | some gfn => callJsVal env gfn (.obj id) #[]
            | none => pure v
          out := out.push (← env.mkArr #[.str k, effV])
        env.mkArr out
      | _ => env.mkArr #[]),
    ("assign", ← sc.mkNative "assign" fun env _ args => do
      let tgt := args.getD 0 (← env.mkObj #[])
      for i in [1:args.size] do
        if let some (.obj sid) := args[i]? then
          for (k, v) in (← env.getObjPairs sid) do
            match ← env.objGetGetter? sid k with
            | some gfn =>
              let gv ← callJsVal env gfn (.obj sid) #[]
              env.objSet tgt k gv
            | none => env.objSet tgt k v
      return tgt),
    ("defineProperty", ← sc.mkNative "defineProperty" fun env _ args => do
      let tgt := args.getD 0 .undef
      let propKey ← env.toJsString (args.getD 1 .undef)
      let desc := args.getD 2 .undef
      if let .obj _ := desc then
        if ← env.objHas desc "get" then
          let gfn ← env.objGet desc "get"
          env.objDefineGetter tgt propKey gfn
        if ← env.objHas desc "set" then
          let sfn ← env.objGet desc "set"
          env.objDefineSetter tgt propKey sfn
        if ← env.objHas desc "value" then
          let v ← env.objGet desc "value"
          env.objSet tgt propKey v
      return tgt),
    ("fromEntries", ← sc.mkNative "fromEntries" fun env _ args => do
      let obj ← env.mkObj #[]
      if let .arr id := args.getD 0 .undef then
        for item in (← env.getArr id) do
          if let .arr pid := item then
            let ps ← env.getArr pid
            if let (some k0, some v0) := (ps[0]?, ps[1]?) then
              env.objSet obj (← env.toJsString k0) v0
      return obj),
    ("hasOwn", ← sc.mkNative "hasOwn" fun env _ args => do
      return .bool (← env.objHas (args.getD 0 .undef) (← env.toJsString (args.getD 1 .undef))))
  ]
  sc.define "Object" objNs

  -- Array
  let arrNs ← sc.mkObj #[
    ("isArray", ← sc.mkNative "isArray" fun _ _ args => do
      match args.getD 0 .undef with | .arr _ => return .bool true | _ => return .bool false),
    ("from", ← sc.mkNative "from" fun env _ args => do
      let items : Array JsVal ← match args.getD 0 .undef with
        | .arr id => env.getArr id
        | .set id => env.getSet id
        | .str s => pure (s.toList.toArray.map fun c => .str (String.singleton c))
        | _ => pure #[]
      if let some mapFn := args[1]? then
        let mut out : Array JsVal := Array.mkEmpty items.size
        for i in [:items.size] do
          out := out.push (← callJsVal env mapFn .undef #[items.getD i .undef, .num (Float.ofNat i)])
        env.mkArr out
      else env.mkArr items)
  ]
  sc.define "Array" arrNs

  -- Math
  let mathNs ← sc.mkObj #[
    ("floor", ← sc.mkNative "floor" fun _ _ a => return .num (Float.floor (a.getD 0 (.num 0)).toNum)),
    ("ceil", ← sc.mkNative "ceil" fun _ _ a => return .num (Float.ceil (a.getD 0 (.num 0)).toNum)),
    ("round", ← sc.mkNative "round" fun _ _ a => return .num (Float.round (a.getD 0 (.num 0)).toNum)),
    ("abs", ← sc.mkNative "abs" fun _ _ a => return .num (Float.abs (a.getD 0 (.num 0)).toNum)),
    ("min", ← sc.mkNative "min" fun _ _ args => do
      match args[0]? with
      | none => return .num (1.0 / 0.0)
      | some a0 =>
        let mut m := a0.toNum
        for i in [1:args.size] do m := min m (args.getD i (.num 0)).toNum
        return .num m),
    ("max", ← sc.mkNative "max" fun _ _ args => do
      match args[0]? with
      | none => return .num (-1.0 / 0.0)
      | some a0 =>
        let mut m := a0.toNum
        for i in [1:args.size] do m := max m (args.getD i (.num 0)).toNum
        return .num m),
    ("pow", ← sc.mkNative "pow" fun _ _ a => return .num ((a.getD 0 (.num 0)).toNum ^ (a.getD 1 (.num 0)).toNum)),
    ("log2", ← sc.mkNative "log2" fun _ _ a => return .num (Float.log2 (a.getD 0 (.num 1)).toNum)),
    ("PI", .num 3.141592653589793)
  ]
  sc.define "Math" mathNs

  -- JSON
  let jsonNs ← sc.mkObj #[
    ("stringify", ← sc.mkNative "stringify" fun env _ args => do
      return .str (← env.jsValToJson (args.getD 0 .null)).compress),
    ("parse", ← sc.mkNative "parse" fun env _ args => do
      let s ← env.toJsString (args.getD 0 (.str "null"))
      match Lean.Json.parse s with
      | .ok j => env.jsonToJsVal j
      | .error e => throw (IO.userError s!"JSON.parse error: {e}"))
  ]
  sc.define "JSON" jsonNs

  -- Constructors & global functions
  let _ ← sc.defineNative "Set" fun env _ args => do
    match (args[0]? : Option JsVal) with
    | some (.arr id) =>
      let mut uniq : Array JsVal := #[]
      for x in (← env.getArr id) do
        if !uniq.any (· == x) then uniq := uniq.push x
      env.mkSet uniq
    | some (.set id) => env.mkSet (← env.getSet id)
    | _ => env.mkSet #[]
  let _ ← sc.defineNative "Map" fun env _ _ => env.mkMap #[]
  let _ ← sc.defineNative "Number" fun _ _ args => return .num (args.getD 0 (.num 0)).toNum
  let _ ← sc.defineNative "String" fun env _ args => return .str (← env.toJsString (args.getD 0 (.str "")))
  let _ ← sc.defineNative "Boolean" fun _ _ args => return .bool (args.getD 0 .undef).isTruthy
  let _ ← sc.defineNative "RegExp" fun env _ args => do
    return .regex (← env.toJsString (args.getD 0 (.str ""))) (← env.toJsString (args.getD 1 (.str "")))
  let _ ← sc.defineNative "Error" fun env _ args => do
    env.mkObj #[("message", .str (← env.toJsString (args.getD 0 (.str "")))), ("name", .str "Error")]
  let _ ← sc.defineNative "Function" fun env _ args => do
    if args.isEmpty then
      return ← env.mkClosure {
        name := some "anonymous", params := #[], body := .inr #[], scopeId := env.scopeId
        rawSource := "function anonymous() {\n\n}"
      }
    let body ← env.toJsString (args.getD (args.size - 1) (.str ""))
    let mut paramNames : Array String := #[]
    for i in [:args.size - 1] do
      match args.getD i (.str "") with
      | .arr aid =>
        for x in (← env.getArr aid) do
          let s ← env.toJsString x
          for p in s.splitOn "," do
            let t := strTrim p
            if !t.isEmpty then paramNames := paramNames.push t
      | other =>
        let s ← env.toJsString other
        for p in s.splitOn "," do
          let t := strTrim p
          if !t.isEmpty then paramNames := paramNames.push t
    let rawSrc := s!"function anonymous({", ".intercalate paramNames.toList}) \{\n{body}\n}"
    let parsedBody : Array JsStmt := match parseJsProgram body with | .ok prog => prog.stmts | .error _ => #[]
    env.mkClosure {
      name := some "anonymous"
      params := paramNames.map fun p => (p, false, none)
      body := .inr parsedBody
      scopeId := env.scopeId
      rawSource := rawSrc
    }
  let _ ← sc.defineNative "eval" fun env _ args => do
    match (args[0]? : Option JsVal) with
    | some (.str code) =>
      match parseJsExpr code with
      | .ok e => evalExpr env e
      | .error _ =>
        match parseJsProgram code with
        | .ok prog =>
          let mut lastVal := JsVal.undef
          for st in prog.stmts do
            match st with
            | .exprStmt e => lastVal ← evalExpr env e
            | _ => let _ ← evalStmt env st
          return lastVal
        | .error _ => return .undef
    | some v => return v
    | none => return .undef
  let _ ← sc.defineNative "parseInt" fun env _ args => do
    let s ← env.toJsString (args.getD 0 (.str ""))
    let rad := match args[1]? with
      | some .undef | none => none
      | some v => let i := v.toIntVal; if i >= 2 && i <= 36 then some i.toNat else none
    return .num (jsParseInt s rad)
  let _ ← sc.defineNative "parseFloat" fun env _ args => do
    return .num ((parseFloat? (← env.toJsString (args.getD 0 (.str "")))).getD (0.0 / 0.0))
  let _ ← sc.defineNative "isNaN" fun _ _ args => return .bool (args.getD 0 .undef).toNum.isNaN
  let _ ← sc.defineNative "isFinite" fun _ _ args =>
    let f := (args.getD 0 .undef).toNum; return .bool (!f.isNaN && !f.isInf)
  sc.define "NaN" (.num (0.0 / 0.0))
  sc.define "Infinity" (.num (1.0 / 0.0))
  sc.define "undefined" .undef

  let consoleNs ← sc.mkObj #[
    ("log", ← sc.mkNative "log" fun env _ args => do
      let mut parts : Array String := #[]
      for a in args do parts := parts.push (← env.toJsString a)
      IO.eprintln (" ".intercalate parts.toList); return .undef),
    ("error", ← sc.mkNative "error" fun env _ args => do
      let mut parts : Array String := #[]
      for a in args do parts := parts.push (← env.toJsString a)
      IO.eprintln (" ".intercalate parts.toList); return .undef)
  ]
  sc.define "console" consoleNs
  let globalObj ← sc.mkObj #[]
  if let .obj gid := globalObj then
    sc.heapRef.modify fun h => { h with globalObjId := some gid }
  sc.define "globalThis" globalObj
  sc.define "global" globalObj

/-- Evaluate a JavaScript expression string inside `sc`. -/
def evalJsExprStr (sc : JsScope) (code : String) : IO JsVal := do
  let t := strTrim code
  let startsStmt :=
    t.startsWith "function " || t.startsWith "var " || t.startsWith "let " || t.startsWith "const " ||
    t.startsWith "if " || t.startsWith "if(" || t.startsWith "for " || t.startsWith "for(" ||
    t.startsWith "while " || t.startsWith "while("
  if startsStmt then
    match parseJsProgram code with
    | .ok prog =>
      match ← evalStmts sc prog.stmts with
      | .normal v | .ret v => return v
      | .thrown v => throw (IO.userError s!"JS macro throw: {← sc.toJsString v}")
      | _ => return .undef
    | .error _ => pure ()
  match parseJsExpr code with
  | .ok expr => evalExpr sc expr
  | .error _ =>
    match parseJsProgram code with
    | .ok prog =>
      match ← evalStmts sc prog.stmts with
      | .normal v | .ret v => return v
      | .thrown v => throw (IO.userError s!"JS macro throw: {← sc.toJsString v}")
      | _ => return .undef
    | .error err =>
      throw (IO.userError s!"JS parse error in '{(code.take 80).toString}': {err}")

/-- Evaluate a full JavaScript source file inside `sc`. -/
def evalJsProgramStr (sc : JsScope) (code : String) (filename : String := "<eval>") : IO JsVal := do
  match parseJsProgram code with
  | .ok prog =>
    match ← evalStmts sc prog.stmts with
    | .normal v | .ret v => return v
    | .thrown v => throw (IO.userError s!"JS runtime error in {filename}: {← sc.toJsString v}")
    | _ => return .undef
  | .error err =>
    throw (IO.userError s!"JS parse error in {filename}: {err}")

end LeanEmscripten.Js
