import FormalProof4FHE.TFHE.PBSGateCheck
import FormalProof4FHE.TFHE.PBSNormalCheck
import FormalProof4FHE.TFHE.PBSLUT
import FormalProof4FHE.TFHE.PBSMassCheck
import FormalProof4FHE.TFHE.PBSSearch
import FormalProof4FHE.TFHE.PBSRootCheck

open FormalProof4FHE.TFHE.PBSCheck
open Tail.Search

private def parseProfile : String → Option Params
  | "tfhepp" => some tfhepp
  | "python128" => some python128
  | "tfhepp-full" => some { tfhepp with subset := false }
  | _ => none

private def parseGate : String → Option Tail.Words.Gate
  | "nand" => some .nand
  | "nor" => some .nor
  | "and" => some .andGate
  | "or" => some .orGate
  | "xor" => some .xorGate
  | "xnor" => some .xnor
  | "andny" => some .andNY
  | "andyn" => some .andYN
  | "orny" => some .orNY
  | "oryn" => some .orYN
  | _ => none

private inductive Mode where
  | mse
  | normal (opts : Normal.Options)
  | tail (fftUnits : Nat)
  | means (fftUnits : Nat) (caps : Tail.MeanCaps)

private inductive Table where
  | halves (a b : Bool)
  | packed (data : Nat)

private def Table.lut : Table → Tail.Words.LUT
  | .halves a b => Tail.Words.halves a b
  | .packed data => Tail.Words.packed data

private def Table.source : Table → String
  | .halves a b => s!"halves {a} {b}"
  | .packed data => s!"packed {data}"

private structure Program where
  table : Table
  center : Int
  expected : Bool

private def parseProgram (digits center expected : String) : Option Program := do
  let xs := digits.toList
  guard (xs.all (fun x => x == '0' || x == '1'))
  let table ← match xs with
    | [a,b] => some (Table.halves (a == '1') (b == '1'))
    | _ => do
      guard (xs.length == 1024)
      pure (Table.packed (xs.foldr (fun x n => 2*n + if x == '1' then 1 else 0) 0))
  let c ← center.toInt?
  guard (-(2^31) ≤ c && c < 2^32)
  guard (expected == "0" || expected == "1")
  return ⟨table, c, expected == "1"⟩

private def Program.accepted (x : Program) :=
  Tail.Words.checkWindow x.table.lut x.center x.expected

private structure Components where
  k : Nat
  c : Nat
  transform : Option (Nat × Tail.Conversion) := none

private def convArg : Tail.Conversion → String
  | .unit => ".unit"
  | .nearest => ".nearest"

private def parseBudget (text : String) : Option Budget := do
  if text.startsWith "fft" || text.startsWith "rn" then
    let nearest := text.startsWith "rn"
    let precision ← (text.drop (if nearest then 2 else 3)).toString.toNat?
    guard (0 < precision && precision ≤ 512)
    return .fft precision (if nearest then .nearest else .unit)
  match text.splitOn "," with
  | [total] => return .phase (← total.toNat?)
  | [gen, cmux] => return .components (← gen.toNat?) (← cmux.toNat?)
  | _ => none

private def componentsFor (p : Params) : Budget → Option Components
  | .phase _ => none
  | .components k c => some ⟨k,c,none⟩
  | .fft d v => some ⟨(caps p d v).1,(caps p d v).2,some (d,v)⟩

private structure Request where
  profile : String
  p : Params
  bits : Nat
  mode : Mode
  program : Option Program
  components : Option Components
  search : Option Budget
  gate : Option Tail.Words.Gate
  radius : Option Nat

private def Request.weight (r : Request) : Nat :=
  (r.gate.map Tail.Words.Gate.weight).getD 1

private def Request.goal (r : Request) : Goal :=
  match r.radius with
  | none => .sign
  | some d => .renew r.weight d

private def Request.goalArg (r : Request) : String :=
  match r.radius with
  | none => ".sign"
  | some d => s!"(.renew {r.weight} {d})"

private def parseArgs (args : List String) : Option Request := do
  let (radius, args) ← match args with
    | "--radius" :: text :: rest => do
      let d ← text.toNat?
      guard (8 < d)
      pure (some d, rest)
    | _ => some (none, args)
  let (program, args) ← match args with
    | "--lut" :: digits :: center :: expected :: rest => do
      pure (some (← parseProgram digits center expected), rest)
    | _ => some (none, args)
  let (normal, args) ← match args with
    | "normal" :: rest => do
      let (calls, rest) ← match rest with
        | "--calls" :: n :: xs => do pure (← n.toNat?, xs)
        | _ => some (1, rest)
      let (fft, rest) ← match rest with
        | "--fft-variance" :: n :: d :: xs => do
          let den ← d.toNat?
          guard (0 < den)
          pure (((← n.toNat? : Nat) : Rat) / den, xs)
        | _ => some ((0:Rat), rest)
      let (a, b, rest) ← match rest with
        | "--bias" :: x :: y :: xs => do pure (← x.toNat?, ← y.toNat?, xs)
        | _ => some (0, 0, rest)
      pure (some (Normal.Options.mk calls fft a b), rest)
    | _ => some (none, args)
  let search := args.head? == some "search"
  let (units, caps, args) ← if normal.isSome then some (none, none, args) else match args with
    | ["search", name, bits, proxy, units] =>
      some (some units, none, [name, bits, proxy])
    | "tail" :: name :: bits :: proxy :: units :: rest =>
      some (some units, none, name :: bits :: proxy :: rest)
    | "means" :: name :: bits :: proxy :: units :: low :: high :: rest => do
      let caps := Tail.MeanCaps.mk (← low.toNat?) (← high.toNat?)
      pure (some units, some caps, name :: bits :: proxy :: rest)
    | _ => if program.isSome then none else some (none, none, args)
  guard (radius.isNone || (units.isSome && caps.isNone))
  let profile :: bits :: inputBits :: rest := args | none
  let p ← parseProfile profile
  let b ← bits.toNat?
  guard (0 < b && b ≤ 512)
  let gate := parseGate inputBits
  guard (gate.isNone || (program.isNone && (units.isSome || normal.isSome)))
  let input ← if let some g := gate then some (g.proxy p) else if inputBits = "fresh" then some (p.bkSD^2) else do
    let m ← inputBits.toNat?
    guard (m ≤ 512)
    pure (if m = 0 then 0 else 1/2^m)
  let p := { p with inputMSE := input }
  let p ← match rest with
    | [] => some p
    | [t, k, l, g] => do
      let rows ← t.toNat?
      let bits ← k.toNat?
      let levels ← l.toNat?
      let bg ← g.toNat?
      pure { p with ksRows := rows, ksBits := bits, levels := levels, bgBits := bg }
    | _ => none
  guard (valid p)
  if let some o := normal then return ⟨profile, p, b, .normal o, program, none, none, gate, none⟩
  let some text := units | return ⟨profile, p, b, .mse, program, none, none, none, none⟩
  let budget ← parseBudget text
  let u := Tail.Search.units budget p
  let mode := match caps with
    | none => Mode.tail u
    | some l => Mode.means u l
  return ⟨profile, p, b, mode, program, componentsFor p budget, if search then some budget else none, gate, radius⟩

private def selectParams (r : Request) : Option Request := do
  let some b := r.search | return r
  let (ks,br) ← choose r.p r.bits b r.goal
  let p := configure r.p ks br
  return { r with p := p, mode := .tail (units b p), components := componentsFor p b }

private def accepted (r : Request) : Bool :=
  (r.program.all Program.accepted) && match r.mode with
  | .normal o => Normal.check r.p o r.bits (Normal.bounds r.p o r.bits)
  | .mse => check r.p (1/2^r.bits)
  | .tail u => r.goal.check r.p r.bits u
  | .means u c => Tail.checkMeans r.p r.bits u c

/-- Any passing output has fewer than 2^29 phase units per update.
Search for the maximum, then let the kernel check this cap and its successor. -/
private def backendLimit (p : Params) (bits : Nat) (goal : Goal) : Nat :=
  (List.range 29).reverse.foldl (fun limit shift =>
    let u := limit + 2^shift
    if Tail.fits bits (goal.output (Tail.outputRadius p u)) (Tail.outputProxy p) then u else limit) 0

private def inputExponent (v : Rat) : Nat :=
  ((v.den - 1) / v.num.toNat).log2 + 1

private def variablesText :=
  "\nvariable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]\n" ++
  "  {μ : Measure Ω} [IsProbabilityMeasure μ]\n"

private def searchProof (r : Request) : String := Id.run do
  let some b := r.search | return ""
  let p := r.p
  let arg := match b with
    | .phase u => s!".phase {u}"
    | .components k c => s!".components {k} {c}"
    | .fft d v => s!".fft {d} {convArg v}"
  let pair := s!"(({p.ksRows},{p.ksBits}),({p.levels},{p.bgBits}))"
  return "\nopen Tail.Search\n" ++
    s!"def backendBudget : Budget := {arg}\n" ++
    s!"theorem charged : units backendBudget candidate = {units b p} := by decide +kernel\n" ++
    s!"theorem selected : Tail.Search.choose candidate {r.bits} backendBudget {r.goalArg} = some {pair} := by\n" ++
    "  decide +kernel\n" ++
    s!"theorem tablePayload : keyBytes candidate = ({(keyBytes p).1}, {(keyBytes p).2}) := by decide +kernel\n" ++
    "\ntheorem minimumKeys (ks br : Shape)\n" ++
    s!"    (h : Goal.check {r.goalArg} (configure candidate ks br) {r.bits}\n" ++
    "      (units backendBudget (configure candidate ks br)) = true) :\n" ++
    "    (keyBytes candidate).1 ≤ (keyBytes (configure candidate ks br)).1 ∧\n" ++
    "    (keyBytes candidate).2 ≤ (keyBytes (configure candidate ks br)).2 :=\n" ++
    "  smallest (by decide +kernel) (by decide +kernel) selected ks br h\n"

/-- The three kinds of Boolean query share the same proof, with different
inputs, table windows and expected bits. -/
private structure Query where
  args : String
  center : String
  lut : String
  result : String
  window : String

private def query (r : Request) : Query :=
  if r.gate.isSome then
    ⟨" (a b : Bool)", "(gate.center a b)", "positive", "(gate.truth a b)", "(gate.window a b)"⟩
  else if r.program.isSome then
    ⟨"", "center", "lut", "expected", "correctWindow"⟩
  else
    ⟨" (bit : Bool)", "(encodeWord bit)", "positive", "bit", "(refreshWindow bit)"⟩

private def programProof (x : Program) (full : Bool) : String := Id.run do
  let data := "\nopen Tail.Words\n" ++ s!"def lut : LUT := {x.table.source}\n" ++
      s!"def center : Int := {x.center}\n" ++ s!"def expected : Bool := {x.expected}\n" ++
      "theorem acceptedWindow : checkWindow lut center expected = true := by decide +kernel\n"
  if !full then return data
  return data ++ "theorem correctWindow : Window lut center expected :=\n" ++
      "  (checkWindow_iff _ _ _).mp acceptedWindow\n"

private def queryProof (r : Request) (full : Bool) : String := Id.run do
  let header := "\nopen Tail.Words\n"
  if let some g := r.gate then
    return header ++ s!"def gate : Gate := {reprStr g}\n" ++
      "theorem inputProxy : candidate.inputMSE = gate.proxy candidate := by decide +kernel\n" ++
      "theorem gateWindows (a b : Bool) :\n" ++
      "    checkWindow positive (gate.center a b) (gate.truth a b) = true := by\n" ++
      "  revert a b\n  decide +kernel\n"
  if let some x := r.program then return programProof x full
  return if full then header else ""

private def incoming (r : Request) : String :=
  if r.gate.isSome then
    "noncomputable def incoming : InputLaw candidate := gate.inputLaw candidate inputProxy\n"
  else if r.p.inputMSE == r.p.bkSD^2 then
    "theorem freshProxy : candidate.inputMSE = candidate.bkSD^2 := by decide +kernel\n" ++
    "noncomputable def incoming : InputLaw candidate := .fresh candidate freshProxy\n"
  else
    "noncomputable def incoming : InputLaw candidate := .normal candidate (by decide +kernel)\n"

private def experiment (r : Request) : String :=
  if r.gate.isSome then "lawWith candidate (gate.distribution candidate)"
  else if r.p.inputMSE == r.p.bkSD^2 then "idealLaw candidate"
  else "lawWith candidate incoming.measure"

private def outcome (r : Request) (run : String) (law : String) : String :=
  let q := query r
  s!"    ({law}).real " ++ "{x | " ++ s!"{run} {q.center} (words x) {q.lut} ≠ {q.result}" ++
    "} ≤ " ++ s!"1 / 2^{r.bits} :=\n"

/-- A mean-based result keeps its forecast obligations, including for the
specific numerical library to which the theorem is applied. -/
private def forecasts (r : Request) (f hu : String)
    (input := "incoming") (rows := "") (binder := "") : String :=
  match r.mode with
  | .means _ c =>
    let q := query r
    s!"\n    (l : {binder}Forecasts s {f} {q.center} {q.lut} {input} admissible {hu} ⟨{c.low},{c.high}⟩{rows})"
  | _ => ""

private def application (r : Request) (u : Nat) : String :=
  let q := query r
  let numerical := s!"(f : Backend candidate) (hu : Bounded s f {u})"
  let assumptions := forecasts r "f" "hu"
  let basic := "\ntheorem admissible : valid candidate = true := by decide +kernel\n" ++ incoming r
  if !assumptions.isEmpty then
    basic ++ s!"\ntheorem conditionalFailureBound (s : Setup candidate){q.args}\n" ++
      s!"    {numerical}{assumptions} :\n" ++ outcome r "s.evaluate f" (experiment r) ++
      s!"  inputMeanLookup accepted admissible incoming s f hu {q.window} l\n"
  else
    basic ++ s!"\ntheorem inputFailureBound (v : InputLaw candidate) (s : Setup candidate){q.args}\n" ++
      s!"    {numerical} :\n" ++ outcome r "s.evaluate f" "lawWith candidate v.measure" ++
      s!"  inputLookup accepted v s f hu {q.window}\n" ++
      s!"\ntheorem idealFailureBound (s : Setup candidate){q.args}\n" ++
      s!"    {numerical} :\n" ++ outcome r "s.evaluate f" (experiment r) ++
      s!"  inputLookup accepted incoming s f hu {q.window}\n" ++
      s!"\ntheorem exactFailureBound (s : Setup candidate){q.args} :\n" ++
      outcome r "s.evaluate 0" (experiment r) ++
      s!"  inputLookup accepted incoming s 0 (exactBounded s {u}) {q.window}\n"

private def componentProof (r : Request) (full : Bool) : String := Id.run do
  let some ⟨k,c,_⟩ := r.components | return ""
  let u := Tail.componentBudget r.p k c
  let checked :=
    s!"\ntheorem componentUnits : Tail.componentBudget candidate {k} {c} = {u} := by decide +kernel\n"
  if !full then return checked
  let q := query r
  let bound := forecasts r "n.backend" "(n.bounded s componentUnits.le)"
  let call := if bound.isEmpty then s!"n.withInput accepted incoming s componentUnits.le {q.window}"
    else s!"n.withMeans accepted admissible incoming s componentUnits.le {q.window} l"
  return checked ++ "theorem verifiedBackend (s : Setup candidate)\n" ++
    s!"    (n : Numerical candidate {k} {c}) :\n" ++
    s!"    Bounded s n.backend {u} := n.bounded s componentUnits.le\n" ++
    s!"\ntheorem numericFailureBound (s : Setup candidate){q.args}\n" ++
    s!"    (n : Numerical candidate {k} {c}){bound} :\n" ++
    outcome r "n.execute s" (experiment r) ++ "  " ++ call ++ "\n"

open Tail.Words.Fourier.Stockham.Roots

private def parsePoint (s : String) : Option Point := do
  let [a,b] := s.splitOn " " | none
  let re ← a.toInt?
  let im ← b.toInt?
  return ⟨re,im⟩

private def readTable : IO (Option (List Point)) := do
  let text ← (← IO.getStdin).readToEnd
  let lines := text.trimAscii.toString.splitOn "\n"
  if lines.length != 2048 then return none
  return lines.mapM parsePoint

private def tableProof (table : List Point) : String :=
  let rows := table.map fun p => s!"  ⟨{p.re},{p.im}⟩"
  "\nopen Tail.Words.Fourier.Stockham.Roots\n" ++
    "\nset_option maxRecDepth 12000 in\ndef entries : List Point := [\n" ++
    String.intercalate ",\n" rows ++ "\n]\n" ++
    "\ntheorem tableChecked : checkTable entries = true := by decide +kernel\n" ++
    "noncomputable def coefficients : Stockham.Twiddles := verified entries tableChecked\n" ++
    "noncomputable def modeledLibrary : Library candidate := coefficients.library candidate\n"

private structure Masses where
  low : List Nat
  high : List Nat

private def parseMasses (s : String) : Option Masses := do
  let [a,b] := s.trimAscii.toString.splitOn "\n" | none
  let weights (line : String) := do
    let tokens := ((line.trimAscii.toString.splitOn " ").filter (!·.isEmpty))
    guard (!tokens.isEmpty)
    tokens.mapM String.toNat?
  return ⟨← weights a, ← weights b⟩

private def Masses.accepted (m : Masses) (p : Params) : Bool :=
  Tail.Mass.check m.low p.lowBits p.keySD (Tail.Mass.depth m.low p.lowBits p.keySD) &&
  Tail.Mass.check m.high 32 p.bkSD (Tail.Mass.depth m.high 32 p.bkSD)

private def massSource (name bits scale : String) (xs : List Nat) : String :=
  let args := s!"{name} {bits} candidate.{scale}"
  s!"\nset_option maxRecDepth {max 12000 (4*xs.length)} in\ndef {name} : List Nat := [\n" ++
    String.intercalate ",\n" (xs.map fun n => s!"  {n}") ++ "\n]\n" ++
    s!"theorem {name}Checked : Tail.Mass.check {args} (Tail.Mass.depth {args}) = true := by\n" ++
    "  decide +kernel\n"

private def massProof (m : Masses) : String :=
  massSource "switchMass" "candidate.lowBits" "keySD" m.low ++
    massSource "ringMass" "32" "bkSD" m.high ++
    "\nnoncomputable def finiteLaws : RowLaws candidate where\n" ++
    "  ks := Tail.Mass.checked switchMass switchMassChecked\n" ++
    "  br := Tail.Mass.checked ringMass ringMassChecked\n"

private def loadMasses (massFile : Option String) (p : Params) : IO (Except UInt32 (Option Masses)) := do
  if let some path := massFile then
    let text ← try IO.FS.readFile path catch _ =>
      IO.eprintln s!"Could not read mass file {path}."
      return .error 2
    let some m := parseMasses text | do
      IO.eprintln "Expected two lines of space-separated nonnegative integer weights."
      return .error 2
    unless m.accepted p do
      IO.eprintln "The finite error laws failed the even moment check."
      IO.eprintln "REJECT"
      return .error 1
    return .ok (some m)
  return .ok none

private def momentProof (arg t : String) : String :=
  let common := "    (setup : A → Setup candidate) (lut : LUT) (center : ℤ) (bit : Bool)\n" ++
    "    (hw : checkWindow lut center bit = true) (hm : MaskLaw μ (setup ∘ seed))\n"
  let result := "    μ.real {ω | Native.execute (" ++ t ++ ".library candidate) (setup (seed ω)) center\n" ++
    "      (values (src.draw ω)) lut ≠ bit} ≤ 1 / 2^40 :=\n"
  let statement := fun name => "theorem " ++ name ++ arg ++ " (rows : RowLaws candidate)\n" ++
    "    (src : WordSource μ rows.br.measure rows) (seed : Ω → A)\n"
  "\nvariable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]\n" ++
    "  [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]\n" ++
    statement "failureBound" ++
    "    (hs : AEMeasurable seed μ) (hi : IndepFun seed src.draw μ)\n" ++ common ++
    "    (l : Moments μ (Tail.Projected.projection (fun ω =>\n" ++
    s!"      path (backend {t}) (bounded {t}) center lut (setup (seed ω)) (values (src.draw ω))))) :\n" ++
    result ++ s!"  Tail.Projected.stock40 {t} rows src seed hs hi setup hw hm l\n\n" ++
    statement "pairedFailureBound" ++
    "    (hs : Measurable seed) (hd : Measurable src.draw) (hi : IndepFun seed src.draw μ)\n" ++
    common ++ "    (hp : ∀ (i : Tail.Projected.Step) (j k : Fin 1024), i.val ≠ 0 → j ≠ k →\n" ++
    "      ∃ e : Ω ≃ᵐ Ω, MeasurePreserving e μ μ ∧\n" ++
    s!"        ∀ᵐ ω ∂μ, Reflected (runData {t} center lut setup seed src.draw) i j k ω (e ω)) :\n" ++
    result ++ s!"  Tail.Projected.paired40 {t} rows src seed hs hd hi setup hw hm hp\n"

private def primitiveProof (arg t : String) (program : Option Program)
    (masses : Option Masses) : String := Id.run do
  let (params, bit, hw) := if program.isSome then ("", "expected", "acceptedWindow") else
    (" (lut : LUT) (center : ℤ) (bit : Bool)\n    (hw : checkWindow lut center bit = true)", "bit", "hw")
  let run := "Native.execute (" ++ t ++ ".library candidate) "
  let product := fun name rows law =>
    "\ntheorem " ++ name ++ arg ++ " (s : Setup candidate)" ++
      (if rows == "rows" then " (rows : RowLaws candidate)" else "") ++ params ++ " :\n" ++
    "    (" ++ law ++ ").real {d | " ++ run ++ "(instantiate s d.1) center\n" ++
    "      (values d.2) lut ≠ " ++ bit ++ "} ≤ 1 / 2^40 :=\n"
  let checked := fun name rows =>
    product name rows s!"experiment (fresh {rows}) {rows}" ++
    s!"  Tail.Primitive.product40 {t} s (fresh {rows}) {rows} {hw}\n"
  let stock := fun name rows =>
    "\ntheorem " ++ name ++ arg ++ params ++ " :\n" ++
    "    (stockExperiment " ++ rows ++ ").real {d | " ++ run ++ "(sampledSetup d) center\n" ++
    "      (values d.2.2) lut ≠ " ++ bit ++ "} ≤ 1 / 2^40 :=\n" ++
    s!"  Tail.Primitive.stock40 {t} {rows} {hw}\n"
  let result := "\nopen Tail.Primitive\n" ++
    "variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]\n" ++
    "theorem failureBound" ++ arg ++ " (s : Setup candidate) (rows : RowLaws candidate)\n" ++
    "    (src : WordSource μ rows.br.measure rows) (m : MaskSource μ)\n" ++
    "    (hi : IndepFun m.draw src.draw μ)" ++ params ++ " :\n" ++
    "    μ.real {ω | " ++ run ++ "(instantiate s (m.draw ω)) center\n" ++
    "      (values (src.draw ω)) lut ≠ " ++ bit ++ "} ≤ 1 / 2^40 :=\n" ++
    s!"  Tail.Primitive.primitive40 {t} s (fresh rows) rows src m hi {hw}\n" ++
    checked "productFailureBound" "rows" ++
    product "idealFailureBound" "" "idealExperiment" ++
    s!"  Tail.Primitive.ideal40 {t} s {hw}\n" ++
    stock "stockFailureBound" "(.normal candidate)"
  let result := if program.isSome then result else result ++
    "\ntheorem refreshFailureBound" ++ arg ++ " (s : Setup candidate) (b : Bool) :\n" ++
    "    idealExperiment.real {d | " ++ run ++ "(instantiate s d.1) (encodeWord b)\n" ++
    "      (values d.2) positive ≠ b} ≤ 1 / 2^40 :=\n" ++
    s!"  Tail.Primitive.refresh40 {t} s b\n" ++
    "\ntheorem booleanFailureBound" ++ arg ++ " (b : Bool) :\n" ++
    "    (stockExperiment (.normal candidate)).real {d | " ++ run ++ "(sampledSetup d)\n" ++
    "      (encodeWord b) (values d.2.2) positive ≠ b} ≤ 1 / 2^40 :=\n" ++
    s!"  Tail.Primitive.boolean40 {t} b\n"
  let some m := masses | return result
  return result ++ massProof m ++ checked "finiteLawFailureBound" "finiteLaws" ++
    stock "finiteStockFailureBound" "finiteLaws"

private def parameterFields (p : Params) : String :=
  s!"  n := {p.n}\n  lowBits := {p.lowBits}\n  subset := {p.subset}\n" ++
    s!"  ksRows := {p.ksRows}\n  ksBits := {p.ksBits}\n" ++
    s!"  levels := {p.levels}\n  bgBits := {p.bgBits}\n" ++
    s!"  keySD := {p.keySD}\n  bkSD := {p.bkSD}\n  inputMSE := {p.inputMSE}\n"

private def stockHeader (header : String) : String :=
  header ++ "open FormalProof4FHE.TFHE.PBSCheck\nopen Tail.Projected\n" ++
    "def candidate := stock\ndef pinned : Params where\n" ++ parameterFields Tail.Projected.stock ++
    "theorem matchesStock : candidate = pinned := by\n" ++
    "  simp only [candidate, pinned, stock, tfhepp, Params.mk.injEq]\n  decide +kernel\n"

private inductive CircuitSpec where
  | explicit (d inputs : Nat) (joint : Bool) (gates : List (Nat × Nat))
  | chain (adjacent : Bool) (count d : Nat) (joint : Bool)

private def parseCircuit : List String → Option CircuitSpec
  | "stock-chain" :: kind :: count :: args => do
    guard (kind == "self" || kind == "adjacent")
    let g ← count.toNat?
    guard (0 < g && g ≤ 5517)
    let (d, mode) ← match args with
      | [] => some (84, "per-gate")
      | [ds, mode] => ds.toNat?.map (·, mode)
      | _ => none
    guard (42 ≤ d && d ≤ 86 && (mode == "joint" || mode == "per-gate"))
    return .chain (kind == "adjacent") g d (mode == "joint")
  | "stock-circuit" :: d :: mode :: inputs :: gates => do
    let d ← d.toNat?
    let n ← inputs.toNat?
    guard (42 ≤ d && d ≤ 86 && 0 < n && !gates.isEmpty)
    guard (mode == "joint" || mode == "per-gate")
    let mut os := []
    let mut nextWire := n
    for item in gates do
      let [a,b] := item.splitOn "," | none
      let i ← a.toNat?
      let j ← b.toNat?
      guard (i < nextWire && j < nextWire)
      os := (i,j) :: os
      nextWire := nextWire + 1
    return .explicit d n (mode == "joint") os.reverse
  | _ => none

private def circuitProof (p : CircuitSpec) (table : Option (List Point))
    (masses : Option Masses) : String := Id.run do
  let (data, arg, t) := match table with
    | none => ("", " (t : Stockham.Twiddles)", "t")
    | some xs => (tableProof xs, "", "coefficients")
  let (n,d,bound,exponent,setup,event,proof) := match p with
    | .explicit d n joint os =>
      let b := if joint then 1 else os.length
      let code := os.map fun (z : Nat × Nat) => s!"({z.1},{z.2})"
      let setup := "def network : List Op := [" ++ String.intercalate "," code ++ "]\n" ++
        s!"theorem accepted : Fringe.Passed {n} {d} {b} network := ⟨by decide +kernel⟩\n"
      (n,d,b,40,setup,s!"Program.failure bits {t} {d} network",
        s!"Fringe.certified (n := {n-1}) (d := {d}) bits rows {t} {b} network accepted")
    | .chain adjacent g d joint =>
      let n := if adjacent then 2 else 1
      let b := if joint then 1 else g
      let halfLimit := if d ≤ 83 then 5324 else if d == 84 then 5323 else if d == 85 then 5320 else 0
      let e := if joint || g > halfLimit then 40 else 41
      let method := if adjacent then "adjacent" else "self"
      let os := if adjacent then "FourStep.adjacent" else "chain"
      let setup := s!"theorem accepted : Accept.checkChain {d} {g} {b} {e} = true := by decide +kernel\n"
      (n,d,b,e,setup,s!"Tilt.failure bits {t} {d} ({os} {g})",
        s!"Accept.{method} rows {t} (d := {d}) (g := {g}) (B := {b}) (b := {e}) bits accepted")
  let inputs := if n == 1 then "1 input" else s!"{n} inputs"
  let radius := (2^32-1)/d
  let header := stockHeader (match p with
    | .explicit .. => "import FormalProof4FHE.TFHE.PBSFringeRange\n"
    | .chain .. => "import FormalProof4FHE.TFHE.PBSAcceptScope\n")
  let instanceProof := fun name rows =>
    s!"theorem {name}{arg} (bits : Fin {n} → Bool) :\n" ++
    s!"    (stockLaw {rows} {n}).real (Set.ofPred ({event})) ≤ {bound} / 2^{exponent} :=\n" ++
    "  outputBound " ++ (if table.isSome then "" else "t ") ++ rows ++ " bits\n"
  let finite := match masses with
    | none => ""
    | some m =>
      massProof m ++ instanceProof "finiteCircuitBound" "finiteLaws" ++
      "def weights : Ticket.Table :=\n" ++
      "  ⟨switchMass, ringMass, switchMassChecked, ringMassChecked⟩\n" ++
      s!"theorem countBound (bits : Fin {n} → Bool) :\n" ++
      s!"    Ticket.misses weights {n} ({event}) * 2^{exponent} ≤\n" ++
      s!"      {bound} * Ticket.total weights {n} := by\n" ++
      s!"  apply (Ticket.count weights {n} _ {bound} {exponent}).mp\n" ++
      "  rw [show Ticket.rows weights = finiteLaws from rfl]\n" ++
      "  simpa only [Nat.cast_ofNat, Nat.cast_one] using finiteCircuitBound bits\n"
  return header ++ "open MeasureTheory Tail.Words Tail.Words.Fourier Tail.Primitive\n" ++ data ++
    "open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit\n" ++
    "set_option maxRecDepth 32000\n" ++ setup ++
    s!"theorem maxWordError : Tilt.limit {d} = {radius} := by decide +kernel\n" ++
    s!"theorem outputBound{arg} (rows : RowLaws candidate) (bits : Fin {n} → Bool) :\n" ++
    s!"    (stockLaw rows {n}).real (Set.ofPred ({event})) ≤ {bound} / 2^{exponent} := by\n" ++
    s!"  simpa only [Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv, one_mul] using\n" ++
    s!"    ({proof})\n" ++
    instanceProof "normalCircuitBound" "(.normal candidate)" ++ finite ++
    s!"-- Result Stock NAND on {inputs}. Joint failure at most {bound}/2^{exponent} across all outputs.\n" ++
    s!"-- Result Strict radius 1/{d} turn. Maximum inclusive word error {radius}.\n" ++
    "-- Result One shared evaluation key under the primitive sampling laws and certified FFT arithmetic.\n"

private def circuitCommand (full withTable : Bool) (args : List String)
    (massFile : Option String) : IO UInt32 := do
  let some spec := parseCircuit args | do
    IO.eprintln "Expected stock-circuit D (joint|per-gate) INPUTS i,j ... with 42 ≤ D ≤ 86."
    IO.eprintln "Wire numbers begin at 0. Each gate may read only inputs or earlier results."
    IO.eprintln "For a chain use stock-chain (self|adjacent) G [D (joint|per-gate)] with 1 through 5517 gates."
    return 2
  unless full do
    IO.eprintln "Use scripts/pbs-check to verify circuit budgets or --proof to generate a Lean candidate."
    return 2
  let mut table := none
  if withTable then
    let some xs ← readTable | do
      IO.eprintln "Expected 2048 pairs of integers, one per line."
      return 2
    unless checkTable xs do
      IO.eprintln "REJECT"
      return 1
    table := some xs
  let masses ← match ← loadMasses massFile Tail.Projected.stock with
    | .ok m => pure m
    | .error status => return status
  IO.print (circuitProof spec table masses)
  return 0

private inductive DagItem where
  | gate (name : String) (g : Tail.Words.Gate) (i j : Nat)
  | notGate (i : Nat)
  | refresh (i : Nat)
  | mux (c t f : Nat)
  deriving Inhabited

private def parseDagItem (allowRefresh : Bool) (limit : Nat) (tok : String) : Option DagItem := do
  let [kind, rest] := tok.splitOn ":" | none
  if kind == "not" then
    let i ← rest.toNat?
    guard (i < limit)
    return .notGate i
  else if kind == "refresh" then
    guard allowRefresh
    let i ← rest.toNat?
    guard (i < limit)
    return .refresh i
  else if kind == "mux" then
    let [cs, ts, fs] := rest.splitOn "," | none
    let c ← cs.toNat?
    let t ← ts.toNat?
    let f ← fs.toNat?
    guard (c < limit && t < limit && f < limit)
    return .mux c t f
  else
    let some g := parseGate kind | none
    let [a, b] := rest.splitOn "," | none
    let i ← a.toNat?
    let j ← b.toNat?
    guard (i < limit && j < limit)
    return .gate kind g i j

private def parseDagList (allowRefresh : Bool) (inputs : Nat) (toks : List String) :
    Option (List DagItem) := do
  guard (0 < inputs && !toks.isEmpty)
  let mut out := []
  let mut nextWire := inputs
  for tok in toks do
    let item ← parseDagItem allowRefresh nextWire tok
    out := item :: out
    nextWire := nextWire + 1
  return out.reverse

private def parsePairs (inputs : Nat) (gates : List String) : Option (List (Nat × Nat)) := do
  guard (0 < inputs && !gates.isEmpty)
  let mut os := []
  let mut nextWire := inputs
  for item in gates do
    let [a, b] := item.splitOn "," | none
    let i ← a.toNat?
    let j ← b.toNat?
    guard (i < nextWire && j < nextWire)
    os := (i, j) :: os
    nextWire := nextWire + 1
  return os.reverse

private def dagItemToBoolOp : DagItem → String
  | .gate _ g i j => s!".gate {reprStr g} {i} {j}"
  | .notGate i => s!".notGate {i}"
  | .refresh i => s!".gate .andGate {i} {i}"
  | .mux c t f => s!".mux {c} {t} {f}"

private def dagItemNandCount : DagItem → Nat
  | .notGate _ => 1
  | .refresh _ => 2
  | .mux _ _ _ => 4
  | .gate _ .nand _ _ => 1
  | .gate _ .andGate _ _ => 2
  | .gate _ .orGate _ _ => 3
  | .gate _ .nor _ _ => 4
  | .gate _ .orNY _ _ => 2
  | .gate _ .orYN _ _ => 2
  | .gate _ .andNY _ _ => 3
  | .gate _ .andYN _ _ => 3
  | .gate _ .xorGate _ _ => 4
  | .gate _ .xnor _ _ => 5

private def stockWideCommand (full withTable : Bool) (args : List String)
    (massFile : Option String) : IO UInt32 := do
  let ["stock-wide", ds, mode, ns] := args.take 4 | do
    IO.eprintln "Expected stock-wide D (joint|per-gate|cone) INPUTS i,j ..."
    return 2
  let some d := ds.toNat? | return 2
  let some n := ns.toNat? | return 2
  let some os := parsePairs n (args.drop 4) | do
    IO.eprintln "Invalid wire pairs for stock-wide."
    return 2
  unless mode == "joint" || mode == "per-gate" || mode == "cone" do
    IO.eprintln "Expected mode joint, per-gate, or cone."
    return 2
  if mode == "cone" then
    unless 42 ≤ d && d ≤ 77 do
      IO.eprintln "cone mode requires 42 ≤ D ≤ 77."
      return 2
  else
    unless 42 ≤ d && d ≤ 86 do
      IO.eprintln "stock-wide requires 42 ≤ D ≤ 86."
      return 2
  unless full do
    IO.println s!"Stock wide NAND network: {n} inputs, {os.length} gates, radius 1/{d} turn, mode {mode}."
    IO.println "Pass --proof or --table-proof to emit a kernel-checkable Lean certificate."
    return 0
  let mut table := none
  if withTable then
    let some xs ← readTable | return 2
    unless checkTable xs do
      IO.eprintln "REJECT"
      return 1
    table := some xs
  let _ ← match ← loadMasses massFile Tail.Projected.stock with
    | .ok m => pure m
    | .error status => return status
  let (data, arg, t) := match table with
    | none => ("", " (t : Stockham.Twiddles)", "t")
    | some xs => (tableProof xs, "", "coefficients")
  let code := os.map fun (z : Nat × Nat) => s!"({z.1},{z.2})"
  let header := stockHeader (if mode == "cone" then
    "import FormalProof4FHE.TFHE.PBSBooleanDAG\n"
    else "import FormalProof4FHE.TFHE.PBSFringeWideCheck\n")
  let b := if mode == "joint" then 1 else os.length
  let (setup, proofLine) := if mode == "cone" then
    ("def network : List Op := [" ++ String.intercalate "," code ++ "]\n" ++
      s!"theorem networkSize : network.length = {os.length} := by decide +kernel\n" ++
      s!"theorem accepted : FringeWide.ConePassed {n} {d} network := ⟨by decide +kernel⟩\n",
      s!"  have h := FringeWide.certifiedCone (n := {n-1}) (d := {d}) bits rows {t} network accepted\n" ++
      "  rw [networkSize] at h\n" ++
      "  simpa only [Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv, one_mul] using h\n")
  else
    ("def network : List Op := [" ++ String.intercalate "," code ++ "]\n" ++
      s!"theorem accepted : FringeWide.Passed {n} {d} {b} network := ⟨by decide +kernel⟩\n",
      "  simpa only [Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv, one_mul] using\n" ++
      s!"    (FringeWide.certified (n := {n-1}) (d := {d}) bits rows {t} {b} network accepted)\n")
  IO.print (header ++ "open MeasureTheory Tail.Words Tail.Words.Fourier Tail.Primitive\n" ++ data ++
    "open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit\n" ++
    "set_option maxRecDepth 32000\n" ++ setup ++
    s!"theorem outputBound{arg} (rows : RowLaws candidate) (bits : Fin {n} → Bool) :\n" ++
    s!"    (stockLaw rows {n}).real (Set.ofPred (Program.failure bits {t} {d} network)) ≤ {b} / 2^40 := by\n" ++
    proofLine ++
    s!"theorem normalCircuitBound{arg} (bits : Fin {n} → Bool) :\n" ++
    s!"    (stockLaw (.normal candidate) {n}).real (Set.ofPred (Program.failure bits {t} {d} network)) ≤ {b} / 2^40 :=\n" ++
    "  outputBound " ++ (if table.isSome then "" else "t ") ++ "(.normal candidate) bits\n")
  return 0

private def stockReuseCommand (full withTable : Bool) (args : List String)
    (massFile : Option String) : IO UInt32 := do
  let ["stock-reuse", ds, mode, ns] := args.take 4 | do
    IO.eprintln "Expected stock-reuse D (joint|per-gate) INPUTS i,j ..."
    return 2
  let some d := ds.toNat? | return 2
  let some n := ns.toNat? | return 2
  let some os := parsePairs n (args.drop 4) | do
    IO.eprintln "Invalid wire pairs for stock-reuse."
    return 2
  unless mode == "joint" || mode == "per-gate" do
    IO.eprintln "Expected mode joint or per-gate."
    return 2
  if mode == "joint" then
    unless d == 42 do
      IO.eprintln "stock-reuse joint currently emits the maximal D = 42 (≤ 2^149 gates) certificate."
      return 2
  else
    unless 42 ≤ d && d ≤ 72 do
      IO.eprintln "stock-reuse per-gate requires 42 ≤ D ≤ 72."
      return 2
  unless full do
    IO.println s!"Stock conditional KSK-reuse network: {n} inputs, {os.length} gates, radius 1/{d} turn, mode {mode}."
    return 0
  let mut table := none
  if withTable then
    let some xs ← readTable | return 2
    unless checkTable xs do
      IO.eprintln "REJECT"
      return 1
    table := some xs
  let _ ← match ← loadMasses massFile Tail.Projected.stock with
    | .ok m => pure m
    | .error status => return status
  let (data, arg, t) := match table with
    | none => ("", " (t : Stockham.Twiddles)", "t")
    | some xs => (tableProof xs, "", "coefficients")
  let code := os.map fun (z : Nat × Nat) => s!"({z.1},{z.2})"
  let header := stockHeader "import FormalProof4FHE.TFHE.PBSReuseCircuit\n"
  let b := if mode == "joint" then 1 else os.length
  let body := if mode == "joint" then
    s!"theorem outputBound{arg} (rows : RowLaws candidate) (bits : Fin {n} → Bool)\n" ++
    s!"    (hadv : Reuse.distinguish {t} 42 bits rows (Cone.distinct {n-1} (Program.program {n} network)) ≤ 1 / 2^41) :\n" ++
    s!"    (stockLaw rows {n}).real (Set.ofPred (Program.failure bits {t} 42 network)) ≤ 1 / 2^40 :=\n" ++
    s!"  Reuse.program_joint40_42 {t} bits rows network validNetwork (by decide +kernel) hadv\n"
  else
    s!"theorem networkSize : network.length = {os.length} := by decide +kernel\n" ++
    s!"theorem outputBound{arg} (rows : RowLaws candidate) (bits : Fin {n} → Bool)\n" ++
    s!"    (hadv : Reuse.distinguish {t} 72 bits rows (Cone.distinct {n-1} (Program.program {n} network)) ≤\n" ++
    s!"      (Cone.distinct {n-1} (Program.program {n} network)).length * (1 / 2^41)) :\n" ++
    s!"    (stockLaw rows {n}).real (Set.ofPred (Program.failure bits {t} {d} network)) ≤ {b} / 2^40 := by\n" ++
    s!"  have h := Reuse.program_perGate40 {t} bits rows {d} (by decide) (by decide) network validNetwork hadv\n" ++
    "  rw [networkSize] at h\n" ++
    "  simpa only [Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv, one_mul] using h\n"
  IO.print (header ++ "open MeasureTheory Tail.Words Tail.Words.Fourier Tail.Primitive\n" ++ data ++
    "open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit\n" ++
    "set_option maxRecDepth 32000\n" ++
    "def network : List Op := [" ++ String.intercalate "," code ++ "]\n" ++
    s!"theorem validNetwork : Program.valid {n} network := by decide +kernel\n" ++ body)
  return 0

private def stockDagCommand (full withTable : Bool) (args : List String)
    (massFile : Option String) : IO UInt32 := do
  let ["stock-dag", ds, mode, ns] := args.take 4 | do
    IO.eprintln "Expected stock-dag D (joint|per-gate|cone|reuse-joint|reuse-per-gate) INPUTS op1 ..."
    return 2
  let some d := ds.toNat? | return 2
  let some n := ns.toNat? | return 2
  let some items := parseDagList false n (args.drop 4) | do
    IO.eprintln "Invalid Boolean+MUX ops. Use e.g. nand:0,1 xor:0,1 mux:0,1,2 not:0."
    return 2
  let loweredCount := (items.map dagItemNandCount).sum
  unless full do
    IO.println s!"Stock Boolean+MUX DAG: {n} inputs, {items.length} high-level ops → {loweredCount} lowered NANDs, radius 1/{d}, mode {mode}."
    IO.println "Pass --proof or --table-proof to emit a kernel-checkable Lean certificate."
    return 0
  let mut table := none
  if withTable then
    let some xs ← readTable | return 2
    unless checkTable xs do
      IO.eprintln "REJECT"
      return 1
    table := some xs
  let _ ← match ← loadMasses massFile Tail.Projected.stock with
    | .ok m => pure m
    | .error status => return status
  let (data, arg, t) := match table with
    | none => ("", " (t : Stockham.Twiddles)", "t")
    | some xs => (tableProof xs, "", "coefficients")
  let opCode := items.map dagItemToBoolOp
  let header := stockHeader "import FormalProof4FHE.TFHE.PBSBooleanDAG\n"
  let prelude := header ++ "open MeasureTheory Tail.Words Tail.Words.Fourier Tail.Primitive\n" ++ data ++
    "open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit\n" ++
    "set_option maxRecDepth 32000\n" ++
    "def dag : List BooleanDAG.BoolOp := [" ++ String.intercalate ", " opCode ++ "]\n" ++
    s!"theorem validDag : BooleanDAG.valid {n} dag := by decide +kernel\n" ++
    s!"theorem loweredSize : (BooleanDAG.lower {n} dag).length = {loweredCount} := by decide +kernel\n"
  if mode == "joint" || mode == "per-gate" then
    let b := if mode == "joint" then 1 else loweredCount
    IO.print (prelude ++
      s!"theorem accepted : FringeWide.Passed {n} {d} {b} (BooleanDAG.lower {n} dag) := ⟨by decide +kernel⟩\n" ++
      s!"theorem outputBound{arg} (rows : RowLaws candidate) (bits : Fin {n} → Bool) :\n" ++
      s!"    (stockLaw rows {n}).real (Set.ofPred (BooleanDAG.failure bits {t} {d} dag)) ≤ {b} / 2^40 := by\n" ++
      s!"  simpa only [Nat.cast_ofNat, Nat.cast_one] using\n" ++
      s!"    (BooleanDAG.certified_wide (n := {n-1}) (d := {d}) (B := {b}) bits rows {t} dag validDag accepted)\n")
    return 0
  else if mode == "cone" then
    IO.print (prelude ++
      s!"theorem accepted : FringeWide.ConePassed {n} {d} (BooleanDAG.lower {n} dag) := ⟨by decide +kernel⟩\n" ++
      s!"theorem outputBound{arg} (rows : RowLaws candidate) (bits : Fin {n} → Bool) :\n" ++
      s!"    (stockLaw rows {n}).real (Set.ofPred (BooleanDAG.failure bits {t} {d} dag)) ≤ {loweredCount} / 2^40 := by\n" ++
      s!"  have h := BooleanDAG.certified_cone (n := {n-1}) (d := {d}) bits rows {t} dag validDag accepted\n" ++
      s!"  rw [loweredSize] at h\n" ++
      s!"  simpa only [Nat.cast_ofNat, div_eq_mul_inv, one_mul] using h\n")
    return 0
  else if mode == "reuse-joint" then
    IO.print (prelude ++
      s!"theorem outputBound{arg} (rows : RowLaws candidate) (bits : Fin {n} → Bool)\n" ++
      s!"    (hadv : Reuse.distinguish {t} 42 bits rows (Cone.distinct {n-1} (Program.program {n} (BooleanDAG.lower {n} dag))) ≤ 1 / 2^41) :\n" ++
      s!"    (stockLaw rows {n}).real (Set.ofPred (BooleanDAG.failure bits {t} 42 dag)) ≤ 1 / 2^40 :=\n" ++
      s!"  BooleanDAG.certified_reuse_joint42 bits rows {t} dag validDag (by decide +kernel) hadv\n")
    return 0
  else if mode == "reuse-per-gate" then
    IO.print (prelude ++
      s!"theorem outputBound{arg} (rows : RowLaws candidate) (bits : Fin {n} → Bool)\n" ++
      s!"    (hadv : Reuse.distinguish {t} 72 bits rows (Cone.distinct {n-1} (Program.program {n} (BooleanDAG.lower {n} dag))) ≤\n" ++
      s!"      (Cone.distinct {n-1} (Program.program {n} (BooleanDAG.lower {n} dag))).length * (1 / 2^41)) :\n" ++
      s!"    (stockLaw rows {n}).real (Set.ofPred (BooleanDAG.failure bits {t} {d} dag)) ≤ {loweredCount} / 2^40 := by\n" ++
      s!"  have h := BooleanDAG.certified_reuse_perGate (d := {d}) (by decide) (by decide) bits rows {t} dag validDag hadv\n" ++
      s!"  rw [loweredSize] at h\n" ++
      s!"  simpa only [Nat.cast_ofNat, div_eq_mul_inv, one_mul] using h\n")
    return 0
  else
    IO.eprintln "Unknown stock-dag mode. Use joint, per-gate, cone, reuse-joint, or reuse-per-gate."
    return 2

private def maxBitsForCli (p : Params) (u d w cap : Nat) : Option Nat :=
  let rec loop : Nat → Option Nat
    | 0 => none
    | b + 1 =>
      if (Goal.renew w d).check p (b + 1) u then some (b + 1)
      else loop b
  loop cap

private def dagEstimateCommand (emit : Bool) (args : List String) : IO UInt32 := do
  let ["dag-estimate", profName, ds, budStr] := args.take 4 | do
    IO.eprintln "Expected dag-estimate PROFILE RADIUS BUDGET [--shape t,k,l,g] INPUTS op1 op2 ..."
    IO.eprintln "Profiles: tfhepp, tfhepp-seq, python128, tfhepp-full."
    IO.eprintln "Ops: nand:i,j nor:i,j and:i,j or:i,j xor:i,j xnor:i,j andny:i,j andyn:i,j orny:i,j oryn:i,j not:i refresh:i mux:c,t,f"
    return 2
  let baseP? : Option Params :=
    if profName == "tfhepp-seq" then
      some { tfhepp with inputMSE := 0, ksRows := 2, ksBits := 8, levels := 9, bgBits := 3 }
    else parseProfile profName
  let some baseP := baseP? | do
    IO.eprintln s!"Unknown profile {profName}. Use tfhepp, tfhepp-seq, python128, or tfhepp-full."
    return 2
  let some d := ds.toNat? | return 2
  let some bud := parseBudget budStr | do
    IO.eprintln s!"Invalid budget {budStr}. Use e.g. rn45, fft44, or an integer cap."
    return 2
  let rest0 := args.drop 4
  let (baseP, rest1) ← match rest0 with
    | "--shape" :: shp :: tl =>
      match shp.splitOn "," with
      | [ts, ks, ls, gs] =>
        match ts.toNat?, ks.toNat?, ls.toNat?, gs.toNat? with
        | some t, some k, some l, some g =>
          pure ({ baseP with ksRows := t, ksBits := k, levels := l, bgBits := g }, tl)
        | _, _, _, _ => do IO.eprintln "Invalid --shape t,k,l,g."; return 2
      | _ => do IO.eprintln "Expected --shape t,k,l,g."; return 2
    | _ => pure (baseP, rest0)
  let ns :: opToks := rest1 | do
    IO.eprintln "Expected INPUTS followed by DAG ops."
    return 2
  let some n := ns.toNat? | return 2
  let some items := parseDagList true n opToks | do
    IO.eprintln "Invalid DAG operations."
    return 2
  let p := { baseP with inputMSE := 0 }
  let u := units bud p
  -- Static wire-weight & PBS-event analysis (matching PBSDagEstimate.lean)
  let mut weights : Array Nat := Array.replicate n 1
  let mut stepBits : Array (List Nat) := #[]
  let mut totalPBS : Nat := 0
  let mut maxInW : Nat := 0
  let mut maxWireW : Nat := 1
  let mut allOk : Bool := true
  let mut sumRat : Rat := 0
  for item in items do
    match item with
    | .notGate i =>
      let wi := weights[i]!
      weights := weights.push wi
      maxWireW := max maxWireW wi
      stepBits := stepBits.push []
    | .refresh i =>
      let wi := weights[i]!
      maxInW := max maxInW wi
      totalPBS := totalPBS + 1
      match maxBitsForCli p u d wi 128 with
      | some b =>
        stepBits := stepBits.push [b]
        sumRat := sumRat + 1 / (2 : Rat) ^ b
      | none => allOk := false
      weights := weights.push 1
    | .gate _ g i j =>
      let wi := g.form.left.natAbs * weights[i]! + g.form.right.natAbs * weights[j]!
      maxInW := max maxInW wi
      totalPBS := totalPBS + 1
      match maxBitsForCli p u d wi 128 with
      | some b =>
        stepBits := stepBits.push [b]
        sumRat := sumRat + 1 / (2 : Rat) ^ b
      | none => allOk := false
      weights := weights.push 1
    | .mux c t f =>
      let w1 := weights[c]! + weights[t]!
      let w2 := weights[c]! + weights[f]!
      maxInW := max maxInW (max w1 w2)
      totalPBS := totalPBS + 2
      match maxBitsForCli p u d w1 128, maxBitsForCli p u d w2 128 with
      | some b1, some b2 =>
        stepBits := stepBits.push [b1, b2]
        sumRat := sumRat + 1 / (2 : Rat) ^ b1 + 1 / (2 : Rat) ^ b2
      | _, _ => allOk := false
      weights := weights.push 2
      maxWireW := max maxWireW 2
  let decodeOk := maxWireW * 8 < d
  if !allOk || !decodeOk then
    IO.eprintln s!"DAG estimate failed: maxWireW={maxWireW} (needs 8*w < {d}), maxIncomingW={maxInW}, totalPBS={totalPBS}."
    IO.eprintln "REJECT"
    return 1
  if !emit then
    IO.println s!"Profile {profName}: {n} inputs, {items.length} ops, {totalPBS} native PBS calls, base radius 1/{d} turn."
    IO.println s!"Max wire noise weight = {maxWireW} (worst wire < {maxWireW}/{d} < 1/8), max incoming PBS weight = {maxInW}."
    IO.println s!"Per-op certified PBS failure exponents: {reprStr stepBits.toList}"
    IO.println s!"Certified total failure bound (fresh / heterogeneous): ≤ {sumRat}"
    IO.println "PASS"
    return 0
  -- Emit kernel-checkable Lean proof certificate over PBSDagEstimate.lean
  -- Register layout: 0..n-1 inputs, n..n+items.length-1 outputs, plus 2 scratch registers for nativeMux
  let m := n + items.length + 2
  let tmp1 := n + items.length
  let tmp2 := n + items.length + 1
  let itemsArr := items.toArray
  let mut stepLines : List String := []
  for idx in [:itemsArr.size] do
    let item := itemsArr[idx]!
    let bs := stepBits[idx]!
    let dest := n + idx
    let line := match item with
      | .notGate i => s!"  | ⟨{idx}, _⟩ => .freeNot ⟨{dest}, by omega⟩ ⟨{i}, by omega⟩"
      | .refresh i =>
        let b := bs.headD 1
        s!"  | ⟨{idx}, _⟩ => .pbsOp ⟨{dest}, by omega⟩ (.refresh ⟨{i}, by omega⟩) {b}"
      | .gate _ g i j =>
        let b := bs.headD 1
        s!"  | ⟨{idx}, _⟩ => .pbsOp ⟨{dest}, by omega⟩ (.binary {reprStr g} ⟨{i}, by omega⟩ ⟨{j}, by omega⟩) {b}"
      | .mux c t f =>
        let b1 := bs.getD 0 1
        let b2 := bs.getD 1 1
        s!"  | ⟨{idx}, _⟩ => .nativeMux ⟨{tmp1}, by omega⟩ ⟨{tmp2}, by omega⟩ ⟨{dest}, by omega⟩ ⟨{c}, by omega⟩ ⟨{t}, by omega⟩ ⟨{f}, by omega⟩ {b1} {b2}"
    stepLines := stepLines ++ [line]
  let proof :=
    "import FormalProof4FHE.TFHE.PBSDagEstimate\n" ++
    "open FormalProof4FHE.TFHE.PBSCheck Tail.Words Tail.Words.Native Tail.Words.Native.DAG MeasureTheory\n" ++
    "def candidate : Params where\n" ++ parameterFields p ++
    s!"def initWeights : WeightVec {m} := fun _ => 1\n" ++
    s!"def program : Fin {items.length} → WiredStep {m}\n" ++
    String.intercalate "\n" stepLines ++ "\n" ++
    s!"theorem accepted : checkWired candidate {u} {d} initWeights program = true := by decide +kernel\n" ++
    s!"theorem budgetValue : wiredBudgetRat program = {sumRat} := by decide +kernel\n" ++
    s!"theorem decodeSafe : ∀ j : Fin {m}, weightAt initWeights program {items.length} j * 8 < {d} := by decide +kernel\n" ++
    (if p.lowBits == 16 then
      "open Tail.Words.Fourier\n" ++
      "theorem freshFailureBound {k c : ℕ} {ε : ℝ} {conv : Tail.Conversion}\n" ++
      "    (lib : Library candidate) (s : Setup candidate) (rows : RowLaws candidate)\n" ++
      "    (h : Accurate lib ε conv) (hc : Caps candidate ε k c conv)\n" ++
      s!"    (hu : Tail.componentBudget candidate k c ≤ {u})\n" ++
      s!"    (init : Registers {m}) (hr : ValidWeighted s {d} initWeights init) :\n" ++
      s!"    (Measure.pi (fun _ : Fin {items.length} => pairKeyWords rows)).real\n" ++
      s!"      \{x | ∃ j ≤ {items.length}, ¬ ValidWeighted s {d} (weightAt initWeights program j)\n" ++
      "        (runProgram lib s (by decide +kernel) program init x j)} ≤\n" ++
      s!"      (({sumRat} : Rat) : ℝ) := by\n" ++
      "  rw [← budgetValue, wiredBudgetRat_cast]\n" ++
      "  exact certified_het lib s (by decide +kernel) rfl (by decide +kernel) rows h hc hu\n" ++
      "    initWeights program (checkWired_sound accepted) init hr\n" ++
      "theorem sharedKeyFailureBound {k c : ℕ} {ε : ℝ} {conv : Tail.Conversion}\n" ++
      "    {Ω : Type*} [MeasurableSpace Ω] (μShared : Measure Ω) [IsProbabilityMeasure μShared]\n" ++
      "    (sharedFail : Set Ω)\n" ++
      "    (lib : Library candidate) (s : Setup candidate) (rows : RowLaws candidate)\n" ++
      "    (h : Accurate lib ε conv) (hc : Caps candidate ε k c conv)\n" ++
      s!"    (hu : Tail.componentBudget candidate k c ≤ {u})\n" ++
      s!"    (init : Registers {m}) (hr : ValidWeighted s {d} initWeights init) :\n" ++
      s!"    μShared.real sharedFail ≤ (({sumRat} : Rat) : ℝ) +\n" ++
      "      |μShared.real sharedFail -\n" ++
      s!"        (Measure.pi (fun _ : Fin {items.length} => pairKeyWords rows)).real\n" ++
      s!"          \{x | ∃ j ≤ {items.length}, ¬ ValidWeighted s {d} (weightAt initWeights program j)\n" ++
      "            (runProgram lib s (by decide +kernel) program init x j)}| := by\n" ++
      "  rw [← budgetValue, wiredBudgetRat_cast]\n" ++
      "  exact certified_shared μShared sharedFail lib s (by decide +kernel) rfl (by decide +kernel)\n" ++
      "    rows h hc hu initWeights program (checkWired_sound accepted) init hr\n"
    else "")
  IO.print proof
  return 0

private def withNandXor : Tail.Words.Gate → Bool
  | .nand | .xorGate => true
  | _ => false

private def gateProof (g : Tail.Words.Gate) (full : Bool) (table : Option (List Point))
    (masses : Option Masses) : String := Id.run do
  let header := stockHeader (if full then "import FormalProof4FHE.TFHE.PBSTightGates\n"
    else "import FormalProof4FHE.TFHE.PBSGateCheck\n")
  let truth := [g.truth false false, g.truth false true, g.truth true false, g.truth true true]
  let base := header ++ "open Tail.Words Tail.Primitive\n" ++
    s!"def gate : Gate := {reprStr g}\n" ++
    "theorem truthTable : [gate.truth false false, gate.truth false true,\n" ++
    s!"    gate.truth true false, gate.truth true true] = {reprStr truth} := by decide +kernel\n" ++
    s!"theorem inputProxy : (Gates.params candidate gate).inputMSE = {g.proxy Tail.Projected.stock} := by decide +kernel\n" ++
    "theorem accepted : Gates.joint.checkAll gate = true := by decide +kernel\n" ++
    "theorem fixedAccepted : Gates.universal.checkAll gate = true := by decide +kernel\n" ++
    "set_option exponentiation.threshold 1024 in\n" ++
    "set_option maxRecDepth 8000 in\n" ++
    "theorem exactCounts : Exact.tail 0 221 * 2^45 ≤ 2^630 ∧\n" ++
    "    Exact.tail 394 330 * 2^45 ≤ 2^630*3^394 := Exact.checks\n" ++
    "theorem digitEnergy : Gates.bothLimit = 1935360000 := by decide +kernel\n" ++
    "theorem weightLimits : Gates.joint.low = 409 ∧ Gates.joint.high = 694 ∧\n" ++
    "    Gates.joint.units = 11815 ∧ Gates.universal.units = 17425 := by decide +kernel\n" ++
    "theorem radii : Gates.joint.d = 44 ∧ Gates.universal.d = 29 ∧\n" ++
    "    (2^32-1)/Gates.joint.d = 97612893 ∧\n" ++
    "    (2^32-1)/Gates.universal.d = 148102320 := by decide +kernel\n" ++
    (if withNandXor g then
      "theorem pairAccepted : Gates.joint.checkAll .nand = true ∧\n" ++
      "    Gates.joint.checkAll .xorGate = true := by decide +kernel\n"
    else "")
  if !full then return base
  let (data, arg, t) := match table with
    | none => ("", " (t : Stockham.Twiddles)", "t")
    | some xs => (tableProof xs, "", "coefficients")
  let sampled := fun name rows =>
    "\ntheorem " ++ name ++ arg ++ " (a b : Bool)" ++
      (if rows == "rows" then " (rows : RowLaws candidate)" else "") ++ " :\n" ++
    "    (Gates.stockExperiment " ++ rows ++ ").real {v |\n" ++
    "      let w := Gates.outputPhase " ++ t ++ " gate a b v\n" ++
    "      Tail.decodeWord w ≠ gate.truth a b ∨ ¬ Within w.val (encodeWord (gate.truth a b)) (1/44) ∨\n" ++
    "        97612893 < Gates.distance w (gate.truth a b)} ≤ 1 / 2^41 :=\n" ++
    s!"  Gates.jointOutput41 {t} gate a b {rows}\n"
  let together := fun name rows =>
    if withNandXor g then
      "\ntheorem " ++ name ++ arg ++ " (a b : Bool)" ++
        (if rows == "rows" then " (rows : RowLaws candidate)" else "") ++ " :\n" ++
      "    (Gates.stockExperiment " ++ rows ++ ").real {v |\n" ++
      "      Gates.outside44 (Gates.outputPhase " ++ t ++ " .nand a b v) (!(a && b)) ∨\n" ++
      "      Gates.outside44 (Gates.outputPhase " ++ t ++ " .xorGate a b v) (a != b)} ≤ 1 / 2^40 :=\n" ++
      s!"  Gates.jointNandXor40 {t} a b {rows}\n"
    else ""
  let result := base ++ "\nopen MeasureTheory ProbabilityTheory Tail.Words.Fourier\n" ++ data ++
    "\ntheorem ciphertextProgram" ++ arg ++ " (a b : Bool) (v : Gates.StockDraw) :\n" ++
    s!"    Gates.result {t} gate a b v =\n" ++
    s!"      Gates.evaluate {t} gate (Gates.sampledKey {t} v)\n" ++
    "        (Gates.operands a b v).1 (Gates.operands a b v).2 := rfl\n" ++
    "\nvariable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]\n" ++
    "theorem failureBound" ++ arg ++ " (a b : Bool) (s : Setup candidate)\n" ++
    "    (rows : RowLaws candidate) (y : Gate.Mask candidate) {d : Ω → Gates.Samples}\n" ++
    "    (hd : HasLaw d (Gates.samples rows) μ) (m : MaskSource μ) (hi : IndepFun m.draw d μ) :\n" ++
    "    μ.real {ω | Gates.failure " ++ t ++ " gate a b (Gates.drawSetup gate s y (m.draw ω))\n" ++
    "      (values (Gates.assemble gate (d ω))) (1/29)} ≤ 1 / 2^40 :=\n" ++
    s!"  Gates.universal40 {t} gate a b s rows y hd m hi\n" ++
    sampled "outputBound" "rows" ++ sampled "stockFailureBound" "(.normal candidate)" ++
    together "nandXorBound" "rows" ++ together "stockNandXorBound" "(.normal candidate)"
  let some m := masses | return result
  return result ++ massProof m ++ sampled "finiteStockFailureBound" "finiteLaws" ++
    together "finiteNandXorBound" "finiteLaws"

private def gateReport (name : String) (g : Tail.Words.Gate) : IO Unit := do
  let p := Tail.Projected.stock
  IO.println s!"Stock TFHEpp {name.toUpper}, 7×2 switch, 3×6 gadget, two fresh level-1 inputs."
  IO.println s!"Weights ({g.form.left}, {g.form.right}), body offset {g.form.offset} × 2^29. Combined input proxy {g.proxy p} turns²."
  IO.println "PASS at 2^(-40) for every fixed input pair, covering the bit and the output phase."
  IO.println "With sampled stock keys and masks, the per-gate bound is 2^(-41)."
  IO.println "Exact weight tails use cutoffs 409 and 694. For a nonzero secret the mask and body rows each have cap 512000 outside the energy exception."
  IO.println "Total energy cap 1935360000. The zero key uses the mask-only fallback with cap 2949488640."
  IO.println "The output radius is < 1/44 turn (at most 97612893 word units)."
  if withNandXor g then
    IO.println "NAND and XOR on the same ciphertexts and keys share a total budget of 2^(-40)."
  IO.println "With any fixed admissible secret, the 2^(-40) radius is < 1/29 turn."
  IO.println "The first input prefix and ring masks must remain fresh in the fixed-secret case."
  IO.println "Use independent uniform masks and independent certified input and evaluation-key error words."
  IO.println s!"Scales in turns are {p.keySD} for switching and {p.bkSD} for inputs and ring errors."
  IO.println "The stock key shares its uniform binary prefix and has an independent uniform ternary suffix."
  IO.println s!"Use --tfhepp-proof stock {name} to check the local transform table. The sampler law is an assumption."

/-- This interface needs only two counts. No secret coefficients occur in
the command line or in a generated certificate. -/
private def keyProof (l : Tail.Primitive.Gates.Limits) (full : Bool)
    (table : Option (List Point)) : String := Id.run do
  let header := stockHeader (if full then "import FormalProof4FHE.TFHE.PBSTightGates\n"
    else "import FormalProof4FHE.TFHE.PBSGateCheck\n")
  let base := header ++ "open Tail.Primitive\n" ++
    s!"def limits : Gates.Limits := ⟨{l.low}, {l.high}, {l.d}⟩\n" ++
    "theorem accepted : limits.checkPair = true := by decide +kernel\n" ++
    s!"theorem distanceLimit : limits.maxDistance = {l.maxDistance} := by decide +kernel\n"
  if !full then return base
  let (data, arg, t) := match table with
    | none => ("", " (t : Stockham.Twiddles)", "t")
    | some xs => (tableProof xs, "", "coefficients")
  return base ++ "\nopen MeasureTheory ProbabilityTheory Tail.Words Tail.Words.Fourier\n" ++ data ++
    "\nvariable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]\n" ++
    "theorem failureBound" ++ arg ++ " (a b : Bool) (s : Setup stock)\n" ++
    "    (rows : RowLaws stock) (y : Gate.Mask stock) {d : Ω → Gates.Samples}\n" ++
    s!"    (lo : lowWeight s.key = {l.low}) (high : highWeight s = {l.high})\n" ++
    "    (hd : HasLaw d (Gates.samples rows) μ) (m : MaskSource μ) (hi : IndepFun m.draw d μ) :\n" ++
    "    μ.real {ω | Gates.outsideAt limits (Gates.fixedPhase " ++ t ++
    " .nand a b s y (m.draw ω) (d ω)) (!(a && b)) ∨\n" ++
    "      Gates.outsideAt limits (Gates.fixedPhase " ++ t ++
    " .xorGate a b s y (m.draw ω) (d ω)) (a != b)} ≤ 1 / 2^40 :=\n" ++
    s!"  Gates.keyPair40 (l := limits) {t} a b s rows y accepted lo high hd m hi\n"

private def keyCommand (emit full withTable : Bool) (args : List String) : IO UInt32 := do
  let some [low, high, den] := args.mapM String.toNat? | do
    IO.eprintln "Expected stock-key LOW HIGH D with nonnegative integers."
    return 2
  let l : Tail.Primitive.Gates.Limits := ⟨low, high, den⟩
  unless l.checkPair do
    IO.eprintln "REJECT"
    return 1
  let mut table := none
  if withTable then
    let some xs ← readTable | do
      IO.eprintln "Expected 2048 pairs of integers, one per line."
      return 2
    unless checkTable xs do
      IO.eprintln "REJECT"
      return 1
    table := some xs
  if emit then IO.print (keyProof l full table) else
    IO.println s!"PASS at 2^(-40) jointly for NAND and XOR with exact secret weights {low} and {high}."
    IO.println s!"Output radius < 1/{den} turn (at most {l.maxDistance} word units)."
    IO.println "Requires fresh uniform first prefix and ring masks and independent certified input and key errors."
    IO.println "Both calls share the two ciphertexts and evaluation key. Probability includes evaluation-key generation."
  return 0

private def stockProof (full moments : Bool) (table : Option (List Point))
    (program : Option Program) (masses : Option Masses) : String :=
  let header := if !full then "import FormalProof4FHE.TFHE.PBSProjectedCheck\n" ++
      (if program.isSome then "import FormalProof4FHE.TFHE.PBSLUT\n" else "")
    else if moments then "import FormalProof4FHE.TFHE.PBSPairs\n"
    else "import FormalProof4FHE.TFHE.PBSStockExperiment\n"
  let base := stockHeader header ++
    "theorem accepted : Tail.Projected.check candidate 49200 = true := by decide +kernel\n" ++
    "theorem transformUnits : Tail.transformCaps candidate 45 0 48 .nearest = true := by decide +kernel\n" ++
    "theorem componentUnits : Tail.componentBudget candidate 0 48 = 49200 := by decide +kernel\n"
  let base := base ++ (program.map (programProof · full)).getD ""
  if !full then base else
  let (data, arg, t) := match table with
    | none => ("", " (t : Stockham.Twiddles)", "t")
    | some xs => (tableProof xs, "", "coefficients")
  base ++ "\nopen MeasureTheory ProbabilityTheory Tail.Words Tail.Words.Fourier\n" ++ data ++
    (if moments then momentProof arg t else primitiveProof arg t program masses)

private def stockCommand (emit full withTable moments : Bool)
    (program : Option Program) (massFile : Option String)
    (gate : Option (String × Tail.Words.Gate) := none) : IO UInt32 := do
  let p := Tail.Projected.stock
  let ok := match gate with
    | none => (program.all Program.accepted) && Tail.Projected.check p 49200 &&
        Tail.transformCaps p 45 0 48 .nearest && Tail.componentBudget p 0 48 == 49200
    | some (_, g) =>
      let sampled := Tail.Primitive.Gates.joint
      Tail.Primitive.Gates.universal.checkAll g && sampled.checkAll g &&
        (!withNandXor g || (sampled.checkAll .nand && sampled.checkAll .xorGate))
  unless ok do
    IO.eprintln "REJECT"
    return 1
  let mut table := none
  if withTable then
    let some xs ← readTable | do
      IO.eprintln "Expected 2048 pairs of integers, one per line."
      return 2
    unless checkTable xs do
      IO.eprintln "REJECT"
      return 1
    table := some xs
  let masses ← match ← loadMasses massFile p with
    | .ok m => pure m
    | .error status => return status
  if let some (name,g) := gate then
    if emit then IO.print (gateProof g full table masses) else gateReport name g
    return 0
  if emit then IO.print (stockProof full moments table program masses) else
    IO.println "Stock TFHEpp subset PBS, 7×2 switch, 3×6 gadget, one fresh input, rn45."
    if program.isSome then IO.println "Lookup window checked. Requires a verified transform table."
    else IO.println "Requires a valid lookup window and a verified transform table."
    IO.println "Input and key error words must be mutually independent with certified sub-Gaussian laws."
    IO.println s!"The scales in turns are {p.keySD} for switching and {p.bkSD} for input and ring errors."
    if moments then
      IO.println "Requires independent setup and independent absolute low mask residuals with means ≤ 8."
      IO.println "Requires the sum of weighted CMUX second moments ≤ 630 * 1156 / 2^38 squared turns."
    else
      IO.println "Use independent uniform 32-bit prefix and bootstrapping-key mask words, independent of errors."
      IO.println "The proof derives both rounding tails. The secret and remaining masks may be fixed."
    let mode := if moments then "stock-moments" else "stock"
    IO.println s!"PASS for one PBS at 2^(-40) under these conditions. Use --tfhepp-proof {mode} for the local table."
  return 0

private def maskCommand (file : String) (emit : Bool) : IO UInt32 := do
  let text ← try IO.FS.readFile file catch _ =>
    IO.eprintln "Cannot read mask file."
    return 2
  let some xs := (text.splitToList Char.isWhitespace |>.filter (!·.isEmpty)).mapM String.toNat? | do
    IO.eprintln "Expected decimal mask words."
    return 2
  unless xs.length == 630 && xs.all (· < 65536) do
    IO.eprintln "Expected 630 unsigned 16-bit mask words."
    return 2
  unless Tail.Projected.maskOK Tail.Projected.stock (xs.map Int.ofNat) do
    IO.eprintln "REJECT"
    return 1
  if emit then
    IO.print ("import FormalProof4FHE.TFHE.PBSProjectedCheck\n" ++
      "open FormalProof4FHE.TFHE.PBSCheck.Tail.Projected\n" ++
      "set_option maxRecDepth 4096 in\ndef mask : List Int := " ++ toString xs ++ "\n" ++
      "theorem accepted : maskOK stock mask = true := by decide +kernel\n")
  else IO.println "PASS for this switched mask only. The CMUX moment and sampling hypotheses still apply."
  return 0

private def sourceProof (r : Request) (run inputs obligation : String) : String :=
  let q := query r
  let event := fun s x => s!"{run} {s} {q.center} {x} {q.lut} ≠ {q.result}"
  "\ntheorem sourceFailureBound {Δ : Type*} [MeasurableSpace Δ] {P : Measure Δ}\n" ++
    "    [IsProbabilityMeasure P] {A : Type*} [Countable A] [MeasurableSpace A]\n" ++
    "    [MeasurableSingletonClass A] (rows : RowLaws candidate)\n" ++
    "    (d : WordSource P (sampledInput rows).measure rows) (seed : Δ → A)\n" ++
    "    (hs : AEMeasurable seed P) (hi : ProbabilityTheory.IndepFun seed d.draw P)\n" ++
    s!"    (setup : A → Setup candidate){q.args}{obligation} :\n" ++
    "    P.real {ω | " ++ event "(setup (seed ω))" "(values (d.draw ω))" ++
    "} ≤ " ++ s!"1 / 2^{r.bits} :=\n" ++
    "  d.randomSetup seed hs hi setup\n    (fun s x => " ++ event "s" "x" ++ ")\n" ++
    s!"    (fun s => samplerFailureBound s{inputs} rows" ++
    (if obligation.isEmpty then ")\n" else " (l s))\n")

private def samplerProof (r : Request) (masses : Option Masses) : String := Id.run do
  let q := query r
  let program := r.p.lowBits == 16 && Tail.switched r.p != 0
  let run := if program then "Native.execute modeledLibrary" else "modeledLibrary.execute"
  let input := if r.gate.isSome then "gate.inputLaw candidate inputProxy rows.br"
    else if r.p.inputMSE == r.p.bkSD^2 then ".sampled candidate rows.br freshProxy" else "incoming"
  let n := "(modeledLibrary.numerical s (finiteAccuracy coefficients) transformAllowance)"
  let forecast := fun rows => forecasts r (n ++ ".backend") ("(" ++ n ++ ".bounded s componentUnits.le)")
    s!"(sampledInput {rows})" s!" {rows}"
  let result := fun rows => outcome r (run ++ " s") s!"samplingLaw candidate (sampledInput {rows}).measure {rows}"
  let allSetups := forecasts r (n ++ ".backend") ("(" ++ n ++ ".bounded s componentUnits.le)")
    "(sampledInput rows)" " rows" "∀ s : Setup candidate, "
  let inputs := if r.gate.isSome then " a b" else if r.program.isSome then "" else " bit"
  let useMeans := !(forecast "rows").isEmpty
  let call := if useMeans then "withMeanLaws s accepted admissible (sampledInput rows) rows"
    else "withInput s accepted (sampledInput rows)"
  let arg := if input == "incoming" then "_rows" else "rows"
  let proof := s!"\nnoncomputable def sampledInput ({arg} : RowLaws candidate) : InputLaw candidate :=\n" ++
    s!"  {input}\n\ntheorem samplerFailureBound (s : Setup candidate){q.args} (rows : RowLaws candidate)" ++
    forecast "rows" ++ " :\n" ++ result "rows" ++ "  by\n" ++
    (if program then "    simp only [Native.execute_eq modeledLibrary s admissible lowWidth nonemptySwitch]\n" else "") ++
    s!"    exact modeledLibrary.{call}\n" ++
    s!"      (finiteAccuracy coefficients) transformAllowance componentUnits.le {q.window}" ++
    (if useMeans then " l\n" else " rows\n") ++ sourceProof r run inputs allSetups
  let some m := masses | return proof
  return proof ++ massProof m ++
    s!"\ntheorem finiteLawFailureBound (s : Setup candidate){q.args}" ++
    forecast "finiteLaws" ++ " :\n" ++ result "finiteLaws" ++
    s!"  samplerFailureBound s{inputs} finiteLaws" ++ (if useMeans then " l\n" else "\n")

private def transformProof (r : Request) (full : Bool) (table : Option (List Point)) : String := Id.run do
  let some ⟨k,c,some (d,v)⟩ := r.components | return ""
  let arg := convArg v
  let checked :=
    s!"\ntheorem transformUnits : Tail.transformCaps candidate {d} {k} {c} {arg} = true := by decide +kernel\n"
  if !full then return checked
  let q := query r
  let failure := fun (name lib assumptions accuracy : String) =>
    let n := s!"({lib}.numerical s {accuracy} transformAllowance)"
    let bound := forecasts r (n ++ ".backend") ("(" ++ n ++ ".bounded s componentUnits.le)")
    let call := if bound.isEmpty then "withInput s accepted incoming"
      else "withMeans s accepted admissible incoming"
    s!"\ntheorem {name}FailureBound (s : Setup candidate){q.args}{assumptions}{bound} :\n" ++
      outcome r (lib ++ ".execute s") (experiment r) ++
      s!"  {lib}.{call} {accuracy} transformAllowance componentUnits.le {q.window}" ++
      (if bound.isEmpty then "\n" else " l\n")
  let contract := s!"Accurate lib (1/2^{d}) {arg}"
  let backend := " (lib : Library candidate)\n    "
  let main := checked ++ "\nopen Tail.Words.Fourier\n" ++
    s!"theorem transformAllowance : Caps candidate (1/2^{d}) {k} {c} {arg} := caps_of_check transformUnits\n" ++
    failure "fft" "lib" (backend ++ s!"(h : {contract})") "h"
  if !Tail.supportsStockham r.p d then return main
  let stockham := main ++
    s!"\ntheorem stockhamAccuracy (lib : Library candidate) (h : Stockham.Local lib {arg}) :\n" ++
    s!"    {contract} := h.accurate (by decide +kernel)\n" ++
    failure "stockham" "lib" (backend ++ s!"(h : Stockham.Local lib {arg})") "(stockhamAccuracy lib h)" ++
    "\ntheorem finiteAccuracy (t : Stockham.Twiddles) :\n" ++
    s!"    Accurate (t.library candidate) (1/2^{d}) {arg} :=\n" ++
    "  t.accurate admissible (by decide +kernel) _\n" ++
    failure "finite" "(t.library candidate)" " (t : Stockham.Twiddles)" "(finiteAccuracy t)"
  let some xs := table | return stockham
  let verified := stockham ++ tableProof xs ++
    failure "table" "modeledLibrary" "" "(finiteAccuracy coefficients)"
  if r.p.lowBits != 16 || Tail.switched r.p == 0 then return verified
  let n := "(modeledLibrary.numerical s (finiteAccuracy coefficients) transformAllowance)"
  let bound := forecasts r (n ++ ".backend") ("(" ++ n ++ ".bounded s componentUnits.le)")
  let inputs := if r.gate.isSome then " a b" else if r.program.isSome then "" else " bit"
  return verified ++
    "\ntheorem lowWidth : candidate.lowBits = 16 := by decide +kernel\n" ++
    "theorem nonemptySwitch : 0 < Tail.switched candidate := by decide +kernel\n" ++
    s!"\ntheorem wordFailureBound (s : Setup candidate){q.args}{bound} :\n" ++
    outcome r "Native.execute modeledLibrary s" (experiment r) ++
    "  by\n    simp only [Native.execute_eq modeledLibrary s admissible lowWidth nonemptySwitch]\n" ++
    s!"    exact tableFailureBound s{inputs}" ++ (if bound.isEmpty then "\n" else " l\n")

/-- Reuse of one noisy key for fixed inputs and the independent-key
interpretation for outputs fed into later operations are separate results. -/
private def batchProof (r : Request) (d : Nat) (args lib width caps : String) : String :=
  let spec := s!"{lib} s admissible radiusAccepted {width}\n    rows {caps}"
  let target := if r.bits < 40 then "" else
    s!"\ntheorem totalBudget40 (n : ℕ) (hn : n ≤ {2^(r.bits-40)}) :\n" ++
    s!"    (n:ℝ) / 2^{r.bits} ≤ 1 / 2^40 :=\n" ++
    s!"  batch_budget (target := 40) (extra := {r.bits-40}) hn\n"
  target ++
    "\ntheorem sharedKeyFailureBound {n : ℕ}" ++ s!" (s : Setup candidate){args}\n" ++
    s!"    (queries : Fin n → Native.Query s {r.weight} {d}) :\n" ++
    "    (Native.keyLaw rows).real {x | ∃ i, ¬ Within\n" ++
    s!"      (Native.phase s (Native.process {lib} s admissible (queries i).ct (words x) (queries i).lut))\n" ++
    "      (encodeWord (queries i).desired) tolerance} ≤ " ++ s!"n / 2^{r.bits} :=\n" ++
    s!"  Native.fixedBatch {spec} queries\n" ++
    "\ntheorem programFailureBound {n m : ℕ}" ++ s!" (s : Setup candidate){args}\n" ++
    "    (code : Fin n → Native.Instruction candidate m)\n" ++
    "    (hs : ∀ i, (code i).setup.highKey = s.highKey)\n" ++
    s!"    (hw : ∀ i, (code i).op.weight ≤ {r.weight})\n" ++
    s!"    (init : Native.Registers m) (hr : Native.ValidRegisters s {d} init) :\n" ++
    "    (Measure.pi (fun _ : Fin n => Native.keyWords rows)).real\n" ++
    "      {x | ∃ j ≤ n, ¬ " ++ s!"Native.ValidRegisters s {d}\n" ++
    s!"        (runSteps init (fun i => (code i).run {lib} admissible) x j)" ++
    "} ≤ " ++ s!"n / 2^{r.bits} :=\n" ++
    s!"  Native.program {spec} code hs hw init hr\n"

/-- A radius certificate implies ordinary correctness and bounds the
post-extraction error. For a 16-bit low level the latter also covers
actual fixed input ciphertexts, with no extra random input error. -/
private def radiusProof (r : Request) (full table : Bool) : String := Id.run do
  let some d := r.radius | return ""
  let .tail u := r.mode | return ""
  let checked :=
    s!"\ntheorem denominator : 8 < {d} := by decide +kernel\n" ++
    s!"theorem radiusAccepted : Tail.Search.Goal.check {r.goalArg} candidate {r.bits} {u} = true := by\n" ++
    "  decide +kernel\n"
  if !full then return checked
  let q := query r
  let beginBound := fun (name extra : String) =>
    s!"\ntheorem {name} (s : Setup candidate){q.args}{extra}\n" ++
    "    (v : InputLaw candidate) (rows : RowLaws candidate)\n" ++
    "    (e : ℤ) (he : |(e:ℝ)/2^32| ≤ inputReserve) :\n" ++
    "    (samplingLaw candidate v.measure rows).real {x | ¬ Within\n" ++
    "      (extracted s.highKey "
  let endBound :=
    s!").val (encodeWord {q.result}) tolerance" ++ "} ≤ " ++ s!"1 / 2^{r.bits} :=\n"
  let generic := checked ++
    s!"\nnoncomputable def tolerance : ℝ := 1 / (({d} : ℕ) : ℝ)\n" ++
    s!"noncomputable def inputReserve : ℝ := (({r.weight} : ℕ) : ℝ) / (({d} : ℕ) : ℝ)\n" ++
    s!"theorem radiusValues : tolerance = 1/{d} ∧ inputReserve = {r.weight}/{d} := by\n" ++
    "  norm_num [tolerance, inputReserve]\n" ++
    beginBound "renewalFailureBound" s!"\n    (f : Backend candidate) (hu : Bounded s f {u})" ++
    s!"(s.acc f ({q.center}+e) (words x) {q.lut} candidate.n)" ++ endBound ++
    s!"  renewalInput radiusAccepted v s f hu rows {q.window} he\n"
  let some ⟨_,_,some (prec,_)⟩ := r.components | return generic
  if !Tail.supportsStockham r.p prec then return generic
  let t := if table then "coefficients" else "t"
  let lib := if table then "modeledLibrary" else "(t.library candidate)"
  let args := if table then "" else " (t : Stockham.Twiddles)"
  let caps := s!"(finiteAccuracy {t}) transformAllowance componentUnits.le"
  let finite := generic ++ beginBound "finiteRadiusFailureBound" args ++
    s!"({lib}.accumulator s ({q.center}+e) (words x) {q.lut})" ++ endBound ++
    s!"  {lib}.renewal s radiusAccepted v rows\n    {caps} {q.window} he\n"
  if r.p.lowBits != 16 || Tail.switched r.p == 0 then return finite
  let width := if table then "lowWidth nonemptySwitch" else "(by decide +kernel) (by decide +kernel)"
  let args := args ++ " (rows : RowLaws candidate)"
  let finite := finite ++ batchProof r d args lib width caps
  let head := s!"\ntheorem restoredFailureBound (s : Setup candidate){q.args}{args}\n"
  let outcome := fun (ct : String) => "    (Native.keyLaw rows).real {z | ¬ Within\n" ++
    s!"      (Native.phase s (Native.process {lib} s admissible {ct} (words z) {q.lut}))\n" ++
    s!"      (encodeWord {q.result}) tolerance" ++ "} ≤ " ++ s!"1 / 2^{r.bits} :=\n"
  if r.gate.isSome then
    return finite ++ head ++ "    (x y : Native.Cipher)\n" ++
      "    (hx : Within (Native.phase s x) (encodeWord a) tolerance)\n" ++
      "    (hy : Within (Native.phase s y) (encodeWord b) tolerance) :\n" ++
      outcome "(Native.combine gate x y)" ++
      s!"  Native.restores_gate {lib} s admissible gate radiusAccepted {width}\n" ++
      s!"    rows {caps} a b x y hx hy\n"
  return finite ++ head ++
    s!"    (ct : Native.Cipher) (hi : Within (Native.phase s ct) {q.center} inputReserve) :\n" ++
    outcome "ct" ++
    s!"  Native.restores {lib} s admissible radiusAccepted {width}\n" ++
    s!"    rows {caps} {q.window} ct hi\n"

private def generalProof (r : Request) (u : Nat) (caps : Option Tail.MeanCaps) : String :=
  let mean := fun (m : String) => match caps with
    | none => ""
    | some c => s!"    (l : Tail.MeanModel {m} ⟨{c.low},{c.high}⟩)\n"
  let endBound := "} ≤ " ++ s!"1 / 2^{r.bits} :=\n"
  let base := variablesText ++ s!"\ntheorem failureBound (m : Tail.NoiseModel candidate {u} μ)\n" ++ mean "m"
  if r.gate.isSome || r.program.isSome then
    let q := query r
    let name := if caps.isSome then "soundMeanLookup accepted l t" else "soundLookup accepted t"
    let args := if q.args.isEmpty then "" else "   " ++ q.args ++ "\n"
    base ++ args ++ s!"    (t : Lookup m (fun _ => {q.center}) {q.lut}) :\n" ++
      "    μ.real {ω | Tail.decodeWord (t.word ω) ≠ " ++ q.result ++ endBound ++
      s!"  {name} (out := fun _ => {q.result}) (fun _ => {q.window})\n"
  else
    let name := if caps.isSome then "soundMeanExecution accepted l t" else "soundExecution accepted t"
    let result := fun (m : String) => "    (message : Ω → Bool)\n" ++
      s!"    (t : Tail.Execution {m} message) :\n" ++
      "    μ.real {ω | Tail.decodeWord (t.word ω) ≠ message ω" ++ endBound ++ s!"  Tail.{name}\n"
    let run := if caps.isSome then "soundMeanRun accepted t l" else "soundRun accepted t"
    let table := "(m.toFresh.toNoiseModel freshProxy)"
    base ++ result "m" ++
      "\ntheorem runFailureBound (message : Ω → Bool)\n" ++
      s!"    (t : Run candidate {u} μ message)\n" ++ mean "t.noise" ++
      "    : μ.real {ω | Tail.decodeWord (t.rotation ω).word ≠ message ω" ++ endBound ++
      s!"  {run}\n" ++
      (if r.p.inputMSE != r.p.bkSD^2 then "" else
       s!"\ntheorem freshFailureBound (m : Tail.TableModel candidate {u} μ)\n" ++
        mean table ++ result table)

/-- Generated data come from parsed values and a closed list of gates. -/
private def certificate (r : Request) (full : Bool) : String :=
  let p := r.p
  let fields := parameterFields p
  if let .normal o := r.mode then
    let b := Normal.bounds p o r.bits
    let q := query r
    let header := if full then
        "import FormalProof4FHE.TFHE.PBSNormal\nimport FormalProof4FHE.TFHE.PBSGates\nopen MeasureTheory\n"
      else "import FormalProof4FHE.TFHE.PBSNormalCheck\nimport FormalProof4FHE.TFHE.PBSLUT\n"
    let data := header ++ "open FormalProof4FHE.TFHE.PBSCheck\n\n" ++
      "def candidate : Params where\n" ++ fields ++
      s!"def opts : Normal.Options := ⟨{o.calls}, {o.fftVariance}, {o.addressBias}, {o.outputBias}⟩\n" ++
      s!"def caps : Normal.Bounds := ⟨{b.addr}, {b.output}⟩\n" ++
      s!"theorem accepted : Normal.check candidate opts {r.bits} caps = true := by decide +kernel\n" ++
      queryProof r full
    if !full then data else
      data ++ "\nvariable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]\n" ++
      s!"theorem failureBound{q.args} (t : Normal.Run Ω {q.lut} {q.center})\n" ++
      "    (ha : Normal.Envelope μ t.addr (Normal.before candidate opts))\n" ++
      "    (ho : Normal.Envelope μ t.output (Normal.after candidate opts)) :\n" ++
      "    μ.real {ω | Tail.decodeWord (t.word ω) ≠ " ++ q.result ++ "} ≤ " ++
      s!"1 / 2^{r.bits} :=\n  Normal.sound accepted t {q.window} ha ho\n" ++
      "\ntheorem batchFailureBound {tables : Fin opts.calls → LUT} {centers : Fin opts.calls → ℤ}\n" ++
      "    {bits : Fin opts.calls → Bool} (t : ∀ i, Normal.Run Ω (tables i) (centers i))\n" ++
      "    (hw : ∀ i, Window (tables i) (centers i) (bits i))\n" ++
      "    (ha : ∀ i, Normal.Envelope μ (t i).addr (Normal.before candidate opts))\n" ++
      "    (ho : ∀ i, Normal.Envelope μ (t i).output (Normal.after candidate opts)) :\n" ++
      "    μ.real {ω | ∃ i, Tail.decodeWord ((t i).word ω) ≠ bits i} ≤ " ++
      s!"1 / 2^{r.bits} :=\n  Normal.batch_sound accepted t hw ha ho\n"
  else
  let test := match r.mode with
    | .normal _ => ""
    | .mse => s!"check candidate (1/2^{r.bits})"
    | .tail u => s!"Tail.check candidate {r.bits} {u}"
    | .means u c => s!"Tail.checkMeans candidate {r.bits} {u} ⟨{c.low}, {c.high}⟩"
  let search := if r.search.isSome then "import FormalProof4FHE.TFHE.PBSSearch\n" else ""
  let header := search ++ if full then
      "import FormalProof4FHE.TFHE.PBSGates\n" ++
      "import FormalProof4FHE.TFHE.PBSNative\n" ++
      "import FormalProof4FHE.TFHE.PBSTwiddles\nopen MeasureTheory\n"
    else "import FormalProof4FHE.TFHE.PBSLUT\n"
  let endpoints := match r.mode with
    | .tail _ =>
      let u := backendLimit p r.bits r.goal
      let v := Tail.inputLimit p r.bits r.goal
      let k := inputExponent v
      let limit := s!"Tail.inputLimit candidate {r.bits} {r.goalArg}"
      let cutoff := if v > 0 then s!"1 / 2^{k} ≤ {limit} ∧ {limit} < 1 / 2^{k-1}"
        else s!"{limit} = 0"
      let proof := s!"theorem checkedLimits : Tail.limits candidate {r.bits} {u} {r.goalArg} = true := by decide +kernel\n" ++
        s!"theorem inputCutoff : {cutoff} := by decide +kernel\n"
      if !full then proof else
        proof ++ "\ntheorem parameterRange (v : Rat) (units : Nat) :\n" ++
        s!"    Tail.Search.Goal.check {r.goalArg} " ++ "{ candidate with inputMSE := v } " ++ s!"{r.bits} units = true ↔\n" ++
        s!"      0 ≤ v ∧ v ≤ {limit} ∧ units ≤ {u} :=\n" ++
        "  Tail.goal_limits_iff checkedLimits v units\n"
    | _ => ""
  let claim := header ++ "open FormalProof4FHE.TFHE.PBSCheck\n\n" ++
    "def candidate : Params where\n" ++ fields ++ "\n" ++
    s!"theorem accepted : {test} = true := by decide +kernel\n" ++ endpoints
  let claim := claim ++ queryProof r full
  if !full then claim else
  let output := fun u caps => application r u ++ generalProof r u caps
  claim ++ match r.mode with
    | .normal _ => ""
    | .tail u => output u none
    | .means u c => output u (some c)
    | .mse =>
      "\ntheorem failureBound (ts : List Trace) (h : Model candidate ts) :\n" ++
      s!"    (failures candidate.n ts : Rat) ≤ (ts.length : Rat) * (1/2^{r.bits}) :=\n" ++
      "  sound candidate _ ts accepted h\n"

/-- Display the nonnegative diagnostic quantities rounded up, using integer arithmetic. -/
private def upperDecimal (x : Rat) : String :=
  let scale := 10^12
  let k := (x.num.toNat * scale + x.den - 1) / x.den
  let fraction := toString (k % scale)
  toString (k / scale) ++ "." ++ String.ofList (List.replicate (12 - fraction.length) '0') ++ fraction

private def showStage (name : String) (bits : Nat) (radius proxy : Rat) : IO Unit := do
  let status := if Tail.fits bits radius proxy then "within budget"
    else if 1/8 ≤ radius then "rounding allowance exhausts the margin"
    else "insufficient tail margin"
  IO.println s!"{name} radius ≤ {upperDecimal radius}, proxy ≤ {upperDecimal proxy} ({status})"

private def report (r : Request) : IO Unit := do
  let p := r.p
  let scope := match r.mode with
    | .normal o => if o.calls == 1 then "per-bootstrap" else s!"{o.calls} PBS calls, total"
    | _ => "per-bootstrap"
  IO.println s!"{r.profile} {scope} budget 2^(-{r.bits}), ksRows={p.ksRows}, ksBits={p.ksBits}, levels={p.levels}, bgBits={p.bgBits}"
  if r.search.isSome then
    IO.println "Minimum key payloads among decompositions passing the tail test"
  IO.println s!"Key payload in bytes, switching {(keyBytes p).1}, bootstrapping FFT {(keyBytes p).2}"
  if let some g := r.gate then
    let inputs := if r.radius.isSome then "Two bounded operands" else "Two independent fresh inputs"
    IO.println s!"{inputs}, weights {g.form.left} and {g.form.right}, offset {g.form.offset} times 1/8"
  if let some d := r.radius then
    IO.println s!"Input phase reserve {r.weight}/{d}, required output error < 1/{d} of a turn"
    IO.println "Requires independent evaluation-key errors for this call."
    IO.println "The displayed stage radii include the reserves against the 1/8 margins."
  if let some x := r.program then
    let status := if x.accepted then "within margin" else "insufficient table margin"
    IO.println s!"Lookup at center {x.center}, expected {x.expected} ({status})"
  if let some ⟨k,c,d⟩ := r.components then
    if let some (precision,conv) := d then
      IO.println s!"Assumed transform accuracy 2^(-{precision}) under the Fourier.Accurate contract"
      IO.println s!"Assumed integer conversion error ≤ {conv.radius} high torus units"
      if Tail.supportsStockham p precision then
        IO.println "The packed Stockham local error bounds suffice for this shape."
    IO.println s!"Per-coefficient caps, key generation {k}, CMUX {c} high torus units"
  match r.mode with
  | .normal o =>
    let b := Normal.bounds p o r.bits
    IO.println "Assumes Gaussian tail bounds at both margins and the reference variance model."
    IO.println s!"Input variance {p.inputMSE}, IKS {iks p}, modulus switching {address p}"
    IO.println s!"Blind rotation variance {p.n * cmux p}, added FFT variance {o.fftVariance}"
    IO.println s!"Address and output bias allowances in 32-bit units {o.addressBias}, {o.outputBias}"
    if o.fftVariance == 0 then IO.println "No FFT variance included."
    if accepted r then
      IO.println s!"Address tail ≤ {b.addr}, output tail ≤ {b.output}"
      IO.println s!"Conditional batch failure probability ≤ {o.calls * (b.addr + b.output)}"
  | .mse =>
    IO.println s!"Reference estimates, IKS ≤ {upperDecimal (iks p)}, address ≤ {upperDecimal (address p)}, BR ≤ {upperDecimal (p.n * cmux p)}"
    IO.println s!"Input MSE {p.inputMSE}, IKS ≤ {upperDecimal (iksMSE p)}, address ≤ {upperDecimal (addressMSE p)}, BR ≤ {upperDecimal (p.n * cmuxMSE p)}"
    let x := bound p
    let ppm := (x.num.toNat * 1000000 + x.den - 1) / x.den
    IO.println s!"Bound rounded up to parts per million {ppm}"
    IO.println s!"Conditional failure probability ≤ {upperDecimal x}"
  | .tail u =>
    IO.println s!"Conditional row noise, input proxy {p.inputMSE}, backend cap {u} level-1 units per CMUX"
    showStage "Address" r.bits (r.goal.address (Tail.addressRadius p)) (Tail.addressProxy p)
    showStage "Output" r.bits (r.goal.output (Tail.outputRadius p u)) (Tail.outputProxy p)
    if accepted r then
      let v := Tail.inputLimit p r.bits r.goal
      let cap := backendLimit p r.bits r.goal
      if v > 0 then
        let k := inputExponent v
        IO.println s!"Largest accepted power-of-two input proxy 2^(-{k})"
      else IO.println "The extra random input error must be zero."
      IO.println s!"Largest accepted backend phase cap {cap} units per CMUX"
  | .means u c =>
    IO.println s!"Conditional row noise, input proxy {p.inputMSE}, backend cap {u} level-1 units per CMUX"
    IO.println s!"Assumed conditional mean caps per term, low={c.low}, high={c.high} torus units"
    IO.println "The split test doubles each random component and checks half the stage budget."
    let a := Tail.addressDrift p c
    let o := Tail.outputDrift p u c
    showStage "Address rows" (r.bits+1) a (4 * Tail.addressProxy p)
    showStage "Address rounding" (r.bits+1) a (4 * p.n * (Tail.addressSpread p c)^2)
    showStage "Output rows" (r.bits+1) o (4 * Tail.outputProxy p)
    showStage "Output rounding" (r.bits+1) o (4 * p.n * 1025 * (Tail.outputSpread p c)^2)

private def usage : String :=
  "Use scripts/pbs-check [--certificate | --proof | --table-proof | --tfhepp-proof]\n" ++
  "  [--masses file] [--lut entries center expected] stock    (2^(-40), fresh input, primitive laws)\n" ++
  "  [--masses file] stock GATE    (two fresh inputs, joint NAND and XOR bound at 2^(-40))\n" ++
  "  stock-moments    (alternative for setup laws with certified projected moments)\n" ++
  "  stock-key LOW HIGH D    (exact nonzero counts, joint NAND and XOR radius < 1/D at 2^(-40))\n" ++
  "  [--masses file] stock-circuit D (joint|per-gate) INPUTS i,j ...    (shared-key NAND, 42 ≤ D ≤ 86)\n" ++
  "  [--masses file] stock-wide D (joint|per-gate|cone) INPUTS i,j ...    (FringeWide 3,000-gate / cone-cover NAND)\n" ++
  "  [--masses file] stock-reuse D (joint|per-gate) INPUTS i,j ...    (conditional KSK-reuse arbitrary-size NAND)\n" ++
  "  [--masses file] stock-dag D (joint|per-gate|cone|reuse-joint|reuse-per-gate) INPUTS op ...    (2-input gates + not + mux)\n" ++
  "  dag-estimate PROFILE RADIUS BUDGET INPUTS op ...    (general-Params 2-input gates + free not + native HomMUX)\n" ++
  "  [--masses file] stock-chain (self|adjacent) G [D (joint|per-gate)]    (1 through 5517 gates, default 84 per-gate)\n" ++
  "  stock-mask FILE    (check only the 630 post-switch mask words)\n" ++
  "or [--masses file] [--radius D] [--lut entries center expected] followed by one of\n" ++
  "  profile budgetBits inputMSEBits\n" ++
  "  normal [--calls N] [--fft-variance NUM DEN] [--bias ADDRESS OUTPUT] profile budgetBits inputVarianceBits\n" ++
  "  tail profile budgetBits inputProxyBits fftUnits\n" ++
  "  search profile budgetBits inputProxyBits fftUnits\n" ++
  "  means profile budgetBits inputProxyBits fftUnits lowMeanCap highMeanCap\n" ++
  "Use fresh for the nominal fresh level-1 input, or 0 for zero input error.\n" ++
  "For two independent fresh inputs use nand, nor, and, or, xor, xnor, andny, andyn, orny or oryn\n" ++
  "after stock or in place of the input proxy for normal, tail, search or means. Gates use the default table.\n" ++
  "fftUnits accepts a phase cap per CMUX, KEY,CMUX per-coefficient caps, or a transform bound.\n" ++
  "fftD assumes accuracy 2^(-D) and one unit for conversion. rnD requires rounding within\n" ++
  "half a unit at the same accuracy, for example rn45.\n" ++
  "Profiles are tfhepp, python128, tfhepp-full. Append [ksRows ksBits levels bgBits] to override.\n" ++
  "search minimizes both key payloads among passing tail settings and takes no overrides.\n" ++
  "For tail or search, --radius D with D > 8 reserves 1/D per operand and requires output\n" ++
  "error < 1/D. Any requested input proxy is additional. Use fresh independent evaluation-key errors.\n" ++
  "For normal, tail, search or means, --lut takes 2 half-table bits or 1024 bits in coefficient order,\n" ++
  "a signed or unsigned 32-bit input center and the expected output (0 or 1).\n" ++
  "For supported FFT shapes, --table-proof reads 2048 real/imaginary pairs in units of 2^(-107).\n" ++
  "The scripts/pbs-check wrapper also accepts --tfhepp-proof to capture the table locally.\n" ++
  "Either table proof accepts --masses with two lines of exact nonnegative magnitude weights\n" ++
  "for symmetric switching and ring errors, starting at magnitude zero. Do not use samples.\n" ++
  "Example for a single PBS with a 2^(-40) budget\n" ++
  "  scripts/pbs-check search tfhepp 40 fresh rn45"

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println usage
    return 0
  let withTable := args.head? == some "--table-proof"
  let (emit, full, args) := match args with
    | "--certificate" :: rest => (true, false, rest)
    | "--proof" :: rest => (true, true, rest)
    | "--table-proof" :: rest => (true, true, rest)
    | _ => (false, false, args)
  if args == ["stock-moments"] then return ← stockCommand emit full withTable true none none
  if let "stock-key" :: counts := args then return ← keyCommand emit full withTable counts
  if let ["stock-mask", file] := args then
    if withTable then return 2
    return ← maskCommand file emit
  let (massFile, args) := match withTable, args with
    | true, "--masses" :: path :: rest => (some path, rest)
    | _, _ => (none, args)
  if args.head? == some "stock-circuit" || args.head? == some "stock-chain" then
    return ← circuitCommand full withTable args massFile
  if args.head? == some "stock-wide" then
    return ← stockWideCommand full withTable args massFile
  if args.head? == some "stock-reuse" then
    return ← stockReuseCommand full withTable args massFile
  if args.head? == some "stock-dag" then
    return ← stockDagCommand full withTable args massFile
  if args.head? == some "dag-estimate" then
    return ← dagEstimateCommand emit args
  if args == ["stock"] then return ← stockCommand emit full withTable false none massFile
  if let ["stock", name] := args then
    let some g := parseGate name | do
      IO.eprintln "Expected a gate name such as nand or xor after stock."
      return 2
    return ← stockCommand emit full withTable false none massFile (some (name,g))
  if let ["--lut", digits, center, expected, "stock"] := args then
    let some x := parseProgram digits center expected | do
      IO.eprintln "Invalid stock lookup window arguments."
      return 2
    return ← stockCommand emit full withTable false (some x) massFile
  let some request := parseArgs args | do
    IO.eprintln usage
    return 2
  let some r := selectParams request | do
    IO.eprintln "No decomposition passed the tail test for this profile, input and backend."
    IO.eprintln "REJECT"
    return 1
  unless emit do report r
  unless accepted r do
    IO.eprintln "REJECT"
    return 1
  let mut table := none
  if withTable then
    let some ⟨_,_,some (d,_)⟩ := r.components | do
      IO.eprintln "--table-proof requires an FFT budget."
      return 2
    unless Tail.supportsStockham r.p d do
      IO.eprintln "The local Stockham proof does not cover this shape and precision."
      IO.eprintln "REJECT"
      return 1
    let some xs ← readTable | do
      IO.eprintln "Expected 2048 pairs of integers, one per line."
      return 2
    unless checkTable xs do
      IO.eprintln "The table failed the certified grid or accuracy check."
      IO.eprintln "REJECT"
      return 1
    table := some xs
  let masses ← match ← loadMasses massFile r.p with
    | .ok m => pure m
    | .error status => return status
  if emit then
    let imports := (if full && r.radius.isSome then "import FormalProof4FHE.TFHE.PBSBatch\n" else "") ++
      if withTable then "import FormalProof4FHE.TFHE.PBSWordLaw\n" else ""
    let sampling := if withTable then samplerProof r masses else ""
    IO.print (imports ++ certificate r full ++ searchProof r ++ componentProof r full ++
      transformProof r full table ++ sampling ++ radiusProof r full withTable)
  else IO.println "PASS under the stated model assumptions"
  return 0
