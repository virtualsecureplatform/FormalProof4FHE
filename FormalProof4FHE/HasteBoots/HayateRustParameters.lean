module
public import FormalProof4FHE.HasteBoots.HayateRustLayout
public import FormalProof4FHE.HasteBoots.HayateParameterBytes

@[expose] public section
/-!
# Serialization of the typed verifier parameters

Keep the bincode format switch local to each call site. The Goldilocks
elements use their eight stored bytes in both formats. The matrix
serializes its BatchFold option only when the marker is present.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustParameters
noncomputable section

open InputIndexedOracle (Input)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian)
open HayatePayload (ordinal)
open HayateParameterBytes (integer domain geometry)
open HayateParameterLog (modulus innerInput liftedInput)
open HayateDigestLog (matrixInput)
open WhirParameters (WhirSchedule)
open HayateRustCalls
open HayateRustLayout (Profile words Matches)

set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

variable {α : Type}
def raw (a : Input) : Value α := .bytes (a.map Fin.val)

def contents (v : Value α) : Input :=
  match v with
  | .bytes bs => bs.map fun n => ⟨n % 256,Nat.mod_lt _ (by decide)⟩
  | _ => []

theorem contents_raw (a : Input) : contents (raw (α := α) a) = a := by
  induction a with
  | nil => rfl
  | cons b bs ih =>
    change (⟨b.val % 256,Nat.mod_lt _ (by decide)⟩ : Fin 256) :: contents (raw (α := α) bs) = _
    exact congrArg₂ List.cons (Fin.ext (Nat.mod_eq_of_lt b.isLt)) ih

def vector (v : Value α) (write : Nat → Input) : Input :=
  match v with
  | .fields xs => ordinal xs.length ++ xs.flatMap (fun a => write a.num)
  | _ => []

def numbers (fixed : Bool) (v : Value α) : Input :=
  match v with
  | .fields xs => integer fixed xs.length ++ xs.flatMap (fun a => integer fixed a.num)
  | _ => []

def standard (fixed : Bool) (v : Value α) : Input :=
  integer fixed (v.get 0).num ++ integer fixed (v.get 1).num ++
  numbers fixed (v.get 2) ++ numbers fixed (v.get 3) ++ numbers fixed (v.get 4) ++
  integer fixed (v.get 5).num ++ littleEndian 8 (v.get 6).num ++
  integer fixed (v.get 7).num ++ integer fixed (v.get 8).num

def raised (fixed : Bool) (v : Value α) : Input :=
  [(v.get 0).num,(v.get 1).num,(v.get 2).num].flatMap (integer fixed) ++
    standard fixed (v.get 3) ++ integer fixed (v.get 4).num

def nested (v : Value α) : Input :=
  if v.tag = 0 then [0] ++ standard false (v.get 0)
  else [1] ++ raised false (v.get 0)

def packed (v : Value α) : Input :=
  ordinal (v.get 0).num ++ ordinal (v.get 1).num ++ ordinal (v.get 2).num ++
  HayateProfileBytes.text (contents (v.get 3)) ++ ordinal (v.get 4).num ++
  vector (v.get 5) (littleEndian 8) ++
  (if (v.get 6).tag = 0 then [0] else [1]) ++ nested (v.get 7) ++
  (if (v.get 8).tag = 0 then [] else [1])

def ordinaryHash (v : Value α) :=
  HayateProfileBytes.text (contents (v.get 0)) ++
    (HayateProfileBytes.text (contents (v.get 1)) ++ ordinal (v.get 2).num ++ standard false (v.get 3))

def liftedHash (v : Value α) :=
  contents (v.get 0) ++ (littleEndian 8 (contents (v.get 1)).length ++
    contents (v.get 1) ++ littleEndian 8 (v.get 2).num ++ raised true (v.get 3))

def matrixHash (v : Value α) := matrixInput (packed v)
def scheduleValue (s : WhirSchedule) : Value α :=
  .fields [.word s.numVars,.word (2^s.logBlowup),words s.foldingFactors,words s.domainShifts,
    words s.queries,.word s.finalVars,.word (domain s).val,.word 0,.word 0,.fields []]

def liftValue (s : WhirSchedule) : Value α :=
  .fields [.word (s.numVars+3),.word 3,.word 8,scheduleValue s,.word 0]

def matrixParams (prof : Profile) (b opened : Bool) : Value α :=
  let s := geometry prof b opened
  let dims := if b then s.numVars else s.numVars-3
  .fields [.word dims,.word 8,.word 3,raw modulus,.word 6,words HayateProfileBytes.products,
    .flag false,if b then .variant 1 [liftValue s] else .variant 0 [scheduleValue s],
    if opened then .variant 1 [.fields []] else .variant 0 []]

def ordinaryTuple (v : Value α) : Value α :=
  .fields [raw (utf8 "HasteBoots WHIR parameters v1"),raw modulus,.word 6,v]

def liftedTuple (v : Value α) : Value α :=
  .fields [raw (utf8 "HasteBoots LiftWHIR params v1"),raw modulus,.word 6,v]

theorem compatible (p : Profile) (b : Bool) :
    Matches p b (scheduleValue (α := α) (geometry p b true)) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
  exact ZMod.natCast_zmod_val (domain (geometry p b true))

theorem numbers_words (fixed : Bool) (xs : List Nat) :
    numbers fixed (words (α := α) xs) = HayateParameterBytes.sequence fixed xs := by
  simp only [numbers, words, HayateParameterBytes.sequence, List.length_map, List.flatMap_map]
  rfl

theorem standard_value (fixed : Bool) (s : WhirSchedule) :
    standard fixed (scheduleValue (α := α) s) = HayateParameterBytes.whir fixed s := by
  change integer fixed s.numVars ++ integer fixed (2^s.logBlowup) ++
    numbers fixed (words (α := α) s.foldingFactors) ++ numbers fixed (words (α := α) s.domainShifts) ++
    numbers fixed (words (α := α) s.queries) ++ integer fixed s.finalVars ++
    littleEndian 8 (domain s).val ++ integer fixed 0 ++ integer fixed 0 = _
  rw [numbers_words,numbers_words,numbers_words]
  rfl

theorem raised_value (fixed : Bool) (s : WhirSchedule) :
    raised fixed (liftValue (α := α) s) = HayateParameterBytes.liftBody fixed s := by
  exact congrArg (fun z => [s.numVars+3,3,8].flatMap (integer fixed) ++ z ++ integer fixed 0)
    (standard_value (α := α) fixed s)
theorem ordinary_value (s : WhirSchedule) :
    ordinaryHash (ordinaryTuple (scheduleValue (α := α) s)) =
      innerInput (HayateParameterBytes.whir false s) := by
  change HayateProfileBytes.text (contents (raw (α := α) (utf8 "HasteBoots WHIR parameters v1"))) ++
    (HayateProfileBytes.text (contents (raw (α := α) modulus)) ++ ordinal 6 ++
      standard false (scheduleValue (α := α) s)) = _
  rw [contents_raw,contents_raw,standard_value]
  rfl

theorem lifted_value (s : WhirSchedule) :
    liftedHash (liftedTuple (liftValue (α := α) s)) =
      liftedInput (HayateParameterBytes.liftBody true s) := by
  change contents (raw (α := α) (utf8 "HasteBoots LiftWHIR params v1")) ++
    (littleEndian 8 (contents (raw (α := α) modulus)).length ++ contents (raw (α := α) modulus) ++
      littleEndian 8 6 ++ raised true (liftValue (α := α) s)) = _
  rw [contents_raw,contents_raw,raised_value]
  rfl

theorem product_bytes :
    vector (words (α := α) HayateProfileBytes.products) (littleEndian 8) =
      HayateProfileBytes.words (littleEndian 8) := by
  simp only [vector,words,List.length_map,List.flatMap_map,HayateProfileBytes.count]
  rfl

theorem nested_value (s : WhirSchedule) (b : Bool) :
    nested (α := α) (if b then .variant 1 [liftValue s] else .variant 0 [scheduleValue s]) =
      (if b then [1] ++ HayateParameterBytes.liftBody false s
       else [0] ++ HayateParameterBytes.whir false s) := by
  cases b
  · exact congrArg (fun z : Input => [0] ++ z) (standard_value (α := α) false s)
  · exact congrArg (fun z : Input => [1] ++ z) (raised_value (α := α) false s)

theorem matrix_value (p : Profile) (b opened : Bool) :
    matrixHash (matrixParams (α := α) p b opened) =
      matrixInput (HayateParameterBytes.matrix p b opened) := by
  apply congrArg matrixInput
  let s := geometry p b opened
  let dims := if b then s.numVars else s.numVars-3
  change ordinal dims ++ ordinal 8 ++ ordinal 3 ++
    HayateProfileBytes.text (contents (raw (α := α) modulus)) ++ ordinal 6 ++
    vector (words (α := α) HayateProfileBytes.products) (littleEndian 8) ++
    [0] ++ nested (α := α) (if b then .variant 1 [liftValue s] else .variant 0 [scheduleValue s]) ++
    (if ((if opened then .variant 1 [.fields []] else .variant 0 []) : Value α).tag = 0
       then [] else [1]) = _
  rw [contents_raw, product_bytes, nested_value, List.append_assoc (ordinal dims)]
  cases opened <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustParameters
