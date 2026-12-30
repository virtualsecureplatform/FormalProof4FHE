module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsField
public import FormalProof4FHE.HasteBoots.HayateSwitchShakeScalar
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupPlan
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupPack

@[expose] public section
/-! External iterator and allocation operations on the observations used by Setup.build. The hash, plan and pack calls run their extracted bodies. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Material
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open NativeTranscript (utf8)
open Parameters (limb)
variable (H : Bytes → Digest)


def stageAt (a : Setup) (i : Fin 6) : StageData :=
  ⟨planAt a i,2^depth i,(stage i).samples,(stage i).draws⟩

def stageView (s : StageData) : V :=
  .data 0 fun j =>
    ([view s.plan,.word s.rows,.word s.samples,.word s.draws] : List V)[j]?.getD .empty

def readStage (v : V) : Option StageData := do
  pure ⟨← readPlan (v.field 0),← number (v.field 1),← number (v.field 2),← number (v.field 3)⟩

theorem read_stage (s : StageData) : readStage (stageView s) = some s := rfl

def geometryView (s : Geometry) : V :=
  .data 0 fun j =>
    ([s.k,s.rows,s.rate,s.width,s.samples,s.draws][j]?.map Cell.word).getD .empty

def byte : V → Byte
  | .word n => Fin.ofNat 256 n
  | _ => 0

def asBytes : V → Option Bytes
  | .custom (.bytes xs) => some xs
  | .vector n get => some (List.ofFn fun i : Fin n => byte (get i.val))
  | _ => none

def two (s t : StageData) : V :=
  .vector 2 fun j => if j = 0 then stageView s else stageView t

def stages (ss : List StageData) : V := .custom (.stages ss)
def sched (ss : List Geometry) : V := .custom (.profile ss)
def counts (xs : List ℕ) : V := .custom (.counts xs)
def batches (xs : List (List Goldilocks)) : V := .custom (.batches xs)
def windows (ss : List StageData) : V := .custom (.windows ss)
def hashState (x : Bytes) : V := .custom (.hash x)

abbrev Step := Option (V × State)

def advanceProfile (p : ℕ) (m : State) : Step :=
  match m.slots p with
  | .custom (.profile []) => some (.absent,m)
  | .custom (.profile (g::gs)) => some (.present (geometryView g),m.write p (sched gs))
  | _ => none

def advanceCounts (p : ℕ) (m : State) : Step :=
  match m.slots p with
  | .custom (.counts []) => some (.absent,m)
  | .custom (.counts (x::xs)) => some (.present (.word x),m.write p (counts xs))
  | _ => none

def advanceBatches (p : ℕ) (m : State) : Step :=
  match m.slots p with
  | .custom (.batches []) => some (.absent,m)
  | .custom (.batches (xs::ys)) => some (.present (fields xs),m.write p (batches ys))
  | _ => none

def advanceWindows (p : ℕ) (m : State) : Step :=
  match m.slots p with
  | .custom (.windows (s::t::ss)) => some (.present (two s t),m.write p (windows (t::ss)))
  | .custom (.windows _) => some (.absent,m)
  | _ => none

def update (p : ℕ) (v : V) (m : State) : Step := do
  let .custom (.hash buf) := m.slots p | none
  let x ← asBytes v
  let out ← Shake.append buf x
  pure (.absent,m.write p (hashState out))

def construct (k rate : ℕ) (v : V) (p : ℕ) (m : State) : Step := do
  guard (p = sourceSlot)
  let .data 1 f := v | none
  let width ← number (f 0)
  let (obj,s) ← plan k rate width m.state
  pure (view obj,{m with state := s})

def accumulate (xs : List Goldilocks) (p : ℕ) (m : State) : Step := do
  let .custom (.bytes buf) := m.slots p | none
  let ys ← pack buf xs
  pure (.absent,m.write p (bytes ys))

def pushStage (p : ℕ) (v : V) (m : State) : Step := do
  let .custom (.stages ss) := m.slots p | none
  let s ← readStage v
  pure (.absent,m.write p (stages (ss ++ [s])))

def buildCall (native : Words.FieldOps) : Calls Data SourceWords := fun id args m =>
  match id,args with
  | 0,[.flag role] => (profile role).map fun gs => (sched gs,m)
  | 54,[] => Shake.start.map fun b => (hashState b,m)
  | 55,[.ptr p,v] => update p v m
  | 56,[] => some (stages [],m)
  | 57,[v] | 59,[v] | 63,[v] | 69,[v] | 72,[v] | 17,[v] => some (v,m)
  | 58,[.ptr p] => advanceProfile p m
  | 60,[.word k,.word rate,v,.ptr p] => construct k rate v p m
  | 61,[.custom (.stages ss),.word 2] => some (windows ss,m)
  | 62,[.vector n f] => do
    let xs ← (List.range n).mapM fun j => number (f j)
    some (counts xs,m)
  | 64,[.ptr p] => advanceCounts p m
  | 65,[.ptr p] => advanceWindows p m
  | 66,[.word n] => some (bytes (littleEndian 8 n),m)
  | 67,[.ptr p] => do
    let .custom (.hash buf) := m.slots p | none
    let (d,next,_) ← Shake.finish H buf
    some (.custom (.digest d),m.write p (hashState next))
  | 68,[.custom (.base u)] => some (.word (native.value u),m)
  | 71,[.custom (.fields xs),.word 2048] => some (batches (Blocks.chunks 2047 xs),m)
  | 73,[.ptr p] => advanceBatches p m
  | 74,[.ptr p,v] => pushStage p v m
  | 75,[.custom (.fields xs)] => some (.word xs.length,m)
  | 76,[.word _] => some (bytes [],m)
  | 77,[.custom (.fields xs),.ptr p] => accumulate xs p m
  | _,_ => none

def buildVM : Machine Data SourceWords := ⟨globals,buildCall H Words.fieldModel⟩

def sourceBuildVM : Machine Data SourceWords := ⟨globals,buildCall H Words.fieldSource⟩

theorem sourceBuildVM_eq : sourceBuildVM H = buildVM H := by
  rw [sourceBuildVM,Words.fieldSource_eq]
  rfl

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
