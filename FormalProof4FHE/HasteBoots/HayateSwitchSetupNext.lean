module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsOps
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupWord

@[expose] public section
/-! The file-backed repeat_with closure consumes one canonical little-endian word per invocation. -/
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
open Parameters (limb limb_len)

abbrev SourceWords := List Bytes
abbrev State := Locals Data SourceWords
abbrev Entry := Code.Entry Data SourceWords

/-- A token outside the local slots in all three machines. Its mutable
iterator is carried in the external state through nested calls. -/
def sourceSlot := Code.buildSetup.locals.length

theorem disjoint_slots :
    Code.nextWeight.locals.length ≤ sourceSlot ∧ Code.fromWeights.locals.length ≤ sourceSlot := by
  decide +kernel

def sourcePtr : V := .ptr sourceSlot
def base (x : Goldilocks) : V := .custom (.base x)
def fields (xs : List Goldilocks) : V := .custom (.fields xs)

def nextVM : Machine Data SourceWords :=
  ⟨globals,fun id args m =>
    match id,args with
    | 21,[.ptr p] =>
      if p = sourceSlot then
        match m.state with
        | [] => some (.absent,m)
        | x::xs => some (.present (bytes x),{m with state := xs})
      else none
    | 91,[.data 1 f] => some (f 0,m)
    | 92,[.word x] => some (base (Words.make x : Goldilocks),m)
    | _,_ => (wordCall id args).map (·,m)⟩

def next (xs : SourceWords) :=
  Code.eval nextVM Code.nextWeight 7 [.pair sourcePtr .empty,.absent] xs

theorem next_eq (u : Goldilocks) (xs : SourceWords) :
    next (limb u::xs) = some (base u,xs) := by
  let input : List V := [.pair sourcePtr .empty,.absent]
  let m := Code.before nextVM Code.nextWeight 2 input (limb u::xs)
  have step : Code.invoke nextVM Code.nextWeight 3 input (limb u::xs) =
      Code.resume 5 6 (some ((if (limb u).length = 8 then ok (bytes (limb u)) else error),m)) := rfl
  rw [next,Code.eval,Code.invoke_add _ _ 3 4,step,ite_eq_left (limb_len u)]
  change some (base (TranscriptFrame.fromLittleEndian (limb u) : Goldilocks),xs) = _
  rw [decode_limb]
  exact congrArg (fun z => some (base z,xs)) (gold_eq u)

theorem next_empty : next [] = none := rfl

def collect : ℕ → SourceWords → Option (List Goldilocks × SourceWords)
  | 0,xs => some ([],xs)
  | n+1,xs => do
    let (.custom (.base v),rest) ← next xs | none
    let (us,tail) ← collect n rest
    some (v::us,tail)

theorem collect_eq (us : List Goldilocks) (xs : SourceWords) :
    collect us.length (us.map limb ++ xs) = some (us,xs) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.length_cons,List.map_cons,List.cons_append,collect,next_eq]
    simp only [Bind.bind,Option.bind,base]
    rw [ih]

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
