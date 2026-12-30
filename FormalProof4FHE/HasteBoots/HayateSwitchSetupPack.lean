module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsField
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupNext
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeLive

@[expose] public section
/-! Execute the setup packer, accumulating canonical Goldilocks bytes in its borrowed buffer. -/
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
open Parameters (limb)

def packCall (native : Words.FieldOps) : Calls Data Unit := fun id xs m =>
  match id,xs with
  | 111,[.custom (.fields ys)] => some (.custom (.fields ys),m)
  | 112,[.ptr p] =>
    match m.slots p with
    | .custom (.fields []) => some (.absent,m)
    | .custom (.fields (x::ys)) => some (.present (.custom (.base x)),
        m.write p (.custom (.fields ys)))
    | _ => none
  | 68,[.custom (.base x)] => some (.word (native.value x),m)
  | 66,[.word n] => some (.custom (.bytes (littleEndian 8 n)),m)
  | 113,[.ptr p,.custom (.bytes ys)] =>
    match m.slots p with
    | .custom (.bytes buf) => some (.empty,m.write p (.custom (.bytes (buf ++ ys))))
    | _ => none
  | _,_ => none

def packVM : Machine Data Unit := ⟨globals,packCall Words.fieldModel⟩

def sourcePackVM : Machine Data Unit := ⟨globals,packCall Words.fieldSource⟩

theorem sourcePackVM_eq : sourcePackVM = packVM := by
  rw [sourcePackVM,Words.fieldSource_eq]
  rfl

def packing (buf : Bytes) (xs : List Goldilocks) : Live Data :=
  [(2,Code.borrow Code.setupPack),(5,.custom (.fields xs)),(Code.setupPack.locals.length,.custom (.bytes buf))]

theorem pack_loop (buf : Bytes) (xs : List Goldilocks) :
    Code.Ensures packVM Code.setupPack 3 (6*xs.length + 2) (packing buf xs) ()
      (some (.absent,.custom (.bytes (buf ++ xs.flatMap limb)),())) := by
  induction xs generalizing buf with
  | nil =>
    rw [List.flatMap_nil,List.append_nil]
    intro b
    rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,← List.append_assoc,List.length_cons,
      show 6*(xs.length+1)+2 = 6+(6*xs.length+2) by omega]
    intro b
    exact (ih (buf ++ limb x)).advance 6 ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def pack (buf : Bytes) (xs : List Goldilocks) : Option Bytes := do
  let (_,.custom (.bytes ys),_) ← Code.mutate sourcePackVM Code.setupPack (2+(6*xs.length+2))
    [.custom (.fields xs),Code.borrow Code.setupPack] (.custom (.bytes buf)) () | none
  pure ys

theorem pack_eq (buf : Bytes) (xs : List Goldilocks) :
    pack buf xs = some (buf ++ xs.flatMap limb) := by
  have run : Code.mutate packVM Code.setupPack (2+(6*xs.length+2))
      [.custom (.fields xs),Code.borrow Code.setupPack] (.custom (.bytes buf)) () =
      some (.absent,.custom (.bytes (buf ++ xs.flatMap limb)),()) :=
    (pack_loop buf xs).advance 2 ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [pack,sourcePackVM_eq,run]
  rfl

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
