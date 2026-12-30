module
public import FormalProof4FHE.HasteBoots.HayateSwitchTapeBind
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeLive

@[expose] public section
/-! The loop in pack appends one little-endian word per base field
element. The statement holds for arbitrary input and existing buffer
lengths, and hence for each sextic coordinate slice. -/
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

namespace Transcript
open InputIndexedOracle (Byte Input)
open WhirMultiProof (Raw raw array)
open TranscriptFrame (littleEndian sized)
open NativeTranscript (utf8)


def packCall : Calls Data Unit := fun id xs m =>
  match id,xs with
  | 177,[.custom (.limbs ys)] => some (.custom (.limbs ys),m)
  | 178,[.ptr p] =>
    match m.slots p with
    | .custom (.limbs []) => some (.absent,m)
    | .custom (.limbs (x::ys)) => some (.present (.custom (.limb x)),
        m.write p (.custom (.limbs ys)))
    | _ => none
  | 179,[.custom (.limb x)] => some (.word x.val,m)
  | 89,[.word n] => some (.custom (.bytes (littleEndian 8 n)),m)
  | 180,[.ptr p,.custom (.bytes ys)] =>
    match m.slots p with
    | .custom (.bytes buf) => some (.empty,m.write p (.custom (.bytes (buf ++ ys))))
    | _ => none
  | _,_ => none

def packVM : Machine Data Unit := ⟨Code.sexticGlobal,packCall⟩

def packing (buf : Bytes) (xs : List Raw) : Live Data :=
  [(2,Code.borrow Code.pack),(5,.custom (.limbs xs)),(Code.pack.locals.length,.custom (.bytes buf))]

theorem pack_loop (buf : Bytes) (xs : List Raw) :
    Code.Ensures packVM Code.pack 3 (6*xs.length + 2) (packing buf xs) ()
      (some (.absent,.custom (.bytes (buf ++ xs.flatMap raw)),())) := by
  induction xs generalizing buf with
  | nil =>
    rw [List.flatMap_nil,List.append_nil]
    intro b
    rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,← List.append_assoc,List.length_cons,
      show 6*(xs.length+1)+2 = 6+(6*xs.length+2) by omega]
    intro b
    exact (ih (buf ++ raw x)).advance 6 ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def pack (buf : Bytes) (xs : List Raw) : Option Bytes := do
  let (_,.custom (.bytes ys),_) ← Code.mutate packVM Code.pack (2+(6*xs.length+2))
    [.custom (.limbs xs),Code.borrow Code.pack] (.custom (.bytes buf)) () | none
  pure ys

theorem pack_eq (buf : Bytes) (xs : List Raw) :
    pack buf xs = some (buf ++ xs.flatMap raw) := by
  have run : Code.mutate packVM Code.pack (2+(6*xs.length+2))
      [.custom (.limbs xs),Code.borrow Code.pack] (.custom (.bytes buf)) () =
      some (.absent,.custom (.bytes (buf ++ xs.flatMap raw)),()) :=
    (pack_loop buf xs).advance 2 ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [pack,run]
  rfl

end Transcript

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
