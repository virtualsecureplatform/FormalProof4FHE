module
public import FormalProof4FHE.HasteBoots.HayateSwitchDrawFrame
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedWeights

@[expose] public section
/-! The public dimensions used by the extracted requests. The
typed channels are reindexings of the flat field vector, and the
ordered elements of a point are one contiguous chunk. -/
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

namespace Linked
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model


theorem point_size (a : Setup) : ∀ j, 0 < (P a j).m ∧
    0 < (P a j).m * (P a j).t ∧ (P a j).m * (P a j).t < 2^64 := by
  simp only [P,plan]
  decide +kernel

theorem batch_size (ids : (P a j).Draws) :
    (P a j).t + (picks ids).card + 1 < 2^64 := by
  have small : ∀ i, (P a i).t + (P a i).count + 1 < 2^64 := by
    simp only [P,plan]
    decide +kernel
  have le : (picks ids).card ≤ (P a j).count := picks_card ids
  exact lt_of_le_of_lt (by omega) (small j)

theorem get_map {X Y : Type} (f : Feed) (r : Response → Option X) (e : X → Y) (d : Digest) :
    f.get (fun xs => (r xs).map e) d = (f.get r d).map e :=
  Sampling.map_or e _ _

def copyChunks (m : ℕ) (xs : List K) : Slot a :=
  (ofList (fun v => (vector v).cell)
    (List.ofFn (fun i : Fin (xs.length / m) => segment xs m i))).cell

theorem copyChunks_eq (v : Fin ((P a j).t * (P a j).m) → K) :
    copyChunks (a := a) (P a j).m (List.ofFn v) =
      (points (a := a) (j := j) (pointLayout _ _ v)).cell := by
  have chunk (i : Fin (P a j).t) : segment (List.ofFn v) (P a j).m i =
      List.ofFn (pointLayout _ _ v i) := by
    unfold segment
    apply congrArg _
    funext l
    rw [pointLayout_at,List.getElem?_ofFn,← point_offset i l,
      dite_eq_left (finProdFinEquiv (i,l)).isLt]
    rfl
  unfold copyChunks
  rw [List.length_ofFn,Nat.mul_div_cancel _ (point_size a j).1]
  simp_rw [chunk]
  have chunkMap := List.map_ofFn (f := pointLayout _ _ v) (g := List.ofFn)
  simp only [Function.comp_def] at chunkMap
  rw [← chunkMap,ofList_map]
  rfl

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
