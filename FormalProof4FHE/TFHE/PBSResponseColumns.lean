module
public import FormalProof4FHE.TFHE.PBSWindowClose
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Response
open Triple.Dormant
/-- All key material except the 16-bit switch masks. -/
abbrev Fixed := Secret × RingTape × RowWords
def attach (k : Fixed) (W : SwitchMasks) : Merge.Key :=
  (k.1,k.2.1,W,k.2.2)

def column (U : SwitchMasks) (j : RoundIdx) : Direction := fun i r l => U i r l j

def basis (j : RoundIdx) : Vector := fun i => if i = j then 1 else 0

theorem columns (U : SwitchMasks) : (∑ j, move (column U j) (basis j)) = U := by
  funext i r l m
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single m]
  · change column U m i r l * basis m m = column U m i r l
    simp [basis]
  · intro a _ ha
    change column U a i r l * basis a m = 0
    simp [basis,Ne.symm ha]
  simp

/-- It suffices to verify invariance under the rank-one generators. -/
theorem invariant {X : Type} (f : SwitchMasks → X)
    (hf : ∀ W d u, f (W + move d u) = f W) (W : SwitchMasks) :
    f W = f 0 := by
  suffices ∀ s : Finset RoundIdx, f (∑ j ∈ s, move (column W j) (basis j)) = f 0 by
    simpa only [columns] using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha,add_comm,hf,ih]
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
