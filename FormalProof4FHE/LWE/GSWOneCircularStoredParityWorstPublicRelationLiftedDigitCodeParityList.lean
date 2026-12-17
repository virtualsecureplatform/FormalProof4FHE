import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityVote
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # Recovering a large Walsh coefficient from a polynomial list -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Parity (walsh bitSign flipBy)
open Fragile (agreesSign vote_wrong)

variable {n : ℕ}

def dotBit (s x : Prediction.Bits n) := decide (walsh s x = -1)

theorem dot_add (s x y : Prediction.Bits n) :
    dotBit s (Parity.combine x y) = xor (dotBit s x) (dotBit s y) := by
  have he : walsh s (Parity.combine x y) = walsh s x * walsh s y := by
    unfold walsh
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    unfold Parity.combine
    cases s i <;> cases x i <;> cases y i <;> rfl
  rcases Parity.unit s x with hx|hx <;> rcases Parity.unit s y with hy|hy <;>
    norm_num [dotBit,he,hx,hy]

def axis (i : Fin n) : Prediction.Bits n := fun j ↦ decide (j = i)

theorem dot_axis (s : Prediction.Bits n) (i : Fin n) : dotBit s (axis i) = s i := by
  unfold dotBit walsh
  rw [Finset.prod_eq_single i]
  · cases h : s i <;> norm_num [axis,h,bitSign]
  · intro j _ hj
    simp [axis,hj,bitSign]
  simp

def labels (s x : Prediction.Bits n) : Prediction.Bits 1 := fun _ ↦ dotBit s x

theorem grid_labels (s : Prediction.Bits n) (m : ℕ) (r : Prediction.Bits n)
    (a : Fin m → Prediction.Bits n) (i : Fin (2^m)) :
    grid m (labels s r) (labels s ∘ a) i = labels s (grid m r a i) := by
  induction m generalizing r with
  | zero => rfl
  | succ m ih =>
    have he (x y : Prediction.Bits n) :
        Parity.combine (labels s x) (labels s y) = labels s (Parity.combine x y) :=
      funext fun _ ↦ (dot_add s x y).symm
    rw [grid,grid]
    cases halves m i <;> simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply,he] <;>
      exact ih _ _ _

noncomputable def bias (s : Prediction.Bits n) (g : Prediction.Bits n → Bool) :=
  𝔼 x, agreesSign (dotBit s x) (g x)

def restore (s : Prediction.Bits n) (g : Prediction.Bits n → Bool)
    (x : Prediction.Bits n) : Prediction.Bits n :=
  fun i ↦ xor (dotBit s x) (g (Parity.combine (axis i) x))

theorem restore_bias (s : Prediction.Bits n) (g : Prediction.Bits n → Bool) (i : Fin n) :
    (𝔼 x, agreesSign (s i) (restore s g x i)) = bias s g := by
  unfold bias
  rw [← shift_mean (axis i) (fun x ↦ agreesSign (dotBit s x) (g x))]
  apply Finset.expect_congr rfl
  intro x _
  rw [dot_add,dot_axis]
  unfold restore
  cases s i <;> cases dotBit s x <;> cases g (Parity.combine (axis i) x) <;> rfl

noncomputable def decode {m : ℕ} (g : Prediction.Bits n → Bool) (a : Tape n m)
    (l : Tape 1 m) : Prediction.Bits n :=
  fun i ↦ Span.majority m false (fun j ↦ xor (points l j 0)
    (g (Parity.combine (axis i) (points a j))))

theorem list_bound (m : ℕ) (t : ℝ) (ht : 0 ≤ t) (s : Prediction.Bits n)
    (g : Prediction.Bits n → Bool) (hb : 1 ≤ t * bias s g)
    (hd : 2 * (n:ℝ) * t^2 ≤ (2:ℝ)^m) :
    1 ≤ 2 * (𝔼 a : Tape n m, ∑ l : Tape 1 m,
      if s = decode g a l then (1:ℝ) else 0) := by
  refine (grid_word m t ht s (restore s g) (fun i ↦ by rw [restore_bias]; exact hb) hd).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.expect_le_expect
  intro a _
  let l : Tape 1 m := (labels s ∘ a.1,labels s a.2)
  have he : decode g a l = word m (restore s g) a := by
    funext i
    unfold decode word points l
    simp only [grid_labels]
    rfl
  refine le_trans ?_ (Finset.single_le_sum (f := fun y ↦
    if s = decode g a y then (1:ℝ) else 0) (fun _ _ ↦ by split <;> norm_num) (Finset.mem_univ l))
  rw [he]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
