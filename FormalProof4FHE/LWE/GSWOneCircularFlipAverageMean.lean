import FormalProof4FHE.LWE.GSWOneCircularSingleHintSecurity

/-! # The random flip identity on a cube with some fixed coordinates -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FlipAverage
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open VertexHint (step flip)

/-! ## Averaging on the cube with a set of fixed zero bits -/

section
variable {n : ℕ}
local notation "Key" => Bits n
local notation "I" => Fin n

variable (U : Finset (Fin n)) (f : Bits n → ℝ)

def clear (x : Key) : Key := fun i ↦ if i ∈ U then false else x i

noncomputable def mean := 𝔼 x, f (clear U x)

noncomputable def neighbor (i : I) := 𝔼 x, f (flip i (clear U x))

def swap (i : I) : Equiv.Perm (Key) :=
  ⟨flip i,flip i,VertexHint.twice i,VertexHint.twice i⟩

theorem outside (i : I) (hi : i ∉ U) : neighbor U f i = mean U f := by
  refine Fintype.expect_equiv (swap i) _ _ fun x ↦ congrArg f ?_
  change flip i (clear U x) = clear U (flip i x)
  funext j
  by_cases hj : j = i <;> simp [VertexHint.flip,clear,hj,hi]

theorem erase_false (i : I) (x : Key) (hx : x i = false) :
    clear (U.erase i) x = clear U x := by
  funext j
  by_cases hj : j = i <;> simp [clear,hj,hx]

theorem erase_true (i : I) (hi : i ∈ U) (x : Key) (hx : x i = true) :
    clear (U.erase i) x = flip i (clear U x) := by
  funext j
  by_cases hj : j = i <;> simp [clear,VertexHint.flip,hj,hx,hi]

theorem same (i : I) (hi : i ∈ U) (x : Key) : clear U (flip i x) = clear U x := by
  funext j
  by_cases hj : j = i <;> simp [clear,VertexHint.flip,hj,hi]

theorem erase (i : I) (hi : i ∈ U) :
    2 * mean (U.erase i) f = mean U f + neighbor U f i := by
  have he : mean (U.erase i) f = 𝔼 x, f (clear (U.erase i) (flip i x)) :=
    (Fintype.expect_equiv (swap i) _ _ fun _ ↦ rfl).symm
  rw [two_mul]
  conv_lhs => rhs; rw [he]
  unfold mean neighbor
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  cases hx : x i with
  | false =>
    rw [erase_false U i x hx,erase_true U i hi (flip i x) (by simp [VertexHint.flip,hx]),same U i hi]
  | true =>
    rw [erase_true U i hi x hx,erase_false U i (flip i x) (by simp [VertexHint.flip,hx]),same U i hi,add_comm]

noncomputable def change (x : Key) := f x - step f x

theorem full_sum (hn' : 0 < n) :
    ∑ i, (mean U f - neighbor U f i) = n * mean U (change f) := by
  have he : mean U (change f) = 𝔼 i, (mean U f - neighbor U f i) := by
    have hn : Nonempty I := by exact ⟨⟨0,by omega⟩⟩
    unfold mean change neighbor step
    rw [Finset.expect_sub_distrib,Finset.expect_sub_distrib,
      Finset.expect_const Finset.univ_nonempty]
    rw [Finset.expect_comm (ι := Key) (κ := I)]
  rw [he,Fintype.expect_eq_sum_div_card,Fintype.card_fin,mul_div_cancel₀ _ (by positivity)]

end

/-! ## Paying for one fewer fixed position by a single random flip -/

section
variable {n : ℕ}
local notation "Key" => Bits n

variable (U : Finset (Fin n)) (f : Bits n → ℝ)

noncomputable def fee := (n:ℝ) / (2*U.card)

theorem fee_le (hu : U.Nonempty) : fee U ≤ n := by
  have h : (1:ℝ) ≤ U.card := by exact_mod_cast Finset.card_pos.mpr hu
  exact div_le_self (by positivity) (by linarith)

theorem gain (hu : U.Nonempty) :
    (𝔼 i : U, (mean U f - mean (U.erase i.val) f)) = fee U * mean U (change f) := by
  have hn : 0 < n := by obtain ⟨i,_⟩ := hu; exact i.pos
  have he : 2 * (∑ i : U, (mean U f - mean (U.erase i.val) f)) = n * mean U (change f) := by
    rw [← full_sum U f hn,← Finset.sum_subtype U (fun _ ↦ Iff.rfl)
      (fun i ↦ mean U f - mean (U.erase i) f), Finset.mul_sum]
    refine (Finset.sum_congr rfl (g := fun i ↦ mean U f - neighbor U f i) ?_).trans ?_
    · intro i hi
      linarith [erase U f i hi]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by rw [outside U f i hi,sub_self]
  have ht : 0 < (U.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hu
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_coe,fee]
  field_simp
  linarith

theorem recurrence (hu : U.Nonempty) :
    mean U f - (𝔼 x, f x) =
      fee U * mean U (change f) + 𝔼 i : U, (mean (U.erase i.val) f - 𝔼 x, f x) := by
  have : Nonempty U := hu.to_subtype
  rw [← gain U f hu,← Finset.expect_add_distrib]
  simp only [sub_add_sub_cancel,Finset.expect_const Finset.univ_nonempty]

noncomputable def mass (x : Key) := 𝔼 y, if clear U y = x then (1:ℝ) else 0

theorem integrate : (∑ x, mass U x * f x) = mean U f := by
  simp only [mass,Finset.expect_mul,← Finset.expect_sum_comm,ite_mul,zero_mul,one_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,mean]

theorem total : ∑ x, mass U x = 1 := by
  simpa [mean] using integrate U (fun _ ↦ 1)

end

end FormalProof4FHE.LWE.GSWOneCircular.FlipAverage
