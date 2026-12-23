import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothEnergy

/-! # Statistical shift bound against observers of all coefficients -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open TFHE.NoiseBounds LatticeCrypto
variable {q m n : ℕ} [NeZero m]
local notation "R" => ZMod q
local notation "U" => Prediction.Bits n
local notation "Tape" => Fin n → Fin m × Fin m
local notation "Dice" => Fin m × Fin m

variable {Y : Type} [AddCommGroup Y] [Fintype Y]
local notation "K" => (Fintype.card Y : ℝ)
local notation "Rows" => Fin n → Y
local notation "Coins" => (Fin n → Y) × (Fin n → Fin m × Fin m)

variable [NeZero q]
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (square_mean)

omit [NeZero m] [NeZero q] in
theorem expect_square {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (𝔼 x, f x)^2 ≤ 𝔼 x, (f x)^2 := by
  let _ : SampleableType X := SampleableType.ofFintype X
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    ← SquaredBias.expectation_uniform_eq_sum_div,← SquaredBias.expectation_uniform_eq_sum_div]
  exact square_mean _ _

omit [NeZero m] [NeZero q] [AddCommGroup Y] [Fintype Y] in
theorem point_eval (S : Finset Y) (F : Y → ℝ) (x : Y) (h : x ∈ S) :
    ∑ z ∈ S, point x z * F z = F x := by
  rw [Finset.sum_eq_single_of_mem x h]
  · simp [point]
  exact fun z _ hn ↦ by simp [point,Ne.symm hn]

omit [NeZero m] in
theorem observed (e : U → R) (v : Y × R) (w : Coins) (F : Y × R → ℝ)
    (hf : ∀ y, |F y| ≤ 1) (S : Finset (Y × R))
    (hs : ∀ s, sample e w s ∈ S ∧ sample e w s + v ∈ S) :
    (𝔼 s, (F (sample e w s) - F (sample e w s + v)))^2 ≤
      (S.card:ℝ) * ∑ x, imbalance e v w x ^ 2 := by
  have he (s : U) : F (sample e w s) - F (sample e w s + v) =
      ∑ x ∈ S, changeAt v (sample e w s) x * F x := by
    simp only [changeAt,sub_mul,Finset.sum_sub_distrib,
      point_eval S F _ (hs s).1,point_eval S F _ (hs s).2]
  simp only [he,Finset.expect_sum_comm,← Finset.expect_mul]
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (f := fun x ↦ imbalance e v w x ^ 2) (fun _ _ _ ↦ sq_nonneg _))
  apply Finset.sum_le_sum
  intro x _
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2)

noncomputable def gap (e : U → R) (v : Y × R) (F : (Coins) → Y × R → ℝ) :=
  𝔼 w, 𝔼 s, (F w (sample e w s) - F w (sample e w s + v))

theorem statistical_bound (hm : m ≤ q) (e : U → R) (b : Y) (z : ℤ)
    (F : (Coins) → Y × R → ℝ) (hf : ∀ w y, |F w y| ≤ 1)
    (S : Finset R) (hs : ∀ (a : Tape) s, head e a s ∈ S ∧ head e a s + (z:R) ∈ S) :
    gap e (b,(z:R)) F ^ 2 ≤
      (S.card:ℝ) * (2*K / (2:ℝ)^n + 2 * (z.natAbs:ℝ) / (m:ℝ)^2) := by
  unfold gap
  refine (expect_square (fun w : Coins ↦ 𝔼 s, (F w (sample e w s) - F w (sample e w s + (b,(z:R)))))).trans ?_
  refine (Finset.expect_le_expect (s := Finset.univ) (fun w _ ↦ observed e
    (b,(z:R)) w (F w) (hf w) (Finset.univ ×ˢ S) (fun s ↦
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,(hs w.2 s).1⟩,
       Finset.mem_product.mpr ⟨Finset.mem_univ _,(hs w.2 s).2⟩⟩))).trans ?_
  rw [← Finset.mul_expect,Finset.card_product,Finset.card_univ,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left (energy_bound hm e b z) (by positivity : 0 ≤ K * S.card)).trans_eq ?_
  have hk : 0 < K := by positivity
  field_simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
