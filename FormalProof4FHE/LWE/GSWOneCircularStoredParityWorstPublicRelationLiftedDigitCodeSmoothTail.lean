import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothHead

/-! # Exact independence of the uniform coordinates of a subset sum -/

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

def tail (A : Rows) (s : U) := ∑ i, if s i then A i else 0

omit [Fintype Y] [NeZero m] in
theorem tail_shift (A : Rows) (s : U) (i : Fin n) (y : Y) :
    tail (A + Pi.single i y) s = tail A s + if s i then y else 0 := by
  have he (j : Fin n) : (if s j then (A + Pi.single i y : Rows) j else 0) =
      (if s j then A j else 0) + if j = i then (if s i then y else 0) else 0 := by
    by_cases hj : j = i
    · subst j; cases s i <;> simp
    simp [hj]
  simp only [tail,he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

omit [NeZero m] in
theorem tail_uniform (s t : U) (hne : s ≠ t) (v : Y) :
    (𝔼 A : Rows, if tail A s - tail A t = v then (1:ℝ) else 0) = 1 / K := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let F := fun A : Rows ↦ if tail A s - tail A t = v then (1:ℝ) else 0
  have he (A : Rows) : ∑ y : Y, F (A + Pi.single i y) = 1 := by
    cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at hi
    · have h (y : Y) : tail A s - (tail A t + y) = v ↔ y = tail A s - tail A t - v := by
        rw [← sub_sub,sub_eq_iff_eq_add,add_comm v,eq_sub_iff_add_eq,eq_comm]
      simp only [F,tail_shift,hs,ht,ite_true,Bool.false_eq_true,ite_false,add_zero,h,
        Finset.sum_ite_eq',Finset.mem_univ]
    have h (y : Y) : tail A s + y - tail A t = v ↔ y = v + tail A t - tail A s := by
      rw [sub_eq_iff_eq_add,add_comm (tail A s),eq_sub_iff_add_eq]
    simp only [F,tail_shift,hs,ht,ite_true,Bool.false_eq_true,ite_false,add_zero,h,
      Finset.sum_ite_eq',Finset.mem_univ]
  have hp (y : Y) : (𝔼 A : Rows, F (A + Pi.single i y)) = 𝔼 A, F A :=
    Fintype.expect_equiv (Equiv.addRight (Pi.single i y)) _ F (fun _ ↦ rfl)
  have h : (𝔼 A : Rows, ∑ y : Y, F (A + Pi.single i y)) = 1 := by
    simp only [he,Finset.expect_const Finset.univ_nonempty]
  rw [Finset.expect_sum_comm] at h
  simp only [hp,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact (eq_div_iff (by positivity : K ≠ 0)).mpr ((mul_comm _ _).trans h)

def sample (e : U → R) (w : Coins) (s : U) := (tail w.1 s,head e w.2 s)

theorem product_law (e : U → R) (s t : U) (hne : s ≠ t) (v : Y × R) :
    (𝔼 w : Coins, if sample e w s - sample e w t = v then (1:ℝ) else 0) =
      (1/K) * matchAt m e s t v.2 := by
  have he (A : Rows) (a : Tape) :
      (if sample e (A,a) s - sample e (A,a) t = v then (1:ℝ) else 0) =
      (if tail A s - tail A t = v.1 then (1:ℝ) else 0) *
        event (head e a s - head e a t) v.2 := by
    simp only [sample,Prod.mk_sub_mk,Prod.ext_iff,event]
    split_ifs <;> simp_all
  rw [← Finset.univ_product_univ,Finset.expect_product]
  simp only [he,← Finset.mul_expect,← Finset.expect_mul,tail_uniform s t hne]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
