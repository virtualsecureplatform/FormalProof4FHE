import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothTriangle

/-! # A shift of a random subset sum with arbitrary fixed offsets -/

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

def exchange (i : Fin n) : Equiv.Perm ((Tape) × (Dice)) :=
  let f := fun p : (Tape) × (Dice) ↦ (Function.update p.1 i p.2, p.1 i)
  have h : Function.Involutive f := by intro p; simp [f]
  ⟨f,f,h,h⟩

theorem refresh (i : Fin n) (F : (Tape) → ℝ) :
    (𝔼 a, F a) = 𝔼 a, 𝔼 u : Dice, F (Function.update a i u) := by
  have h := Fintype.expect_equiv (exchange (m := m) i)
    (fun p ↦ F (Function.update p.1 i p.2)) (fun p ↦ F p.1) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at h
  simpa only [Finset.expect_const Finset.univ_nonempty] using h.symm

def head (e : U → R) (a : Tape) (t : U) :=
  e t + ∑ i, if t i then (pad (a i) : R) else 0

omit [NeZero m] in
theorem replace_head (e : U → R) (a : Tape) (t : U) (i : Fin n) (u : Dice) :
    head e (Function.update a i u) t =
      (e t + ∑ j ∈ Finset.univ.erase i, if t j then (pad (a j) : R) else 0) +
        if t i then (pad u : R) else 0 := by
  rw [head,← Finset.sum_erase_add _ _ (Finset.mem_univ i),← add_assoc,Function.update_self]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

noncomputable def matchAt (m : ℕ) [NeZero m] (e : U → R) (s t : U) (v : R) :=
  𝔼 a : Fin n → Fin m × Fin m, event (head e a s - head e a t) v

omit [NeZero m] in
theorem abs_average {X : Type} [Fintype X] (f : X → ℝ) :
    |𝔼 x, f x| ≤ 𝔼 x, |f x| := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,abs_div,
    show |(Fintype.card X:ℝ)| = (Fintype.card X:ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem forward (hm : m ≤ q) (e : U → R) (s t : U) (i : Fin n)
    (hs : s i = true) (ht : t i = false) (z : ℤ) :
    |matchAt m e s t z - matchAt m e s t 0| ≤ (z.natAbs:ℝ) / (m:ℝ)^2 := by
  unfold matchAt
  rw [refresh i,refresh i (fun a : Tape ↦ event (head e a s - head e a t) 0),
    ← Finset.expect_sub_distrib]
  refine (abs_average _).trans ?_
  apply Finset.expect_le Finset.univ_nonempty
  intro a _
  have he (b c v : R) (u : Dice) :
      event (b + pad u - c) v = event (pad u) (c-b+v) := by
    unfold event
    have h : b + pad u - c = v ↔ pad u = c-b+v := by
      rw [sub_eq_iff_eq_add,add_comm b,← eq_sub_iff_add_eq]
      abel
    simp only [h]
  simp only [replace_head,hs,ht,Bool.false_eq_true,ite_true,ite_false,add_zero,he]
  exact pad_shift hm _ z

theorem match_shift (hm : m ≤ q) (e : U → R) (s t : U) (hne : s ≠ t) (z : ℤ) :
    |matchAt m e s t z - matchAt m e s t 0| ≤ (z.natAbs:ℝ) / (m:ℝ)^2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at hi
  · have he (v : R) : matchAt m e s t v = matchAt m e t s (-v) := by
      unfold matchAt
      apply Finset.expect_congr rfl
      intro a _
      rw [← neg_sub (head e a s) (head e a t)]
      simp only [event,neg_inj]
    rw [he,he 0,neg_zero]
    simpa using forward hm e t s i ht hs (-z)
  exact forward hm e s t i hs ht z

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
