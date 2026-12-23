import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileGrid

/-! # Simultaneous failure of polynomial lists on every erased block -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem union_bound {Y : Type} [Fintype Y] (A : Secret k → Batch k → Prop)
    (B : Y → Secret k → Batch k → Prop)
    (h : ∀ s X, X ∈ support (fixedKey s) → A s X → ∃ y, B y s X) :
    mass k A ≤ ∑ y, mass k (B y) := by
  unfold mass
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro s _
  unfold expectation
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro X _
  rw [← Finset.mul_sum]
  by_cases hx : X ∈ support (fixedKey s)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    by_cases ha : A s X
    · obtain ⟨y,hy⟩ := h s X hx ha
      refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ ?_) (Finset.mem_univ y))
      · simp [ha,hy]
      split <;> norm_num
    rw [ite_eq_right ha]
    exact Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num
  simp [probOutput_eq_zero_of_not_mem_support hx]

def recoverSome {m : ℕ} (F : Fin m → Guess k) (s : Secret k) (X : Batch k) : Prop :=
  ∃ (i : Fin (prime k ^ 2)) (a : Fin m), F a (altered k (grid k i) s (save X)) = s

theorem prime_bounds : scale k ^ 6 < prime k ^ 2 ∧ prime k ^ 2 ≤ (2 * scale k ^ 3)^2 := by
  rw [show 6 = 3 * 2 by decide,pow_mul]
  exact ⟨Nat.pow_lt_pow_left (spec k).2.1 (by decide),Nat.pow_le_pow_left (spec k).2.2 _⟩

theorem list_secure (hl : Hard depth) (B Q : Polynomial ℕ)
    (F : ∀ j, Fin (Q.eval j) → Guess j) (hf : ∀ j i, Fits j (F j i) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (mass j (recoverSome j (F j)))) := by
  obtain ⟨ε,he,hm⟩ := uniform B hl
  let P : Polynomial ℕ := (2 * (Polynomial.X+1)^3)^2 * Q
  refine negligible_of_eventuallyLE ?_ (scaled P he)
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  apply ENNReal.ofReal_le_ofReal
  let U := fun i : Fin (prime j ^ 2) × Fin (Q.eval j) ↦ passes j (F j i.2) (grid j i.1)
  refine (union_bound j _ U ?_).trans ?_
  · rintro s X hx ⟨i,a,ha⟩
    exact ⟨(i,a),passes_of_correct j (F j a) (grid j i) s X hx ha⟩
  have hc : Fintype.card (Fin (prime j ^ 2) × Fin (Q.eval j)) ≤ P.eval j := by
    simp only [Fintype.card_prod,Fintype.card_fin,P,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_ofNat,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ (prime_bounds j).2
  have hpos : 0 ≤ ε j := by
    let z : Guess j := fun _ _ ↦ false
    have hz : Fits j z (B.eval j) := fun _ ↦ (Builds.constant _ false).budget (Nat.zero_le _)
    have hp : 0 < prime j ^ 2 := (Nat.zero_le _).trans_lt (prime_bounds j).1
    refine le_trans ?_ (hm j hj z hz (grid j ⟨0,hp⟩))
    apply Finset.expect_nonneg
    intro s _
    apply Disclosure.Selective.nonneg_mean
    intro X
    split <;> norm_num
  refine (Finset.sum_le_sum (fun i _ ↦ hm j hj (F j i.2) (hf j i.2) (grid j i.1))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hpos

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
