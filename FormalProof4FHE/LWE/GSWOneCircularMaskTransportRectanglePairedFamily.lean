import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectanglePaired

/-! # A two-sided linear cutoff on disagreement at the reusable native parameters -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired
open Prediction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Tangent.Clique

variable {n l : ℕ} (e : Fin l ⊕ Fin l ≃ Fin n)

theorem split_iff (w : Bits n × Bits n) (i : Fin l) :
    i ∈ splitPairs e w ↔
      ¬(e (.inl i) ∈ Shared.disagreement w ↔ e (.inr i) ∈ Shared.disagreement w) := by
  rw [splitPairs,Shared.disagreement,Finset.mem_filter]
  simp only [Shared.disagreement,halves,Parity.first,Parity.second,Parity.combine,
    Finset.mem_filter,Finset.mem_univ,true_and]
  cases w.1 (e (.inl i)) <;> cases w.2 (e (.inl i)) <;>
    cases w.1 (e (.inr i)) <;> cases w.2 (e (.inr i)) <;> decide

theorem split_bound (w : Bits n × Bits n) (P : Finset (Fin n))
    (hp : ∀ i ∈ splitPairs e w, e (.inl i) ∈ P ∨ e (.inr i) ∈ P) :
    (splitPairs e w).card ≤ P.card := by
  let f (i : Fin l) := if e (.inl i) ∈ P then e (.inl i) else e (.inr i)
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    unfold f
    split
    · assumption
    next h => exact (hp i hi).resolve_left h
  intro i _ j _ he
  unfold f at he
  split_ifs at he <;> simpa using e.injective he

theorem both (w : Bits n × Bits n) :
    (splitPairs e w).card ≤ (Shared.disagreement w).card ∧
    (splitPairs e w).card + (Shared.disagreement w).card ≤ n := by
  constructor
  · refine split_bound e w _ fun i hi ↦ ?_
    have hh := (split_iff e w i).mp hi
    tauto
  have hc := split_bound e w (Shared.disagreement w)ᶜ (by
    intro i hi
    have hh := (split_iff e w i).mp hi
    simp only [Finset.mem_compl]
    tauto)
  have hu := Finset.card_le_univ (Shared.disagreement w)
  rw [Finset.card_compl,Fintype.card_fin] at hc
  rw [Fintype.card_fin] at hu
  omega

def half (k : ℕ) := sourceDimension k * scale k ^ 2

def matching (k : ℕ) : Fin (half k) ⊕ Fin (half k) ≃ Fin (dimension k) :=
  finSumFinEquiv.trans (finCongr (by rw [← two_mul]; exact Interaction.size k))

theorem room (k : ℕ) : sourceDimension k * (scale k * scale k) ≤ dimension k := by
  rw [← sq]
  have hs := Interaction.size k
  omega

variable (D : ∀ k, ViewObserver k)

def trial (k : ℕ) :=
  test (matching k) (room k) (Interaction.fits k) (native k) (publicSamples k) (D k)
    (Nat.sqrt (scale k)) (scale k)

noncomputable def remainder (k : ℕ) :=
  -((-1:ℝ)^scale k * surviving (matching k) (room k) (native k) (publicSamples k) (fresh k) (D k)
    (Nat.sqrt (scale k)) (scale k))

theorem circular_iff
    (hc : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (trial D) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remainder D k|) := by
  have hw := Restriction.wide_negligible (r := sourceDimension) (trial D) hc
  simp_rw [← Direct.origin]
  apply Internal.Shuffle.transfer
  let P : Polynomial ℕ := 2 * (2 * (2 * (Polynomial.X + 1) + 1))^2 * (2 * (2 * (Polynomial.X + 1) + 1))
  refine negligible_of_le ?_ (negligible_polynomial_mul hw P)
  intro k
  have hp : P.eval k = 2 * (Sides.factor (scale k))^2 * Sides.factor (scale k) := by simp [P, Sides.factor, scale]
  have hs : Nat.sqrt (scale k) ≤ scale k := by
    have h := Nat.sqrt_le' (scale k)
    nlinarith
  have he : Sides.factor (Nat.sqrt (scale k)) ≤ Sides.factor (scale k) := by
    unfold Sides.factor
    omega
  rw [remainder, bound (matching k) (room k) (Interaction.fits k) _ _ _ _ _ _
    (Nat.sqrt_le' _) (Nat.sqrt_pos.mpr (scale_pos k)) le_rfl,hp, ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  exact_mod_cast Nat.mul_le_mul_right (Sides.factor (scale k))
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left he 2))

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired
