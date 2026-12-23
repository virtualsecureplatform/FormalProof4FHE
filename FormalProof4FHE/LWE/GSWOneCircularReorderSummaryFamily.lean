import FormalProof4FHE.LWE.GSWOneCircularReorderDensity

/-! # Polynomially many summary values under the same narrow LWE test -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Summary
open Prediction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Extrapolate

variable {d : ℕ → ℕ} (h : ∀ k, d k ≤ dimension k) (D : ∀ k, ViewObserver k)


variable {C : ℕ → Type} [∀ k, DecidableEq (C k)] [∀ k, Fintype (C k)]
  (label : ∀ k, Bits (dimension k) → C k)

noncomputable def remaining (k : ℕ) :=
  change (fresh k) (native k) (publicSamples k) (D k) (Prefix.splitAt (h k)) (label k)

noncomputable def spread (k : ℕ) :=
  rms (fresh k) (native k) (publicSamples k) (D k) (Prefix.splitAt (h k))

theorem decay (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k))) :
    negligible (fun k ↦ ENNReal.ofReal (spread h D k)) := by
  refine decay_of_bound h D hc _ (fun _ ↦ Real.sqrt_nonneg _) ?_
  exact fun k ↦ energy_bound (fresh k) (native k) (publicSamples k) (D k) (Prefix.splitAt (h k))

theorem circular_iff (P : Polynomial ℕ) (hp : ∀ k, Fintype.card (C k) ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining h D label k|) := by
  let x := fun k ↦ score (real (native k) (dimension k) (publicSamples k) (fresh k)) (D k) -
    score (zero (native k) (dimension k) (publicSamples k) (fresh k)) (D k)
  change negligible (fun k ↦ ENNReal.ofReal |x k|) ↔ _
  apply Internal.Shuffle.transfer
  refine negligible_of_le ?_ (negligible_polynomial_mul (decay h D hc) (P+1))
  intro k
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Polynomial.eval_add,Polynomial.eval_one,Nat.cast_add,Nat.cast_one]
  apply ENNReal.ofReal_le_ofReal
  refine (compare (fresh k) (native k) (publicSamples k) (D k)
    (Prefix.splitAt (h k)) (label k)).trans ?_
  have hn : 0 ≤ spread h D k := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine (bound (fresh k) (native k) (publicSamples k) (D k)
    (Prefix.splitAt (h k)) (label k)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have ht : (Fintype.card (C k) : ℝ) ≤ P.eval k := by exact_mod_cast hp k
  nlinarith [Nat.cast_nonneg (α := ℝ) (P.eval k)]

def readBits {n r : ℕ} (idx : Fin r → Fin n) (s : Bits n) : Bits r := s ∘ idx

theorem preserved {n r m : ℕ} (e : Fin m ⊕ Fin (n-m) ≃ Fin n) (idx : Fin r → Fin n)
    (s : Bits n) (π : Equiv.Perm (Fin m)) (hw : weight e (readBits idx) s π ≠ 0)
    (i : Fin r) : s (extend e π (idx i)) = s (idx i) := by
  have he : readBits idx (move e π s) = readBits idx s := by
    by_contra hne
    simp [weight,hne] at hw
  exact congrFun he i

theorem logarithmic (c : ℕ)
    (idx : ∀ k, Fin (Nat.log 2 (k+1) * c) → Fin (dimension k))
    (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost fits D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining fits D (fun k ↦ readBits (idx k)) k|) := by
  refine circular_iff fits D _ ((Polynomial.X+1)^c) ?_ hc
  intro k
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)) c

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Summary
