import FormalProof4FHE.LWE.GSWOneCircularMaskTransportMixFamily

/-! # The public subset condition depends only on symmetric off-diagonal errors -/

open Matrix
open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Mix
open Restriction Prediction GSWSelfKey GSWSampling Layer

variable {q d n : ℕ}

theorem two (x : Fin d → ZMod q) (i k : Fin d) (h : i ≠ k) :
    (∑ a, binaryEmbed (bits {i,k}) a * x a) = x i + x k := by
  have he : (Finset.univ.filter fun a ↦ a ∈ ({i,k} : Finset (Fin d))) = {i,k} := by
    ext; simp
  simp only [bits, binaryEmbed, decide_eq_true_eq, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter, he, Finset.sum_insert (by simp [h] : i ∉ ({k} : Finset (Fin d))),
    Finset.sum_singleton]

theorem evaluate (X : Fin d → Fin d → ZMod q) (i k : Fin d) (h : i ≠ k) :
    (∑ a, binaryEmbed (bits {i,k}) a * dotProduct (binaryEmbed (bits {i,k})) (X a)) =
      X i i + X i k + (X k i + X k k) := by
  rw [two _ i k h]
  unfold dotProduct
  rw [two _ i k h, two _ i k h]

variable [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (e : Block.Pool.LayoutAt d n) (A : Table q d p) (W : Choices d p (errorCount g n p))
local notation "M" => errorCount g n p

def defect (j : Fin M) (i k : Fin d) :=
  row (source g p) (fun _ ↦ W) A j i k - target g p e j i k

def symm (j : Fin M) (i k : Fin d) := defect g p e A W j i k + defect g p e A W j k i

def residual (j : Fin M) (S : Finset (Fin d)) :=
  phase (source g p) (fun _ ↦ W) A j (bits S) - internal e g p (bits S) j

theorem pair (j : Fin M) (i k : Fin d) (h : i ≠ k) :
    residual g p e A W j {i,k} = symm g p e A W j i k +
      defect g p e A W j i i + defect g p e A W j k k := by
  rw [residual, ← target_phase, phase, evaluate _ i k h, evaluate _ i k h]
  unfold symm defect
  abel

def entry (j : Fin M) (t i k : Fin d) :=
  symm g p e A W j i k - symm g p e A W j i t - symm g p e A W j k t

theorem reduced (j : Fin M) (t i k : Fin d) (hi : i ≠ t) (hk : k ≠ t) (hik : i ≠ k) :
    Fit.reduced (residual g p e A W j) t i k =
      entry g p e A W j t i k - (defect g p e A W j t t + defect g p e A W j t t) := by
  rw [Fit.reduced, pair _ _ _ _ _ _ _ _ hik, pair _ _ _ _ _ _ _ _ hi,
    pair _ _ _ _ _ _ _ _ hk, entry]
  abel

def Check (L : ℕ) :=
  ∀ j, d = 0 ∨ ∃ (t : Fin d) (c : ZMod q), ∀ i k, i ≠ t → k ≠ t → i ≠ k →
    magnitude (entry g p e A W j t i k - c) ≤ L / 12

theorem check_iff (L : ℕ) : Check g p e A W L ↔ Accept g p e L A W := by
  unfold Check Accept
  refine forall_congr' fun j ↦ or_congr Iff.rfl ?_
  let b := defect g p e A W j
  change _ ↔ ∃ t c, ∀ i k, i ≠ t → k ≠ t → i ≠ k →
    magnitude (Fit.reduced (residual g p e A W j) t i k - c) ≤ L / 12
  constructor
  · rintro ⟨t,c,h⟩
    refine ⟨t,c - (b t t + b t t),fun i k hi hk hik ↦ ?_⟩
    rw [reduced _ _ _ _ _ _ _ _ _ hi hk hik, sub_sub_sub_cancel_right]
    exact h i k hi hk hik
  · rintro ⟨t,c,h⟩
    refine ⟨t,(b t t + b t t) + c,fun i k hi hk hik ↦ ?_⟩
    have ht := h i k hi hk hik
    rw [reduced _ _ _ _ _ _ _ _ _ hi hk hik, sub_sub] at ht
    exact ht

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Mix
