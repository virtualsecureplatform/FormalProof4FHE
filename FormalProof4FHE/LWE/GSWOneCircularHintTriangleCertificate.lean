import FormalProof4FHE.LWE.GSWOneCircularHintTriangle

/-! # Compiling a modular fit to a signed residual certificate -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Project
open Mixed.Normal

variable {q n r : ℕ} [NeZero q] (X : BatchTranscript (ZMod q) n r)
  (a : Fin n → ℤ) (D : Data n r) (u v : Fin n) (W : ℕ) (t : Triangle n)

def residualWith (X : BatchTranscript (ZMod q) n r) (a : Fin n → ℤ)
    (C : Equation.Certificate n r) (u v : Fin n) (W : ℕ) : Fraction.Tensor n :=
  fun i j ↦ Mixed.residual X C.mixed u v W i j + C.multiplier i * a j

def adjusted (i j : Fin n) :=
  raw X D u v W i j + solve (raw X D u v W) a t i * a j

def construct : Equation.Certificate n r :=
  let R := adjusted X a D u v W t
  ⟨⟨⟨D.digits, fun i ↦ R i i, fun i j ↦ if i < j then -R j i else 0,
      fun i j ↦ if i < j then shiftBy q (R i j + R j i) else 0⟩, D.B⟩,
    solve (raw X D u v W) a t⟩

theorem residual_eq (i j : Fin n) :
    residualWith X a (construct X a D u v W t) u v W i j =
      if i < j then center q (adjusted X a D u v W t i j + adjusted X a D u v W t j i)
      else 0 := by
  simp only [residualWith, Mixed.residual, Fraction.delta, construct]
  rcases lt_trichotomy i j with h|h|h
  · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right (not_lt.mpr h.le), ite_eq_left h,
      ite_eq_left h, reconstruct]
    unfold adjusted raw
    ring
  · subst j
    simp only [ite_true, lt_self_iff_false, ite_false, adjusted, raw]
    ring
  · rw [ite_eq_right h.ne', ite_eq_right (not_lt.mpr h.le), ite_eq_left h,
      ite_eq_right (not_lt.mpr h.le), ite_eq_right (not_lt.mpr h.le)]
    unfold adjusted raw
    ring

theorem total_bound {V B : ℕ} (h : anchors a t)
    (hv : ∀ i, (a i).natAbs ≤ V) (hf : Fits (raw X D u v W) a q B) :
    Gram.total (residualWith X a (construct X a D u v W t) u v W) ≤ n * (n * loss V B) := by
  refine le_trans (b := ∑ _i : Fin n, ∑ _j : Fin n, loss V B)
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) (by simp)
  rw [residual_eq]
  split
  next hij =>
    rw [show adjusted X a D u v W t i j + adjusted X a D u v W t j i =
        discrepancy (raw X D u v W) a (solve (raw X D u v W) a t) i j by
      unfold adjusted discrepancy edge; ring]
    exact fit_bound q _ _ t h hv hf i j hij.ne
  next => exact Nat.zero_le _

def Budget (q E T V B : ℕ) :=
  4 * (q * ((∑ a, Fraction.charge n E (D.digits a)) + ∑ i, ∑ a, (D.B i a).natAbs * E)) +
    n * (n * loss V B) + 4 * (q + n*q) ≤ 4*q*T

theorem valid {V B : ℕ} (h : anchors a t)
    (hv : ∀ i, (a i).natAbs ≤ V) (hf : Fits (raw X D u v W) a q B)
    (z : ℤ) (d E T : ℕ) (hb : Budget D q E T V B) :
    Gram.Valid (Equation.substitute (construct X a D u v W t) z)
      (residualWith X a (construct X a D u v W t) u v W) q d E T := by
  have hr := (Gram.bound_le_total d _).trans (total_bound X a D u v W t h hv hf)
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_left hr _) _) hb

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Project
