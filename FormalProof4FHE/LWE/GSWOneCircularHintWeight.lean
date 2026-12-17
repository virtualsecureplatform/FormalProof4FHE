import FormalProof4FHE.LWE.GSWOneCircularHintTriangleFamily

/-! # What one guessed Hamming weight can remove from the mixed residual -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Project.Weight
open Carry Mixed.Normal

variable {n : ℕ} (s : Fin n → Bool)

def weight := ∑ i, bit s i

theorem present : ∃ z : Fin (n+1), (z.val : ℤ) = weight s := by
  have hb (i : Fin n) : 0 ≤ bit s i ∧ bit s i ≤ 1 := by
    cases h : s i <;> simp [bit,h]
  have hl : 0 ≤ weight s := Finset.sum_nonneg fun i _ ↦ (hb i).1
  have hu : weight s ≤ (n:ℤ) := by
    refine le_trans (b := ∑ _i : Fin n, (1:ℤ)) (Finset.sum_le_sum fun i _ ↦ (hb i).2) (by simp)
  exact ⟨⟨(weight s).toNat, by omega⟩, by simp [hl]⟩

theorem invariant (σ : Equiv.Perm (Fin n)) : weight (s ∘ σ) = weight s :=
  Equiv.sum_comp σ (fun i ↦ bit s i)

variable {q r : ℕ} [NeZero q] (X : BatchTranscript (ZMod q) n r)
  (C : Equation.Certificate n r) (u v : Fin n) (W : ℕ)

omit [NeZero q] in
theorem substitute_form :
    Fraction.form s (Mixed.residual X (Equation.substitute C (weight s)) u v W) =
    Fraction.form s (residualWith X 1 C u v W) := by
  have hb (i : Fin n) : bit s i * bit s i = bit s i := by
    cases h : s i <;> simp [bit, h]
  simp only [Fraction.form, Equation.substitute_entry, residualWith, mul_add, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hb, weight,
    Finset.mul_sum, Pi.one_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

variable (R : Fraction.Tensor n) (t : Triangle n)

def contrast (i j : Fin n) :=
  edge R i j - edge R t.p i - edge R t.p j - estimate R t

def Close (q B : ℕ) :=
  ∀ i j, i ≠ t.p → j ≠ t.p → i ≠ j →
    ∃ z : ℤ, (contrast R t i j - (q:ℤ)^2*z).natAbs ≤ B

theorem necessary {q B : ℕ} (hf : Fits R 1 q B) : Close R t q (6*B) := by
  obtain ⟨c,hc⟩ := hf
  intro i j hi hj hij
  obtain ⟨a,ha⟩ := hc i j hij
  obtain ⟨b,hb⟩ := hc t.p i hi.symm
  obtain ⟨d,hd⟩ := hc t.p j hj.symm
  obtain ⟨e,he⟩ := hc t.a t.b t.ab
  obtain ⟨f,hf⟩ := hc t.p t.a t.pa
  obtain ⟨g,hg⟩ := hc t.p t.b t.pb
  refine ⟨a-b-d-e+f+g, ?_⟩
  let err := fun i j z ↦ discrepancy R 1 c i j - (q:ℤ)^2*z
  rw [show contrast R t i j - (q:ℤ)^2*(a-b-d-e+f+g) =
    err i j a - err t.p i b - err t.p j d - err t.a t.b e + err t.p t.a f + err t.p t.b g by
      simp only [contrast, estimate, err, discrepancy, Pi.one_apply]
      ring]
  unfold err
  omega

theorem sufficient {q B : ℕ} (h : Close R t q B) : Fits R 1 q (B+1) := by
  refine ⟨solve R 1 t, ?_⟩
  intro i j hij
  by_cases hi : i = t.p
  · subst i
    refine ⟨0, ?_⟩
    simp only [discrepancy, solve, ite_true, ite_eq_right hij.symm, Pi.one_apply]
    ring_nf
    omega
  by_cases hj : j = t.p
  · subst j
    refine ⟨0, ?_⟩
    simp only [discrepancy, solve, ite_true, ite_eq_right hij, Pi.one_apply, edge]
    ring_nf
    omega
  obtain ⟨z,hz⟩ := h i j hi hj hij
  refine ⟨z, ?_⟩
  rw [show discrepancy R 1 (solve R 1 t) i j = contrast R t i j + estimate R t % 2 by
    simp only [discrepancy, solve, ite_eq_right hi, ite_eq_right hj, Pi.one_apply, contrast]
    omega]
  omega

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Project.Weight
