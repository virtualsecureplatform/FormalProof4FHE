import FormalProof4FHE.LWE.GSWOneCircularHintGramFamily

/-! # Guessing a rounded linear combination chosen from the helper transcript -/

open Matrix
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Project
open Carry Fraction Product

structure Projection (q r : ℕ) where
  coeff : Fin r → ℤ
  M : ℕ
  W : ℕ
  factor : q = M * W
  budget : ∑ j, (coeff j).natAbs ≤ M

variable {q n r : ℕ} [NeZero q] (s : Fin n → Bool)
  (X : BatchTranscript (ZMod q) n r) (P : Projection q r)

def combine : BatchTranscript (ZMod q) n 1 :=
  (Matrix.of fun i _ ↦ ∑ j, (P.coeff j : ZMod q) * X.1 i j,
    fun _ ↦ ∑ j, (P.coeff j : ZMod q) * X.2 j)

theorem noise (E : ℕ) (he : ∀ j, (error s X j).natAbs ≤ E) :
    (error s (combine X P) 0).natAbs ≤ P.M * E := by
  have h : (combine X P).2 0 - vecMul (GSWSelfKey.binaryEmbed s) (combine X P).1 0 =
      ((∑ j, P.coeff j * error s X j : ℤ) : ZMod q) := by
    simp only [combine, Matrix.of_apply, vecMul, dotProduct, Finset.mul_sum, Int.cast_sum,
      Int.cast_mul, error, ← LatticeCrypto.centeredRepr_intCast, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
  unfold error
  rw [h]
  refine (TFHE.NoiseBounds.centeredRepr_intCast_natAbs_le _).trans
    ((Int.natAbs_sum_le _ _).trans (le_trans ?_ (Nat.mul_le_mul_right E P.budget)))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (he j)

theorem wrap_bound (j : Fin r) :
    (wraps s X j).natAbs ≤ n + 2 := by
  have he : (error s X j).natAbs ≤ q :=
    (LatticeCrypto.centeredRepr_abs_le _).trans (Nat.div_le_self _ _)
  have hq : 0 < q := NeZero.pos q
  have hl (a : ZMod q) : (lift a).natAbs ≤ q := by simpa only [lift, Int.natAbs_natCast] using a.val_lt.le
  have ha : (lin s X j).natAbs ≤ n * q := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _ : Fin n, q) (Finset.sum_le_sum fun i _ ↦ ?_) (by simp)
    cases hi : s i <;> simp [bit, hi, hl]
  apply Nat.le_of_mul_le_mul_left _ hq
  have hw := congrArg Int.natAbs (exact_wraps s X j)
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hw
  rw [hw]
  refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add
    ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add ha (hl _))) he).trans ?_)
  nlinarith

theorem scaled_bound {M W : ℕ} (j : Fin r) (hm : q = M * W) (hM : 0 < M) (E : ℕ)
    (he : (error s X j).natAbs ≤ M * E) :
    (residual s X j M W).natAbs ≤ n + 1 + E := by
  have hb (x : ℤ) : (x % (M : ℤ)).natAbs ≤ M := by
    have := Int.emod_nonneg x (by omega : (M : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < M)
    omega
  have hs : (∑ i, bit s i * (lift (X.1 i j) % (M : ℤ))).natAbs ≤ n * M := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _ : Fin n, M) (Finset.sum_le_sum fun i _ ↦ ?_) (by simp)
    cases hi : s i <;> simp [bit, hi, hb]
  apply Nat.le_of_mul_le_mul_left _ hM
  rw [← Int.natAbs_natCast M, ← Int.natAbs_mul, Int.natAbs_natCast, residual_eq s X j hm]
  refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add
    ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hb _) hs)) he).trans ?_)
  nlinarith

abbrev Ticket (n E : ℕ) := Fin (2*(n+2)+1) × Fin (2*(n+1+E)+1)

def vector (i : Fin n) := lift ((combine X P).1 i 0) / (P.M : ℤ)

def exactSum := ∑ i, bit s i * vector X P i

def guess (E : ℕ) (b : Ticket n E) :=
  lift ((combine X P).2 0) / (P.M : ℤ) + P.W * read (n+2) b.1 + read (n+1+E) b.2

theorem present (E : ℕ) (he : ∀ j, (error s X j).natAbs ≤ E) :
    ∃ b : Ticket n E, guess X P E b = exactSum s X P := by
  have hm : 0 < P.M := Nat.pos_of_mul_pos_right (show 0 < P.M * P.W by rw [← P.factor]; exact NeZero.pos q)
  obtain ⟨x,hx⟩ := represent (wrap_bound s (combine X P) 0)
  obtain ⟨y,hy⟩ := represent (scaled_bound s (combine X P) 0 P.factor hm E (noise s X P E he))
  refine ⟨(x,y), ?_⟩
  simp only [guess, hx, hy, Carry.residual, exactSum, vector]
  ring

open Equation (substitute substitute_entry)
variable (C : Equation.Certificate n r) (u v : Fin n) (W : ℕ)

def remainder : Fraction.Tensor n := fun i j ↦
  Mixed.residual X C.mixed u v W i j + C.multiplier i * vector X P j

omit [NeZero q] in
theorem substitute_form :
    form s (Mixed.residual X (substitute C (exactSum s X P)) u v W) =
    form s (remainder X P C u v W) := by
  have hb (i : Fin n) : bit s i * bit s i = bit s i := by
    cases h : s i <;> simp [bit, h]
  simp only [form, substitute_entry, remainder, mul_add, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hb, exactSum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Project
