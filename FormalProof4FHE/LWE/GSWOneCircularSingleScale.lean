import FormalProof4FHE.LWE.GSWOneCircularSecurity

/-! # One noisy product at a single weight for each unordered pair

The intermediate game has two blocks with the same binary secret. Only the
strict upper triangle of the first block carries any quadratic phase.
The second block supplies independent ordinary masks for the stored view. -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.SingleScale
open GSWSelfKey GSWSampling GSWTranscriptCompiler Reduction

variable {q n m : ℕ} [NeZero q] (a : ℕ)

def index (i j : Fin n) : Fin (n*n) := finProdFinEquiv (min i j, max i j)

def signal (s : Fin n → Bool) (c : Fin (n*n)) : ZMod q :=
  let ij := finProdFinEquiv.symm c
  if ij.1 < ij.2 then -(2 ^ a * binaryEmbed s ij.1 * binaryEmbed s ij.2) else 0

omit [NeZero q] in
theorem signal_index (s : Fin n → Bool) (i j : Fin n) (h : i ≠ j) :
    signal (q := q) a s (index i j) = -(2 ^ a * binaryEmbed s i * binaryEmbed s j) := by
  rcases lt_or_gt_of_ne h with h|h
  · simp [index, signal, min_eq_left h.le, max_eq_right h.le, h]
  · simp [index, signal, min_eq_right h.le, max_eq_left h.le, h]
    ring

def read : Product.Builder q n (n*n) :=
  fun X i j ↦ (fun k ↦ -X.1 k (index i j), X.2 (index i j))

abbrev Input (q n m : ℕ) := Tape q n (n*n) m

def inject (t : Input q n m) : Input q n m :=
  (t.1, (t.2.1.1, t.2.1.2 + signal a t.1), t.2.2)

omit [NeZero q] in
theorem exact_pair (s : Fin n → Bool) (A : Matrix (Fin n) (Fin (n*n)) (ZMod q))
    (e : Fin (n*n) → ZMod q) (f : Fin m → ZMod q) (i j : Fin n) (h : i ≠ j) :
    Product.value (binaryEmbed s)
      (read (inject a (s, (A, vecMul (binaryEmbed s) A + e), f)).2.1 i j) +
      2 ^ a * binaryEmbed s i * binaryEmbed s j = e (index i j) := by
  simp only [inject, read, Product.value, Pi.add_apply, signal_index a s i j h, vecMul,
    dotProduct, mul_neg, Finset.sum_neg_distrib]
  abel

variable (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q))
local notation "M" => errorCount g n p

theorem residual_bound (T E : ℕ) (hb : g.base = 2)
    (hs : ∀ d : Fin g.levels, 2 ^ (d.val - a) * T ≤ 2 ^ a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) (he : E ≤ T)
    (t : Input q n M) (ht : t ∈ support (tapes χ n (n*n) M)) :
    ¬bad (Product.compiler g p a read) (target g n p) (E + 2 ^ a) (inject a t) := by
  simp only [tapes, aux, bind_assoc, pure_bind, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at ht
  obtain ⟨s, _, A, _, e, he', f, hf, rfl⟩ := ht
  let t' := inject a (s, (A, vecMul (binaryEmbed s) A + e), f)
  have hm : ¬Product.miss g p a read T t' := by
    rintro ⟨i,j,hij,hbad⟩
    change T < (LatticeCrypto.centeredRepr (Product.value (binaryEmbed s)
      (read t'.2.1 i j) + 2 ^ a * binaryEmbed s i * binaryEmbed s j)).natAbs at hbad
    unfold t' at hbad
    rw [exact_pair a s A e f i j hij] at hbad
    exact hbad.not_ge ((hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply
      _ _ e he' (index i j))).trans he)
  rintro ⟨i, hi⟩
  have hfi := hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f hf i)
  have hc := Product.column_bound g p a read T hb hs t' hm i
  apply hi.not_ge
  refine le_trans (le_of_eq ?_) ((TFHE.NoiseBounds.centeredRepr_add_natAbs_le _ _).trans
    (Nat.add_le_add hfi hc))
  congr 2
  simp only [t', inject, Reduction.residual, Product.compiler, target, vecMul_add, Pi.add_apply,
    Pi.sub_apply, Product.value, vecMul, Matrix.of_apply]
  abel

end FormalProof4FHE.LWE.GSWOneCircular.SingleScale
