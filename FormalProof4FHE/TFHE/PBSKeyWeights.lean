module

public import FormalProof4FHE.TFHE.PBSGateCheck
public import FormalProof4FHE.TFHE.PBSFreshMask

@[expose] public section

/-! The binary prefix of the level-1 key is the level-0 key.
A zero coefficient removes one term from the phase projection, both for
the decomposition and for the numerical error of the external product. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open Words Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators

noncomputable section

def lowWeight (key : RoundIdx → Bool) : ℕ := ∑ i, (selector (key i)).natAbs

def highWeight (s : Setup stock) : ℕ := ∑ j, (s.highKey j).natAbs

structure FitsKey (l : Gates.Limits) (s : Setup stock) : Prop where
  low : lowWeight s.key ≤ l.low
  high : highWeight s ≤ l.high

theorem all_keys (s : Setup stock) : FitsKey Gates.fixed s := by
  constructor
  · refine (Finset.sum_le_sum (g := fun _ => 1) (fun i _ => ?_)).trans ?_
    · cases h : s.key i <;> decide
    · simp [Gates.fixed, stock, tfhepp]
  · refine (Finset.sum_le_sum (g := fun _ => 1) (fun i _ => ?_)).trans ?_
    · have := abs_le.mp (s.highSmall i)
      omega
    · simp [Index, Gates.fixed]

theorem high_split (s : Setup stock) :
    highWeight s = lowWeight s.key + ∑ i, (s.suffixKey i).natAbs := by
  let f (i : Index) := (s.highKey i).natAbs
  have h := Fin.sum_univ_add (a := copied stock) (b := switched stock) f
  refine h.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_))
  · intro i _
    change (s.highKey (Fin.castAdd (switched stock) i)).natAbs = _
    erw [Setup.highKey, dite_eq_left (show (Fin.castAdd (switched stock) i).val < copied stock from i.isLt)]
    rfl
  · intro i _
    change (s.highKey (Fin.natAdd (copied stock) i)).natAbs = _
    have hh : ¬ (Fin.natAdd (copied stock) i).val < copied stock := by simp
    erw [Setup.highKey, dite_eq_right hh]
    have hr : (⟨(Fin.natAdd (copied stock) i).val - copied stock, by simp⟩ : Fin (switched stock)) =
        i := by apply Fin.ext; simp
    rw [hr]

theorem sum_abs {ι : Type*} [Fintype ι] (f : ι → ℤ) :
    (∑ i, |(f i : ℝ)|) = ((∑ i, (f i).natAbs : ℕ):ℝ) := by
  rw [Nat.cast_sum]
  simp only [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem low_sum (s : Setup stock) :
    (∑ i, |(selector (s.key i):ℝ)|) = lowWeight s.key :=
  sum_abs (fun i => selector (s.key i))

theorem high_sum (s : Setup stock) :
    (∑ i, |(s.highKey i:ℝ)|) = highWeight s :=
  sum_abs s.highKey

variable {s : Setup stock} {l : Gates.Limits}

theorem FitsKey.phase (h : FitsKey l s) (e : Stored) (j : ℤ)
    (small : ∀ b i, |(e b i:ℝ)| ≤ 17) :
    |(Words.projection s.highKey (extend e) j : ℝ)| ≤ l.units := by
  have he (b : Bool) (k : ℤ) : |(extend e b k : ℝ)| ≤ 17 := by
    have hs : |(sign k : ℝ)| = 1 := by exact_mod_cast abs_sign _
    rw [extend, Int.cast_mul, abs_mul, hs, one_mul]
    exact small _ _
  have hh : (highWeight s : ℝ) ≤ l.high := by exact_mod_cast h.high
  simp only [Words.projection, Int.cast_sub, Int.cast_sum, Int.cast_mul]
  refine (abs_sub _ _).trans ((add_le_add (he _ _) ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun i => |(s.highKey i:ℝ)| * 17) ?_))).trans ?_)
  · intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (he _ _) (abs_nonneg _)
  · rw [← Finset.sum_mul, high_sum, Gates.Limits.units]
    push_cast
    linarith

theorem FitsKey.bounded (h : FitsKey l s) (t : Twiddles) :
    Bounded s (backend t s) l.units := by
  let n := (t.library stock).numerical s (stock_accuracy t) stock_caps
  change Bounded s n.backend _
  intro i a old rows j
  have hc := h.phase _ j (n.cmux_bound i a old (n.generated i rows))
  rw [Numerical.backend, extend_add, project_add, Int.cast_add]
  refine ((abs_add_le _ _).trans (add_le_add
    (contribution_le _ (n.key_bound i rows) _ _ _) hc)).trans ?_
  simp

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
