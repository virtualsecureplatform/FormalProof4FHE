import FormalProof4FHE.LWE.GSWOneCircularTriangle

/-! # Fresh stored GSW from a triangular table with no ordinary input rows -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle
open GSWSelfKey Recycle Reduction TFHE.NoiseBounds GSWSampling

variable {n q : ℕ} [NeZero q] (a : ℕ) (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (R rounds : ℕ)
local notation "N" => n.choose 2
local notation "M" => errorCount g n p
local notation "C" => Product.compiler g p a read
local notation "Wide" => UniformInterval.sample q R rounds

def source (n : ℕ) : ProbComp (BatchTranscript (ZMod q) n (n.choose 2)) := do
  let s ← $ᵗ (Fin n → Bool)
  let e ← ProbComp.sampleIID (n.choose 2) χ
  let A ← $ᵗ Table (Vec q n) (n.choose 2)
  pure (encode (binaryEmbed s) A (e + signal (q := q) a s))

theorem compile_bound (T E : ℕ) (hb : g.base = 2)
    (hs : ∀ d : Fin g.levels, 2 ^ (d.val - a) * T ≤ 2 ^ a) (he : E ≤ T)
    (s : Fin n → Bool) (e : Vec q N)
    (hf : ∀ i, (LatticeCrypto.centeredRepr (e i)).natAbs ≤ E) (A : Table (Vec q n) N) :
    ¬bad C (target g n p) (2^a) (s, encode (binaryEmbed s) A (e + signal (q := q) a s), 0) := by
  let t : Tape q n N M := (s, encode (binaryEmbed s) A (e + signal (q := q) a s), 0)
  have hm : ¬Product.miss g p a read T t := by
    rintro ⟨i,j,hij,hbad⟩
    have hx : Product.value (binaryEmbed s) (read t.2.1 i j) +
        2 ^ a * binaryEmbed s i * binaryEmbed s j = e (slot i j hij) := by
      simp only [t, read, dite_eq_left hij, encode, batch, Product.value, Pi.add_apply,
        signal_slot a s i j hij, vecMul, dotProduct, mul_neg, Finset.sum_neg_distrib]
      abel
    exact hbad.not_ge (hx ▸ (hf (slot i j hij)).trans he)
  rintro ⟨i, hi⟩
  have hc := Product.column_bound g p a read T hb hs t hm i
  apply hi.not_ge
  refine le_trans (le_of_eq ?_) hc
  congr 2
  simp only [t, Reduction.residual, Product.compiler, target, vecMul_add, Pi.add_apply,
    Pi.sub_apply, Product.value, vecMul, Matrix.of_apply, Pi.zero_apply]
  abel

theorem distance (T E : ℕ) (hb : g.base = 2)
    (hs : ∀ d : Fin g.levels, 2 ^ (d.val - a) * T ≤ 2 ^ a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) (he : E ≤ T) :
    tvDist (source a χ n >>= generate C R rounds)
      (($ᵗ (Fin n → Bool)) >>= fun s ↦ draw (target g n p) R rounds s 0) ≤
      loss M R rounds (N*(E+2^a) + 2^a) + cost N M (Fintype.card (Vec q n)) := by
  simp only [source, bind_assoc, pure_bind]
  apply tvDist_bind_left_le_const'
  intro s
  unfold tvDist
  conv_lhs => arg 2; rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID N χ) (by simp)]
  apply tvDist_bind_left_le_const
  intro e he'
  have hf (i : Index n) := hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply
    _ _ e he' i)
  exact real_le C (target g n p) R rounds s _ _ _ (small a s e E hf)
    (compile_bound a g p T E hb hs he s e hf)

variable (D : Observer g n p)

def test (X : BatchTranscript (ZMod q) n N) :=
  generate C R rounds X >>= liftObserver g n p D

noncomputable def gap := (source a χ n >>= test a g p R rounds D).boolDistAdvantage
  (($ᵗ BatchTranscript (ZMod q) n N) >>= test a g p R rounds D)

theorem comparison (T E : ℕ) (hb : g.base = 2)
    (hs : ∀ d : Fin g.levels, 2 ^ (d.val - a) * T ≤ 2 ^ a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) (he : E ≤ T) :
    |advantage g n p Wide D - gap a g p χ R rounds D| ≤
      (loss M R rounds (N*(E+2^a) + 2^a) + cost N M (Fintype.card (Vec q n))) +
      (cost N M (Fintype.card (Col q n)) +
        LearningWithErrors.realAdvantage (binary n M Wide) (liftObserver g n p D)) := by
  have hr := (tvDist_bind_right_le (liftObserver g n p D) _ _).trans
    (distance (n := n) a g p χ R rounds T E hb hs hχ he)
  rw [tvDist_comm] at hr
  have hu := (tvDist_bind_right_le (liftObserver g n p D) _ _).trans
    (uniform_le C R rounds)
  have h := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (normalized_draw g n p R rounds) D
  rw [← zero_advantage]
  refine (SingleScale.compare_five _ _ _ (ideal g n p >>= D) _).trans
    (add_le_add ?_ (add_le_add ?_ le_rfl))
  · unfold ProbComp.boolDistAdvantage test
    rw [probOutput_congr rfl h]
    simp only [bind_assoc, pure_bind]
    simp only [bind_assoc] at hr
    exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans hr
  · unfold ProbComp.boolDistAdvantage test ideal
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    simp only [bind_assoc] at hu
    exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans hu

end FormalProof4FHE.LWE.GSWOneCircular.Triangle
