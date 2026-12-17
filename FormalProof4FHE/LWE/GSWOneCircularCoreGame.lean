import FormalProof4FHE.LWE.GSWOneCircularCore

/-! # The hidden triangular input compared with the full stored view -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Core
open GSWSelfKey GSWSampling Recycle Reduction Restriction

variable {q n d l : ℕ} [NeZero q] (e : Fin d ⊕ Fin l ≃ Fin n)
  (a : ℕ) (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (R rounds : ℕ)
local notation "N" => d.choose 2
local notation "M" => errorCount g n p
local notation "C" => compiler e a g p
local notation "Wide" => UniformInterval.sample q R rounds

def block := ($ᵗ (Fin d → Bool)) >>= fun s ↦ draw (internal e g p) R rounds s 0

theorem distance (T E : ℕ) (hb : g.base = 2)
    (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * T ≤ 2 ^ a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) (he : E ≤ T) :
    tvDist (Triangle.source a χ d >>= generate C R rounds) (block e g p R rounds) ≤
      loss M R rounds (N*(E+2^a) + 2^a) + cost N M (Fintype.card (Vec q d)) := by
  simp only [Triangle.source, block, bind_assoc, pure_bind]
  apply tvDist_bind_left_le_const'
  intro s
  unfold tvDist
  conv_lhs => arg 2; rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID N χ) (by simp)]
  apply tvDist_bind_left_le_const
  intro f hf
  have hs' (i : Triangle.Index d) := hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply
    _ _ f hf i)
  exact real_le C (internal e g p) R rounds s _ _ _ (Triangle.small a s f E hs')
    (fun A ↦ compile_bound e s a g p f A T hb hs (fun i ↦ (hs' i).trans he))

variable (D : Observer g n p)

def test (X : BatchTranscript (ZMod q) d N) :=
  generate C R rounds X >>= Restriction.reduce e g p D

noncomputable def gap :=
  (Triangle.source a χ d >>= test e a g p R rounds D).boolDistAdvantage
    (($ᵗ BatchTranscript (ZMod q) d N) >>= test e a g p R rounds D)

theorem block_law :
    evalDist (block e g p R rounds >>= Restriction.reduce e g p D) =
    evalDist (real g n p Wide >>= D) := by
  refine Eq.trans ?_ (full e g p Wide D)
  simp only [block, draw, emit, game, zero_add, bind_assoc, pure_bind]

theorem uniform_law :
    evalDist (($ᵗ BatchTranscript (ZMod q) d M) >>= Restriction.reduce e g p D) =
    evalDist (ideal g n p >>= D) := by
  have hu := Restriction.uniform e g p (pure 0) D
  unfold LearningWithErrors.randomExperiment at hu
  rw [show LearningWithErrors.uniformDistr (binary d M (pure (0 : ZMod q))) =
    ($ᵗ BatchTranscript (ZMod q) d M) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _] at hu
  exact hu

theorem comparison (T E : ℕ) (hb : g.base = 2)
    (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * T ≤ 2 ^ a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) (he : E ≤ T) :
    |advantage g n p Wide D - gap e a g p χ R rounds D| ≤
      (loss M R rounds (N*(E+2^a) + 2^a) + cost N M (Fintype.card (Vec q d))) +
      (cost N M (Fintype.card (Col q d)) +
        LearningWithErrors.realAdvantage (binary n M Wide) (liftObserver g n p D)) := by
  have hr := (tvDist_bind_right_le (Restriction.reduce e g p D) _ _).trans
    (distance e a g p χ R rounds T E hb hs hχ he)
  rw [tvDist_comm] at hr
  have hu := (tvDist_bind_right_le (Restriction.reduce e g p D) _ _).trans
    (uniform_le C R rounds)
  rw [← zero_advantage]
  refine (SingleScale.compare_five _ _ _ (ideal g n p >>= D) _).trans
    (add_le_add ?_ (add_le_add ?_ le_rfl))
  · unfold ProbComp.boolDistAdvantage test
    rw [← probOutput_congr rfl (block_law e g p R rounds D)]
    rw [bind_assoc] at hr
    exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans hr
  · unfold ProbComp.boolDistAdvantage test
    rw [← probOutput_congr rfl (uniform_law e g p D)]
    rw [bind_assoc] at hu
    exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans hu

end FormalProof4FHE.LWE.GSWOneCircular.Core
