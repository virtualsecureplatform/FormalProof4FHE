import FormalProof4FHE.LWE.GSWOneCircularSingleScale

/-! # The single-weight game and the stored-key simulation -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.SingleScale
open GSWSelfKey GSWSampling GSWTranscriptCompiler Reduction

abbrev Blocks (q n m : ℕ) :=
  BatchTranscript (ZMod q) n (n*n) × BatchTranscript (ZMod q) n m

variable {q n m : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))

def source (n m : ℕ) (active : Bool) : ProbComp (Blocks q n m) := do
  let t ← tapes χ n (n*n) m
  let A ← $ᵗ Matrix (Fin n) (Fin m) (ZMod q)
  let x := if active then inject a t else t
  return (x.2.1, A, vecMul (binaryEmbed t.1) A + t.2.2)

variable (C : Compiler (ZMod q) n (n*n) m) (R rounds : ℕ)

def expand (X : Blocks q n m) :=
  NoiseFlooding.flood (UniformInterval.sample q R rounds) (simulate C X).2

theorem law (F : Target q n m) (b : Bool) :
    evalDist (source a χ n m b >>= expand C R rounds) =
      evalDist (tapes χ n (n*n) m >>= fun t ↦ draw F R rounds t.1
        (Reduction.residual C F (if b then inject a t else t))) := by
  simp only [source, bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun t ↦ ?_
  cases b
  · exact shifted C F R rounds t.1 t.2.1 t.2.2
  · exact shifted C F R rounds t.1 (inject a t).2.1 t.2.2

theorem plain_law (F : Target q n m) :
    evalDist (source a χ n m false >>= expand C R rounds) =
      evalDist (LearningWithErrors.distr (binary n (n*n + m) χ) >>= transform C R rounds) := by
  rw [law a χ C R rounds F, normalized C F]
  rfl

variable (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Comp" => Product.compiler g p a read
local notation "Wide" => UniformInterval.sample q R rounds

def observe (X : Blocks q n M) := expand Comp R rounds X >>= liftObserver g n p D

def experiment (b : Bool) := source a χ n M b >>= observe a R rounds g p D

theorem active_le (T E : ℕ) (hb : g.base = 2)
    (hs : ∀ d : Fin g.levels, 2 ^ (d.val - a) * T ≤ 2 ^ a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) (he : E ≤ T) :
    (real g n p Wide >>= D).boolDistAdvantage (experiment a χ R rounds g p D true) ≤
      loss M R rounds (E + 2 ^ a) := by
  let F := target g n p
  let Y := tapes χ n (n*n) M >>= fun t ↦ draw F R rounds t.1 0
  have hy : evalDist (Y >>= liftObserver g n p D) = evalDist (real g n p Wide >>= D) := by
    have h : evalDist Y = evalDist (($ᵗ (Fin n → Bool)) >>= fun s ↦ draw F R rounds s 0) := by
      simp only [Y, tapes, bind_assoc, pure_bind]
      refine evalDist_bind_congr' _ fun s ↦ ?_
      exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _
    rw [SharedRandomness.evalDist_bind_eq_of_evalDist_eq h,
      SharedRandomness.evalDist_bind_eq_of_evalDist_eq (normalized_draw g n p R rounds)]
    simp only [F, bind_assoc, pure_bind]
    rfl
  have hd : tvDist (source a χ n M true >>= expand Comp R rounds) Y ≤
      loss M R rounds (E + 2 ^ a) := by
    unfold tvDist
    rw [law a χ Comp R rounds F]
    change tvDist _ Y ≤ _
    apply tvDist_bind_left_le_const
    intro t ht
    exact good Comp F R rounds _ (inject a t) (residual_bound a g p χ T E hb hs hχ he t ht)
  have hv := (tvDist_bind_right_le (liftObserver g n p D) _ _).trans hd
  rw [tvDist_comm] at hv
  unfold ProbComp.boolDistAdvantage experiment observe
  rw [← probOutput_congr rfl hy, ← bind_assoc]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans hv

theorem plain_eq :
    (experiment a χ R rounds g p D false).boolDistAdvantage (ideal g n p >>= D) =
      LearningWithErrors.realAdvantage (binary n (n*n + M) χ)
        (reduce Comp R rounds (liftObserver g n p D)) := by
  rw [advantage_eq_boolDistAdvantage]
  unfold LearningWithErrors.realExperiment LearningWithErrors.randomExperiment reduce
  rw [show LearningWithErrors.uniformDistr (binary n (n*n + M) χ) =
    ($ᵗ BatchTranscript (ZMod q) n (n*n + M)) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  have hr := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (plain_law a χ Comp R rounds (target g n p)) (liftObserver g n p D)
  have hu := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (uniform Comp R rounds)
    (liftObserver g n p D)
  simp only [bind_assoc] at hr hu
  unfold ProbComp.boolDistAdvantage experiment observe
  rw [probOutput_congr rfl hr, probOutput_congr rfl hu]
  simp [ideal, monad_norm]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.SingleScale
