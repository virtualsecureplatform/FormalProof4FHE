import FormalProof4FHE.LWE.GSWOneCircularSketch

/-! # An unconditional bound for full-mask observers with additive body access -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Sketch
open GSWSelfKey GSWSampling GSWStoredSecurityView LeftoverHash

variable {q n m : ℕ} [NeZero q] {G : Type} [AddCommGroup G]
  [Fintype G] [DecidableEq G] [SampleableType G]

theorem compare (L : Vec q m →+ G) (hL : Function.Surjective L)
    (F : Bits n → Vec q m) (K : Mask q n m × G → ProbComp Bool) :
    (hashed (hash L F) >>= K).boolDistAdvantage (hashed (hash L 0) >>= K) ≤
      Real.sqrt (Fintype.card G / (2:ℝ)^n) := by
  have hf := distance L F hL
  have hz := distance (n := n) L 0 hL
  rw [tvDist_comm] at hz
  refine (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_bind_right_le K _ _).trans ((tvDist_triangle _ (LeftoverHash.ideal (Seed := Mask q n m) (Output := G)) _).trans ?_))
  exact (add_le_add hf hz).trans (by linarith)

variable (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q))

def signal (s : Bits n) : Vec q (errorCount g n p) :=
  GSWBinaryRandomization.signal (GSWMixedStoredView.shape g n p)
    (GSWMixedStoredView.weight g n p) (binaryEmbed s)

variable (D : Observer g n p) (L : Vec q (errorCount g n p) →+ G) (K : Mask q n (errorCount g n p) → G → ProbComp Bool)

def reads : Prop := ∀ A b,
  evalDist (D (storeTranscript g (A,b))) = evalDist (K A (L b))

def post (x : Mask q n (errorCount g n p) × G) : ProbComp Bool := do
  let e ← ProbComp.sampleIID (errorCount g n p) χ
  K x.1 (x.2 + L e)

omit [Fintype G] [DecidableEq G] [SampleableType G] in
theorem real_law (hd : reads g p D L K) :
    evalDist (real g n p χ >>= D) =
      evalDist (hashed (hash L (signal g p)) >>= post g p χ L K) := by
  refine (SharedRandomness.evalDist_bind_eq_of_evalDist_eq (real_normalized g n p χ) D).trans ?_
  simp only [fixedRealView, GSWBinaryRandomization.realView, hashed, bind_assoc, pure_bind, post]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun A ↦ evalDist_bind_congr' _ fun s ↦
    evalDist_bind_congr' _ fun e ↦ ?_
  rw [hd, map_add]
  rfl

omit [Fintype G] [DecidableEq G] [SampleableType G] in
theorem zero_law (hd : reads g p D L K) :
    evalDist (zero g n p χ >>= D) =
      evalDist (hashed (hash L 0) >>= post g p χ L K) := by
  simp only [zero, LearningWithErrors.distr, binary, embeddedBatchProblem, hashed,
    map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, post]
  refine evalDist_bind_congr' _ fun A ↦ evalDist_bind_congr' _ fun s ↦
    evalDist_bind_congr' _ fun e ↦ ?_
  rw [hd, map_add]
  simp [hash]

theorem advantage_le (hL : Function.Surjective L) (hd : reads g p D L K) :
    advantage g n p χ D ≤ Real.sqrt (Fintype.card G / (2:ℝ)^n) := by
  unfold advantage ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (real_law g p χ D L K hd),
    probOutput_congr rfl (zero_law g p χ D L K hd)]
  exact compare L hL (signal g p) (post g p χ L K)

end FormalProof4FHE.LWE.GSWOneCircular.Sketch
