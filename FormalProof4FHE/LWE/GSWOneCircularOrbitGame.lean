import FormalProof4FHE.LWE.GSWOneCircularOrbit

/-! # Replacing the pivots by independent residues in the full stored-key game -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Orbit
open GSWSampling GSWSelfKey Restriction GSWStoredSecurityView GSWMixedStoredView Extrapolate

variable {q n d l : ℕ} [NeZero q] (e : Fin d ⊕ Fin l ≃ Fin n)
  (g : GSWGadget.Parameters q) (p : ℕ) (hg : 0 < g.levels)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

def complete (hg : 0 < g.levels) (X : Raw) (z : Pivots q d) : Raw :=
  (X.1, erase e g p hg X.2 + spread e g p z)

theorem actual (X : Raw) :
    complete e g p hg X (extract e g p hg X.2) = X := Prod.ext rfl (restore e g p hg _)

theorem selected (X : Raw) (z : Pivots q d) :
    extract e g p hg (complete e g p hg X z).2 = z := by
  have hh (x y : Sketch.Vec q M) :
      extract e g p hg (x + y) = extract e g p hg x + extract e g p hg y := rfl
  have hs (x y : Sketch.Vec q M) :
      extract e g p hg (x - y) = extract e g p hg x - extract e g p hg y := rfl
  simp only [complete, erase, hh, hs, section_eq, sub_self, zero_add]

theorem translation (X : Raw) (z : Pivots q d) :
    complete e g p hg X (extract e g p hg X.2 + z) = X + (0,spread e g p z) := by
  apply Prod.ext
  · exact (add_zero X.1).symm
  change erase e g p hg X.2 + spread e g p (extract e g p hg X.2 + z) = X.2 + _
  rw [spread_add, ← add_assoc, restore]

def randomize (hg : 0 < g.levels) (D : Observer g n p) : Observer g n p := fun v ↦ do
  let z ← $ᵗ Pivots q d
  liftObserver g n p D (complete e g p hg (readView g (maskingView g v)) z)

theorem stable : Avoid.stable e g p (randomize e g p hg D) := by
  intro a X
  simp only [liftObserver, randomize, readView_storeTranscript, complete,
    ← phase e g p a, invariant]

theorem uniform_law :
    evalDist (ideal g n p >>= randomize e g p hg D) = evalDist (ideal g n p >>= D) := by
  simp only [ideal, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
    randomize, readView_storeTranscript]
  have he (X : Raw) :
      evalDist (($ᵗ Pivots q d) >>= fun z ↦ liftObserver g n p D (complete e g p hg X z)) =
      evalDist (($ᵗ Pivots q d) >>= fun z ↦ liftObserver g n p D (X + (0,spread e g p z))) := by
    let E := Equiv.addLeft (extract e g p hg X.2)
    rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
    simp only [E, Equiv.coe_addLeft, translation]
  refine (evalDist_bind_congr' _ he).trans ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Pivots q d) (by simp)]
  refine evalDist_bind_congr' _ fun z ↦ ?_
  let E := Equiv.addRight ((0,spread e g p z) : Raw)
  exact evalDist_bind_bijective_uniform_cross E E.bijective (liftObserver g n p D)

def test (hg : 0 < g.levels) (D : Observer g n p) :=
  reduce e g p (randomize e g p hg D)

noncomputable def gap (hg : 0 < g.levels) (χ : ProbComp (ZMod q)) (D : Observer g n p) :=
  (real g n p χ >>= D).boolDistAdvantage (real g n p χ >>= randomize e g p hg D)

theorem comparison :
    |advantage g n p χ D - gap e g p hg χ D| ≤
      LearningWithErrors.realAdvantage (binary d M χ) (test e g p hg D) +
      LearningWithErrors.realAdvantage (binary n M χ) (liftObserver g n p D) := by
  rw [test, advantage_eq_boolDistAdvantage, ← zero_advantage]
  change _ ≤ |delta (LearningWithErrors.distr (binary d M χ))
    (LearningWithErrors.uniformDistr (binary d M χ)) (reduce e g p (randomize e g p hg D))| + _
  rw [Avoid.simulate _ _ _ _ _ (stable e g p hg D)]
  unfold delta score gap advantage ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (uniform_law e g p hg D)]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  rw [abs_sub_comm (Pr[= true | zero g n p χ >>= D]).toReal]
  exact abs_sub_le _ _ _

end FormalProof4FHE.LWE.GSWOneCircular.Orbit
