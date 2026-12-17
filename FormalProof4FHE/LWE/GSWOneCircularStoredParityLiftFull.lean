import FormalProof4FHE.LWE.GSWOneCircularStoredParityDual
import FormalProof4FHE.LWE.GSWOneCircularOrbitGame

/-! # Rebuilding a full stored view for a uniform SIS challenge -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

abbrev Test (j : ℕ) := Columns j → View j → ProbComp Bool
abbrev Solver (j : ℕ) := Columns j → View j → ProbComp (Solution j)

def observe (D : Test k) (v : View k) := do
  let H ← $ᵗ HSeed k
  D (matrix k H v) v

def simulate (D : Test k) (C : Columns k) := do
  let X ← $ᵗ Batch k
  D C (save (rebuild k (sections k) C X))

theorem conditional (D : Test k) (H : HSeed k) (hh : Tensor.Difference.coversAll H) :
    evalDist (do
      let A ← $ᵗ Block k
      let b ← $ᵗ Reduced k
      simulate k D (pack k H A b)) =
    evalDist (U >>= fun v ↦ D (matrix k H v) v) := by
  let F := fun (Y : Image k) (X : Batch k) ↦ D (pack k H Y.1 Y.2) (save X)
  have he := lift_uniform (project k H) (sections k H) (sections_good k H hh) F
  rw [evalDist_bind,← FiniteProduct.evalDist_independent_uniform_product,← evalDist_bind] at he
  simp only [bind_assoc,pure_bind] at he
  simp only [ideal,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind,
    matrix,readView_storeTranscript]
  exact he

noncomputable def loss := Real.sqrt ((modulus k:ℝ)^depth k / 2^rows k)

theorem uniform (D : Test k) :
    (U >>= observe k D).boolDistAdvantage (($ᵗ Columns k) >>= simulate k D) ≤ loss k := by
  let bad := fun H : HSeed k ↦ ¬ Tensor.Difference.coversAll H
  have hb : Pr[bad | $ᵗ HSeed k].toReal ≤ loss k := by
    simpa only [loss,Reduced,Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow] using
      Tensor.Difference.failure bad (fun _ h hn ↦ hn h)
  unfold ProbComp.boolDistAdvantage observe
  rw [← probOutput_congr (rfl : true = true) (independent k (simulate k D)),
    probOutput_congr (rfl : true = true) (evalDist_bind_bind_swap _ _ _)]
  refine le_trans (average_bound _ _ _ bad (le_refl (0:ℝ)) ?_) (by simpa using hb)
  intro H h
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (conditional k D H (not_not.mp h)),sub_self,abs_zero]

def solve (S : Solver k) (C : Columns k) := do
  let X ← $ᵗ Batch k
  S C (save (rebuild k (sections k) C X))

noncomputable def check (S : Solver k) (C : Columns k) (v : View k) :=
  (fun u ↦ decide (Solves k C u)) <$> S C v

theorem check_eq (S : Solver k) :
    checkSolution k (solve k S) = simulate k (check k S) := by
  funext C
  simp only [checkSolution,solve,map_bind,simulate,check]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full
