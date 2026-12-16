module
public import FormalProof4FHE.HasteBoots.WhirHonestQueryCover
public import FormalProof4FHE.HasteBoots.WhirHonestQueryOutput

@[expose] public section
/-! Completion uses the computed result. False acceptance is always
measured on the supplied claim, including arbitrary incorrect outputs. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQueryBounds
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestQueryInputs (Inputs fixed plans space sources)
open WhirHonestQueryOutput (computed correct)
open WhirHonestQueryCover (cover included Padded size numeric)
open WhirHonestQueryCompletion (Completed)
open WhirHonestQueryRisk (violation)
open WhirHonestSelectedVerifier (wrong)
open WhirHonestQuerySelector (program)
open WhirHonestFixedSampling (commands)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestEarlyRoots (Separate)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout standalone)
open WhirOodBinding (Auxiliary)
open WhirHonestRetryRisk (risk)
open WhirHonestScalarLoss (loss)
open WhirGoldFour (K)
noncomputable section

variable (i : Inputs) {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields i.c.index i.c.k) (v : ℕ → K)

def sampling := risk (commands l (fixed i)) 1 (cover (fixed i) (plans i)).card +
  (commands l (fixed i) : ENNReal) * loss i.c.fuel

theorem compare (first : FirstOnly l) (fuel : 0 < i.c.fuel) :
    law (violation aux l (fixed i) (plans i) (space i) fields) ≤ sampling i l +
      law (wrong (program aux l (fixed i) (plans i) (space i) fields)) :=
  WhirHonestQueryRisk.compare aux l (fixed i) (plans i) (space i) fields first fuel
    (cover (fixed i) (plans i)) (included (fixed i) (plans i))

theorem padded (pad : Padded (fixed i) (plans i))
    (le : commands l (fixed i) * size (fixed i) ≤ 2^127) :
    sampling i l ≤ 1 / 2^128 + (commands l (fixed i) : ENNReal) * loss i.c.fuel :=
  add_le_add (numeric (fixed i) (plans i) pad _ le) le_rfl

def incomplete : Set World := {w | ¬ Completed (fixed i) (plans i) (space i) aux l fields v w}

def failure := incomplete (computed i) aux l fields v

private theorem same_cover :
    cover (fixed (computed i)) (plans (computed i)) = cover (fixed i) (plans i) := by
  unfold cover
  apply congrArg (Finset.biUnion WhirHonestQueryCover.allKeys)
  funext r
  rfl

private theorem same_sampling : sampling (computed i) l = sampling i l := by
  unfold sampling
  rw [same_cover]
  rfl

private theorem same_risk : WhirHonestAdaptiveRisk.risk aux l (fixed (computed i)) =
    WhirHonestAdaptiveRisk.risk aux l (fixed i) := by
  unfold WhirHonestAdaptiveRisk.risk WhirHonestEtaSelector.limit WhirHonestFixedSampling.commands
  rfl

private theorem same_rows (r : Digest) :
    WhirHonestSeedRows.test (fixed (computed i)) (plans (computed i) r) =
      WhirHonestSeedRows.test (fixed i) (plans i r) := rfl

variable (tries : 0 < i.c.attempts) (route : WhirHonestCheckedRoutes.test i.c = true)
    (rows : ∀ r, WhirHonestSeedRows.test (fixed i) (plans i r) = true)
    (fuel : 0 < i.c.fuel) (grind : g = 17 ∨ g = 18)
include tries route rows fuel grind

private theorem supplied (first : FirstOnly l) (sep : Separate l)
    (eq : i.claim.output = WhirPbsRelation.result i.claim) :
    law (incomplete i aux l fields v) ≤
      sampling i l + WhirHonestAdaptiveRisk.risk aux l (fixed i) :=
  WhirHonestQueryCompletion.bound (fixed i) (plans i) (space i) aux l fields v
    tries route (sources i) rows eq fuel (cover (fixed i) (plans i))
    (included (fixed i) (plans i)) grind first sep

theorem completion (first : FirstOnly l) (sep : Separate l) :
    law (failure i aux l fields v) ≤ sampling i l + WhirHonestAdaptiveRisk.risk aux l (fixed i) := by
  unfold failure
  rw [← same_sampling i l,← same_risk i aux l]
  exact supplied (computed i) aux l fields v tries route
    (fun r => (same_rows i r).trans (rows r)) fuel grind first sep (correct i)

theorem single :
    law (failure i aux standalone fields v) ≤ sampling i standalone +
      WhirHonestAdaptiveRisk.risk aux standalone (fixed i) :=
  completion i aux standalone fields v tries route rows fuel grind
    WhirHonestRecipeSelection.single WhirHonestEarlyRoots.single

theorem padded_completion (first : FirstOnly l) (sep : Separate l)
    (pad : Padded (fixed i) (plans i)) (le : commands l (fixed i) * size (fixed i) ≤ 2^127) :
    law (failure i aux l fields v) ≤ 1 / 2^128 +
      (commands l (fixed i) : ENNReal) * loss i.c.fuel + WhirHonestAdaptiveRisk.risk aux l (fixed i) :=
  (completion i aux l fields v tries route rows fuel grind first sep).trans
    (add_le_add (padded i l pad le) le_rfl)

end
end FormalProof4FHE.HasteBoots.WhirHonestQueryBounds
