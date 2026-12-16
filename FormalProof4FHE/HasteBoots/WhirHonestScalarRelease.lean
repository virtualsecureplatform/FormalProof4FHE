module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarAllowance
public import FormalProof4FHE.HasteBoots.WhirHonestScalarRisk

@[expose] public section
/-! Discharge the selected scalar tests on both tables in the accepted wire report. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestScalarRelease
open WhirHonestWireRelease (result)
open WhirSharedMachine (history)
open WhirRepresentative (step)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (program)
open WhirHonestAdaptiveWire (select)
open WhirHonestQueryState (collectState)
open MeasureTheory
open WhirHonestOuterTransfer (limit)
open WhirHonestQueryRule (verifier)
open WhirHonestWireIndex (changeFixed room)
open WhirHonestWireBudget (Guarded)
open WhirHonestWireRun (Matched)
open WhirHonestScalarSelection (Selected)
open WhirHonestFixedSampling (commands)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestAdaptivePlan (value)
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open NativeRootMessage (Digest)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

variable (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

def Report (w : World) :=
  let _ := u.base.nz
  let pre := collectState u recipes space aux l fields
  let st := answer pre w
  let z := WhirHonestQueryPhases.read u recipes space fields st.1
  let joint := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre
    (select u recipes space fields posL posR)
  ∃ a p o, value (WhirHonestWireRun.selectedRaw u recipes space fields st) w = some (a,p,o) ∧
    (history (step u.base.k) u.base.budget joint w).1 = .inr (some (a,p,o)) ∧
    result u posL posR z st.2 joint w a p o

private theorem applyTests (pre : OracleProgram.Program WhirHonestQueryState.State) (w : World) :
  let _ := u.base.nz
  let st := answer pre w
  let z := WhirHonestQueryPhases.read u recipes space fields st.1
  let joint := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre
    (select u recipes space fields posL posR)
  WhirHonestScalarSelection.Tests u joint z w →
  (∃ a p o, value (WhirHonestWireRun.selectedRaw u recipes space fields st) w = some (a,p,o) ∧
    (history (step u.base.k) u.base.budget joint w).1 = .inr (some (a,p,o)) ∧
    (WhirHonestMainProtection.Rounds u joint z w → result u posL posR z st.2 joint w a p o)) →
  ∃ a p o, value (WhirHonestWireRun.selectedRaw u recipes space fields st) w = some (a,p,o) ∧
    (history (step u.base.k) u.base.budget joint w).1 = .inr (some (a,p,o)) ∧
    result u posL posR z st.2 joint w a p o := by
  intro inst st z joint tests
  rintro ⟨a,p,o,raw,hit,finish⟩
  exact ⟨a,p,o,raw,hit,finish ⟨.inr tests.1,.inr tests.2⟩⟩

theorem release (w : World) (first : FirstOnly l)
    (matched : Matched u recipes space aux l fields posL posR w)
    (guard : Guarded u recipes space aux l fields posL posR w)
    (tests : Selected u recipes space aux l fields posL posR w) :
    Report u recipes space aux l fields posL posR w := by
  exact applyTests u recipes space fields posL posR (collectState u recipes space aux l fields) w tests
    (WhirHonestWireReport.release u recipes space aux l fields posL posR w first matched guard)

def Accepted (w : World) :=
  ∃ (hl : 0 < u.base.gl) (hr : 0 < u.base.gr),
    Report (changeFixed (limit u l) u) recipes (room (limit u l) u recipes space)
      aux l fields hl hr w

theorem unrounded (first : FirstOnly l)
    (hq : limit u l ≤ 2^46) (hn : limit u l * u.base.n ≤ 2^140) :
    ∃ e : Set World, law e ≤
      WhirHonestWireBudget.allowance (limit u l)
        ((commands l u : ENNReal) * WhirHonestScalarLoss.loss u.base.fuel) ∧
      ∀ w ∉ e, value (verifier u recipes space aux l fields) w ≠ none →
        Accepted u recipes space aux l fields w := by
  obtain ⟨e,cost,good⟩ := WhirHonestScalarRisk.unrounded u recipes space aux l fields first hq hn
  refine ⟨e,cost,?_⟩
  intro w out hit
  obtain ⟨hl,hr,matched,guard,tests⟩ := good w out hit
  exact ⟨hl,hr,release (changeFixed (limit u l) u) recipes (room (limit u l) u recipes space)
    aux l fields hl hr w first matched guard tests⟩

theorem selected (first : FirstOnly l)
    (hq : limit u l ≤ 2^46) (hn : limit u l * u.base.n ≤ 2^140) :
    ∃ e : Set World, law e ≤
      1 / 2^80 + (commands l u : ENNReal) * WhirHonestScalarLoss.loss u.base.fuel ∧
      ∀ w ∉ e, value (verifier u recipes space aux l fields) w ≠ none →
        Accepted u recipes space aux l fields w := by
  obtain ⟨e,cost,good⟩ := unrounded u recipes space aux l fields first hq hn
  exact ⟨e,cost.trans (WhirHonestWireBudget.price _ hq _),good⟩

/-- With standalone rows the first commitment contains only the auxiliary row. -/
theorem standalone (hq : limit u WhirHonestLayout.standalone ≤ 2^46)
    (hn : limit u WhirHonestLayout.standalone * u.base.n ≤ 2^140) :
    law {w | value (verifier u recipes space aux WhirHonestLayout.standalone fields) w ≠ none ∧
      ¬ Accepted u recipes space aux WhirHonestLayout.standalone fields w} ≤
      1 / 2^80 + (commands WhirHonestLayout.standalone u : ENNReal) *
        WhirHonestScalarLoss.loss u.base.fuel := by
  obtain ⟨e,cost,good⟩ := selected u recipes space aux WhirHonestLayout.standalone fields
    WhirHonestRecipeSelection.single hq hn
  refine (measure_mono ?_).trans cost
  intro w fail
  by_contra out
  exact fail.2 (good w out fail.1)

/-- Eight candidate words per scalar suffice for the original report budget.
The four coefficients share the eight words. -/
theorem eight (first : FirstOnly l) (hq : limit u l ≤ 2^46)
    (hn : limit u l * u.base.n ≤ 2^140) (fuel : 8 ≤ u.base.fuel) :
    law {w | value (verifier u recipes space aux l fields) w ≠ none ∧
      ¬ Accepted u recipes space aux l fields w} ≤ 1 / 2^80 := by
  obtain ⟨e,cost,good⟩ := unrounded u recipes space aux l fields first hq hn
  have le : commands l u ≤ limit u l := by unfold limit; omega
  refine (measure_mono ?_).trans (cost.trans (WhirHonestScalarAllowance.price _ _ _ hq le fuel))
  intro w fail
  by_contra out
  exact fail.2 (good w out fail.1)

theorem standaloneEight (hq : limit u WhirHonestLayout.standalone ≤ 2^46)
    (hn : limit u WhirHonestLayout.standalone * u.base.n ≤ 2^140) (fuel : 8 ≤ u.base.fuel) :
    law {w | value (verifier u recipes space aux WhirHonestLayout.standalone fields) w ≠ none ∧
      ¬ Accepted u recipes space aux WhirHonestLayout.standalone fields w} ≤ 1 / 2^80 :=
  eight u recipes space aux WhirHonestLayout.standalone fields WhirHonestRecipeSelection.single hq hn fuel

end
end FormalProof4FHE.HasteBoots.WhirHonestScalarRelease
