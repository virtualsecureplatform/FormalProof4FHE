module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamCapture
import all FormalProof4FHE.HasteBoots.WhirHonestWireRun
import all FormalProof4FHE.HasteBoots.WhirHonestWindowMatched
import all FormalProof4FHE.HasteBoots.WhirHonestInstalledRisk
import all FormalProof4FHE.HasteBoots.WhirHonestOuterRisk
import all FormalProof4FHE.HasteBoots.WhirHonestWindowOutput
import all FormalProof4FHE.HasteBoots.WhirHonestWideOutput

@[expose] public section
/-! Transfer acceptance of the installed assignment to its joint replay at a larger budget. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamPass
open WhirHonestWireRun (Finished selected selectedRaw atState)
open WhirHonestStreamCapture (Matched Fits)

open WhirHonestOuterTransfer (limit)
open WhirSharedMachine (history)
open WhirRepresentative (step)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (program Selection)
open WhirHonestOuterRun (core)
open WhirHonestAdaptivePlan (cost result)
open WhirHonestStreamPrefix (samePrefix)
open WhirHonestOuterRun (raw)
open WhirHonestAdaptivePlan (value)
open WhirForkVerifier (Result)
open WhirHonestQueryRule (verify verifier)
open WhirHonestQueryState (decode)
open WhirHonestWireIndex (room changeFixed)
open WhirHonestQueryPhases (read)
open WhirHonestQueryState (State)
open InputIndexedOracle NativeTranscript

open WhirFixedAssignment (Fixed compiled)
open WhirHonestAdaptiveWire (select)
open WhirHonestWireBinding (primary)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open NativeRootMessage (Digest)
open WhirHonestInstalledState (pre)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

open WhirHonestWideInstalled (allowance)
open WhirHonestWidePrice (ceiling)

def Pass (w : World) :=
  value (WhirStatement.verifier (compiled (decode u recipes space fields
    (answer (pre u recipes space aux l fields) w)))) w ≠ none

theorem dimensions (w : World) (ok : Pass u recipes space aux l fields w) :
    WhirHonestQueryState.preflight u.base = true ∧
    u.base.budget * u.base.n ≤ 2^140 ∧ allowance u l 8 + u.base.budget ≤ ceiling := by
  unfold Pass at ok
  have pass := WhirHonestWindowOutput.check _ w ok
  unfold decode at pass
  rw [WhirHonestQueryState.static_guard] at pass
  obtain ⟨limit,hn,_⟩ := (WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
    u.base.budget u.base.n).mp pass
  have sizes := WhirHonestWideOutput.selected u _ _ w (WhirHonestInstalledRisk.passed u _ _ w ok)
  refine ⟨pass,hn,?_⟩
  unfold allowance ceiling
  rw [WhirHonestShortRelease.formula]
  have := WhirHonestWideInstalled.extra_le l
  have roots := WhirHonestWideDimensions.roots l
  have requests := WhirHonestWideLookup.requests_le u
  omega

theorem groups (w : World) (ok : Pass u recipes space aux l fields w) :
    0 < u.base.gl ∧ 0 < u.base.gr := by
  unfold Pass at ok
  exact WhirHonestOuterRisk.positive u _ _ w (WhirHonestInstalledRisk.passed u _ _ w ok)

private theorem assemble (w : World) (t : ℕ) (check : State → OracleProgram.Program (Option Unit))
    (le : cost (pre u recipes space aux l fields) w + t ≤ u.base.budget)
    (yes : value (OracleProgram.bind (pre u recipes space aux l fields) check) w ≠ none)
    (pass : ∀ st, value (check st) w ≠ none →
      Finished t (compiled (decode u recipes space fields st)) w) :
    Fits u recipes space aux l fields posL posR t w ∧
    Matched u recipes space aux l fields posL posR w := by
  let _ := u.base.nz
  constructor
  · exact WhirHonestWindowMatched.compose u.base.pow18 u.base.d u.base.ctx t u.base.budget
      (pre u recipes space aux l fields) (select u recipes space fields posL posR)
      (selectedRaw u recipes space fields) check w
      (fun st h => selected t u posL posR (read u recipes space fields st.1) st.2 w (pass st h)) yes
  exact WhirHonestWireRun.compose u.base.pow18 u.base.d u.base.ctx t u.base.budget
    (pre u recipes space aux l fields) (select u recipes space fields posL posR)
    (selectedRaw u recipes space fields) check w le
    (fun st h => selected t u posL posR (WhirHonestQueryPhases.read u recipes space fields st.1) st.2 w (pass st h)) yes


theorem transfer (cap : ℕ) (w : World)
    (small : cost (pre u recipes space aux l fields) w + u.base.budget ≤ cap)
    (ok : Pass u recipes space aux l fields w) :
    let v := changeFixed cap u
    let r := room cap u recipes space
    cost (pre v recipes r aux l fields) w ≤ cap ∧
    Fits v recipes r aux l fields posL posR u.base.budget w ∧
    Matched v recipes r aux l fields posL posR w := by
  let v := changeFixed cap u
  let r := room cap u recipes space
  let check := fun st : State => verify u (read u recipes space fields st.1) st.2
  have eq : pre v recipes r aux l fields = pre u recipes space aux l fields :=
    samePrefix cap u recipes space aux l fields
  have yes : value (OracleProgram.bind (pre v recipes r aux l fields) check) w ≠ none := by
    rw [eq,result]
    unfold Pass at ok
    exact WhirHonestInstalledRisk.passed u _ _ w ok
  have enough : cost (pre v recipes r aux l fields) w + u.base.budget ≤ cap := by
    rw [eq]
    exact small
  exact ⟨(Nat.le_add_right _ _).trans enough,
    assemble v recipes r aux l fields posL posR w u.base.budget check enough yes
      (fun st => atState cap u recipes space fields st ((Nat.le_add_left _ _).trans small) w)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamPass
