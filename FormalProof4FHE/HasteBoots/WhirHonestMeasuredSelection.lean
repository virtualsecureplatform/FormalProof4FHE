module
public import FormalProof4FHE.HasteBoots.WhirHonestMeasuredRun
import all FormalProof4FHE.HasteBoots.WhirHonestMeasuredRun
import all FormalProof4FHE.HasteBoots.WhirHonestWireRun
import all FormalProof4FHE.HasteBoots.WhirHonestOuterRisk

@[expose] public section
/-! Allow any guarded collector, including the separately installed package. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestMeasuredSelection
open WhirHonestWireRun (Finished selected selectedRaw atState Matched)
open WhirHonestWireLift (Passed inner decodedAt)
open WhirHonestOuterTransfer (limit)
open WhirSharedMachine (history)
open WhirRepresentative (step)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (program Selection)
open WhirHonestOuterRun (core)
open WhirHonestAdaptivePlan (cost result)
open WhirHonestWirePrefix (samePrefix)
open WhirHonestOuterRun (raw)
open WhirHonestAdaptivePlan (value)
open WhirForkVerifier (Result)
open WhirHonestQueryRule (verify verifier)
open WhirHonestQueryState (decode)
open WhirHonestWireIndex (room changeFixed changeCase)
open WhirHonestQueryPhases (read)
open WhirHonestQueryState (State)
open InputIndexedOracle NativeTranscript
open WhirLogSelection (Case)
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
open WhirHonestQueryState (collectState)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)


open MeasureTheory
open WhirHonestMeasuredRun (compose short Included checked)
open WhirHonestSelectedVerifier (incorrect)

include posL posR in
theorem protect (p : OracleProgram.Program State) (b : ℕ)
    (guard : WhirHonestNonceScope.Guarded p)
    (hq : u.base.budget ≤ 2^46) (hn : b * u.base.n ≤ 2^140) :
    ∃ e : Set World, law e ≤ 1 / 2^81 ∧ ∀ w ∉ e,
      ∀ check : State → OracleProgram.Program (Option Unit),
      cost (OracleProgram.bind p check) w ≤ u.base.budget →
      value (OracleProgram.bind p check) w ≠ none →
      (∀ st, value (check st) w ≠ none →
        Included (compiled (decode u recipes space fields st)) w (cost (check st) w)) →
      (∀ st, value (check st) w ≠ none →
        Finished b (compiled (decode u recipes space fields st)) w) →
      ¬ incorrect u := by
  let _ := u.base.nz
  let choose := select u recipes space fields posL posR
  obtain ⟨e,se,he⟩ := WhirHonestAdaptiveOpening.machineWindow u.base.pow18 u.base.d u.base.ctx
    u.base.budget p choose b guard hq
  refine ⟨e,se.trans (WhirHonestWindowPrice.numeric _ _ _ _ hq hn),?_⟩
  intro w out check small yes sub pass
  obtain ⟨_,fit,⟨a,v,o⟩,_,hit⟩ := compose u.base.pow18 u.base.d u.base.ctx b u.base.budget p choose
    (selectedRaw u recipes space fields) check w
    (fun st h => selected b u posL posR (WhirHonestQueryPhases.read u recipes space fields st.1) st.2 w (pass st h))
    (fun st h => short u posL posR (WhirHonestQueryPhases.read u recipes space fields st.1) st.2 w _ (sub st h)) small yes
  obtain ⟨⟨_,ext,_,_,zero,gates⟩,_⟩ := he w out fit a v o hit
  intro bad
  exact bad (WhirPbsRelation.correct (a := ext.base 0) (g := ext.base 3) ⟨zero,gates⟩
    (WhirHonestAdaptiveOutput.installed u recipes space fields posL posR (answer p w) a))

def test (st : State) :=
  verify u (WhirHonestQueryPhases.read u recipes space fields st.1) st.2

theorem bound (p : OracleProgram.Program State) (guard : WhirHonestNonceScope.Guarded p)
    (ok : WhirHonestQueryState.preflight u.base = true) :
    let prog := OracleProgram.bind p (test u recipes space fields)
    law {w | incorrect u ∧ value prog w ≠ none ∧ cost prog w ≤ 2^46} ≤ 1 / 2^81 := by
  intro prog
  rcases Set.eq_empty_or_nonempty {w | incorrect u ∧ value prog w ≠ none ∧ cost prog w ≤ 2^46}
    with empty|⟨w,bad⟩
  · rw [empty,measure_empty]
    exact bot_le
  have pass : value (OracleProgram.bind p (test u recipes space fields)) w ≠ none := bad.2.1
  rw [result] at pass
  obtain ⟨hl,hr⟩ := WhirHonestOuterRisk.positive u
    (WhirHonestQueryPhases.read u recipes space fields (value p w).1) (value p w).2 w pass
  obtain ⟨le,hn,_⟩ := (WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
    u.base.budget u.base.n).mp ok
  obtain ⟨e,se,he⟩ := protect (changeFixed (2^46) u) recipes (room (2^46) u recipes space)
    fields hl hr p u.base.budget guard le_rfl hn
  refine (measure_mono ?_).trans se
  rintro v ⟨ne,yes,small⟩
  by_contra out
  exact he v out (test u recipes space fields) small yes
    (fun st => checked u recipes space fields (2^46) st v)
    (fun st => atState (2^46) u recipes space fields st le v) ne

end
end FormalProof4FHE.HasteBoots.WhirHonestMeasuredSelection
