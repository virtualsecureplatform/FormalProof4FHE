module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamCases
import all FormalProof4FHE.HasteBoots.WhirHonestStreamInstalled
import all FormalProof4FHE.HasteBoots.WhirHonestRuleRisk
import all FormalProof4FHE.HasteBoots.WhirHonestWideOutput
import all FormalProof4FHE.HasteBoots.WhirHonestInstalledRisk

@[expose] public section
/-! Run either checked collector after an adaptive choice of the entire design. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamDesign
open InputIndexedOracle NativeTranscript
open OracleProgram (Program)
open WhirHonestStreamProfile
open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestStreamAdvice (Advice)
open WhirHonestLayout (Layout)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirFixedAssignment (Fixed compiled assignment)
open WhirHonestNonceScope (Guarded chain blank)
open WhirHonestStreamScalar (Bound bindCost pureCost)
open WhirHonestQueryState (State collectState decode)
open WhirHonestInstalledState (pre)
open WhirHonestAdaptivePlan (value result)
open WhirHonestWideSelection (installed selector)
open WhirHonestSelectedVerifier (incorrect wrong_eq)
open WhirAcceptTransfer (event)
open WhirPbsRelation (inconsistent)
open WhirHonestStreamPrice (cap)
noncomputable section

structure Request where
  table : Checked
  advice : Advice
  layout : Layout
  fields : Roots → Fields table.design.c.index table.design.c.k
  install : Bool

variable (r : Request)

def audit := if r.install then installed r.table r.advice.aux r.layout r.fields
  else selector r.table r.advice.aux r.layout r.fields

def collect (h : r.table.ready = true) :=
  let i := inputs r.table h
  if r.install then pre (fixed i) (plans i) (space i) r.advice.aux r.layout r.fields
  else collectState (fixed i) (plans i) (space i) r.advice.aux r.layout r.fields

def finish (h : r.table.ready = true) :=
  let i := inputs r.table h
  decode (fixed i) (plans i) (space i) r.fields

def prepare : Program (Option Fixed) :=
  WhirHonestGateVerifier.guard r.table.ready fun h =>
    OracleProgram.bind (collect r h) fun st => .pure (some (finish r h st))

theorem guarded : Guarded (prepare r) := by
  unfold prepare WhirHonestGateVerifier.guard
  split
  · apply chain
    · dsimp only [collect]
      split
      · exact WhirHonestInstalledState.guarded _ _ _ _ _ _
      · exact WhirHonestNonceState.guarded _ _ _ _ _ _
    · exact fun _ => blank _
  · exact blank _

private theorem lift (p : Program Fixed) (w : World)
    (hit : w ∈ event (WhirHonestSelectedVerifier.audit p) incorrect)
    (eq : value (prepare r) w = some (value p w)) :
    ∃ f, value (prepare r) w = some f ∧ w ∈ inconsistent (compiled f) := by
  rw [← wrong_eq] at hit
  obtain ⟨no,ok⟩ := hit
  obtain ⟨⟨a,t,o⟩,yes⟩ := Option.ne_none_iff_exists'.mp ok
  exact ⟨_,eq,a,t,o,yes,(value p w).claim,WhirPbsCase.registered _ a,no⟩

theorem output (w : World) (bad : w ∈ event (audit r) incorrect) :
    ∃ f, value (prepare r) w = some f ∧ w ∈ inconsistent (compiled f) := by
  unfold audit installed selector WhirHonestGateVerifier.guard at bad
  by_cases h : r.table.ready = true
  · simp only [dite_eq_left h] at bad
    split at bad
    · rename_i e
      apply lift r _ w bad
      simp only [prepare,WhirHonestGateVerifier.guard,dite_eq_left h,collect,
        ite_eq_left e,WhirHonestWindowCalls.pick,result]
      rfl
    · rename_i e
      apply lift r _ w bad
      simp only [prepare,WhirHonestGateVerifier.guard,dite_eq_left h,collect,
        ite_eq_right e,result]
      exact congrArg some (WhirHonestRuleRisk.decoded (fixed (inputs r.table h))
        (plans (inputs r.table h)) (space (inputs r.table h)) r.advice.aux r.layout r.fields w).symm
  · simp only [dite_eq_right h,ite_self] at bad
    obtain ⟨a,ha,_⟩ := bad
    exact False.elim ((Option.some_ne_none a) (show (none : Option Fixed) = some a from ha).symm)

private theorem preserved (u : Fixed) (z : WhirHonestQuerySchedule.Job u × World)
    (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) :
    profile (compiled (WhirHonestQueryState.finish u z rs)) = profile u.base := by
  unfold profile
  rfl

private theorem room (l : Layout) (u : Fixed) (z : WhirHonestQuerySchedule.Job u × World)
    (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) (w : World)
    (bad : value (WhirStatement.verifier (compiled (WhirHonestQueryState.finish u z rs))) w ≠ none) :
    2^29 + (WhirHonestStreamInstalled.allowance u l + 0) + u.base.budget ≤ cap := by
  obtain ⟨⟨a,p,o⟩,hit⟩ := Option.ne_none_iff_exists'.mp bad
  have hb : u.base.budget ≤ 2^46 :=
    (passed (compiled (WhirHonestQueryState.finish u z rs)) w (a,p,o) hit).1
  have sizes := WhirHonestWideOutput.selected u z rs w
    (WhirHonestInstalledRisk.passed u z rs w (Option.ne_none_iff_exists'.mpr ⟨(a,p,o),hit⟩))
  unfold cap WhirHonestStreamInstalled.allowance
  rw [WhirHonestStreamHistory.formula]
  have := WhirHonestWideInstalled.extra_le l
  have := WhirHonestWideDimensions.roots l
  have := WhirHonestWideLookup.requests_le u
  omega

set_option maxHeartbeats 800000 in
theorem capacity (w : World) (f : Fixed) (eq : value (prepare r) w = some f)
    (bad : value (WhirStatement.verifier (compiled f)) w ≠ none) :
    profile (compiled f) = profile r.table.design.c ∧
      2^29 + (WhirHonestStreamCache.keys (WhirLifetimeSearch.path (prepare r) w)).card +
        (compiled f).budget ≤ cap := by
  unfold prepare WhirHonestGateVerifier.guard at eq
  split at eq
  · rename_i h
    rw [result] at eq
    change some (finish r h (value (collect r h) w)) = some f at eq
    cases Option.some.inj eq
    let i := inputs r.table h
    let u := fixed i
    let st := value (collect r h) w
    have le : Bound w (collect r h) (WhirHonestStreamInstalled.allowance u r.layout) := by
      dsimp only [collect]
      split
      · exact WhirHonestStreamInstalled.collector _ _ _ _ _ _ _
      · exact le_trans (WhirHonestStreamHistory.collector _ _ _ _ _ _ _) (Nat.le_add_right _ _)
    have obs : Bound w (prepare r) (WhirHonestStreamInstalled.allowance u r.layout + 0) := by
      unfold prepare WhirHonestGateVerifier.guard
      rw [dite_eq_left h]
      exact bindCost w le (fun _ => pureCost _ _ _)
    have same : profile u.base = profile r.table.design.c := by unfold profile; rfl
    refine ⟨(preserved u (WhirHonestQueryPhases.read u (plans i) (space i) r.fields st.1)
      st.2).trans same,?_⟩
    have bound := room r.layout u (WhirHonestQueryPhases.read u (plans i) (space i) r.fields st.1)
      st.2 w bad
    exact (Nat.add_le_add_right (Nat.add_le_add_left obs _) _).trans bound
  · cases eq

theorem fits (w : World) (f : Fixed) (eq : value (prepare r) w = some f)
    (bad : w ∈ inconsistent (compiled f)) :
    profile (compiled f) = profile r.table.design.c ∧
      2^29 + (WhirHonestStreamCache.keys (WhirLifetimeSearch.path (prepare r) w)).card +
        (compiled f).budget ≤ cap := by
  obtain ⟨a,p,o,hit,_⟩ := bad
  exact capacity r w f eq (Option.ne_none_iff_exists'.mpr ⟨(a,p,o),hit⟩)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamDesign
