module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamDomain
import all FormalProof4FHE.HasteBoots.WhirHonestStreamInstalled
import all FormalProof4FHE.HasteBoots.WhirHonestWideOutput
import all FormalProof4FHE.HasteBoots.WhirHonestInstalledRisk

@[expose] public section
/-! One accepting path bounds the distinct streams on every path of the same audit. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamReach
open InputIndexedOracle NativeTranscript
open OracleProgram (Program run)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestAdaptivePlan (value result)
open WhirHonestSelectedVerifier (audit check)
open WhirHonestStreamDesign (Request)
open WhirHonestStreamVerdict (bad loss selected)
open WhirLifetimeSearch (path)
open WhirSharedMachine (shared)
open WhirHonestGateTable (inputs)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestWideSelection (installed selector)
open WhirHonestStreamScalar (Bound ofCost bindCost pureCost)
open WhirHonestStreamCache (keys key)
open WhirHonestQueryState (State collectState decode finish)
open WhirHonestInstalledState (pre)
open WhirHonestStreamInstalled (allowance)
open WhirHonestLayout (Layout)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirOodBinding (Auxiliary)
open NativeRootMessage (Digest)
noncomputable section

private theorem room (l : Layout) (u : Fixed) (z : WhirHonestQuerySchedule.Job u × World)
    (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) (v : World)
    (hit : v ∈ WhirStatement.violation (compiled (finish u z rs))) :
    allowance u l + 2*u.base.budget ≤ 2^48 := by
  obtain ⟨a,t,o,yes,_⟩ := hit
  have hb : u.base.budget ≤ 2^46 :=
    (WhirHonestStreamProfile.passed (compiled (finish u z rs)) v (a,t,o) yes).1
  have sizes := WhirHonestWideOutput.selected u z rs v
    (WhirHonestInstalledRisk.passed u z rs v (Option.ne_none_iff_exists'.mpr ⟨(a,t,o),yes⟩))
  unfold allowance
  rw [WhirHonestStreamHistory.formula]
  have := WhirHonestWideInstalled.extra_le l
  have := WhirHonestWideDimensions.roots l
  have := WhirHonestWideLookup.requests_le u
  omega

private theorem combine (p : Program Fixed) (w : World) (n : ℕ) (b : Bound w p n) :
    Bound w (audit p) (n + 2*(compiled (value p w)).budget) := by
  unfold Bound audit keys
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,List.map_append,List.toFinset_append]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add b ?_)
  exact ofCost w (p := check (value p w)) (by
    unfold check WhirHonestAdaptivePlan.cost
    rw [WhirLookupRegistration.monitored]
    exact WhirStatement.calls _ w)

variable (u : Fixed) (recipes : Digest → InputPlan u) (place : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

private theorem parts {A B : Type} (p : Program A) (q : Program B) (d : B → A)
    (h : WhirHonestPhaseReplay.Records p q d) (x : World) :
    value p x = d (value q x) ∧ path p x = path q x :=
  ⟨congrArg Prod.fst (h x),congrArg Prod.snd (h x)⟩

private theorem transfer (p : Program Fixed) (q : Program State)
    (h : WhirHonestPhaseReplay.Records p q (decode u recipes place fields))
    (v w : World) (hit : v ∈ loss (audit p)) (cost : Bound w q (allowance u l)) :
    Bound w (audit p) (2^48) := by
  have eq (x : World) : value p x = decode u recipes place fields (value q x) :=
    (parts p q _ h x).1
  have logs : path p w = path q w := (parts p q _ h w).2
  rw [selected,eq] at hit
  have size := room l u (WhirHonestQueryPhases.read u recipes place fields (value q v).1)
    (value q v).2 v hit
  have ok : Bound w p (allowance u l) := by
    change (keys (path p w)).card ≤ _
    rw [logs]
    exact cost
  have hbudget : (compiled (value p w)).budget = u.base.budget := by rw [eq]; rfl
  have le := combine p w _ ok
  rw [hbudget] at le
  exact le_trans le size

private theorem package (v w : World)
    (hit : v ∈ loss (audit (WhirHonestWindowCalls.pick u recipes place aux l fields))) :
    Bound w (audit (WhirHonestWindowCalls.pick u recipes place aux l fields)) (2^48) := by
  refine transfer u recipes place l fields _ (pre u recipes place aux l fields) ?_ v w hit
    (WhirHonestStreamInstalled.collector u recipes place aux l fields w)
  exact WhirHonestPhaseReplay.mapped _ (decode u recipes place fields)

private theorem transcript (v w : World)
    (hit : v ∈ loss (audit (WhirHonestQuerySelector.program aux l u recipes place fields))) :
    Bound w (audit (WhirHonestQuerySelector.program aux l u recipes place fields)) (2^48) :=
  transfer u recipes place l fields _ _ (WhirHonestQueryState.exact_state u recipes place aux l fields)
    v w hit (le_trans (WhirHonestStreamHistory.collector l w u recipes place aux fields)
      (Nat.le_add_right _ _))

set_option maxRecDepth 4096 in
theorem streams (r : Request) (v w : World) (hit : v ∈ bad r) :
    Bound w (WhirHonestStreamDesign.audit r) (2^48) := by
  revert hit
  unfold bad WhirHonestStreamDesign.audit installed selector WhirHonestGateVerifier.guard
  split <;> split
  · rename_i h
    let i := inputs r.table h
    exact package (fixed i) (plans i) (space i) r.advice.aux r.layout r.fields v w
  · simp [loss,value,run]
  · rename_i h
    let i := inputs r.table h
    exact transcript (fixed i) (plans i) (space i) r.advice.aux r.layout r.fields v w
  · simp [loss,value,run]

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamReach
