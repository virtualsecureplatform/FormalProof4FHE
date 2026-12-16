module
public import FormalProof4FHE.HasteBoots.WhirHonestWindowOutput

@[expose] public section
/-! Count the complete installed verifier log, including the monitored wrapper. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWindowCalls
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots budget)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestQueryState (decode State collectState preflight exact_state)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestInstalledState (limit pre room exactState)
open WhirHonestSelectedVerifier (wrong)
open WhirHonestAdaptivePlan (result charge)
open WhirGroundQueries (answer)
open WhirFixedAssignment (assignment)
open WhirPbsAssignment (request)
open WhirHonestSelectedVerifier (audit)
open WhirHonestFixedSampling (commands)
open OracleProgram (Program)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k) (w : World)

private theorem base (z : WhirHonestQuerySchedule.Job u × World)
    (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) :
    (WhirHonestQueryState.finish u z rs).base.budget = u.base.budget := rfl

def pick := OracleProgram.bind (pre u recipes space aux l fields) fun t =>
  .pure (decode u recipes space fields t)

private theorem computed (p : Program State) (d : State → Fixed) :
    let prog := OracleProgram.bind p (fun t => .pure (d t))
    value prog w = d (answer p w) ∧ cost prog w = cost p w := by
  dsimp only
  rw [result,charge]
  exact ⟨rfl,Nat.add_zero _⟩

theorem total : cost (audit (pick u recipes space aux l fields)) w ≤ limit u l + u.base.budget := by
  refine (WhirHonestSelectedVerifier.calls _ w).trans ?_
  obtain ⟨eq,len⟩ := computed w (pre u recipes space aux l fields) (decode u recipes space fields)
  have fixed (st : State) : (decode u recipes space fields st).base.budget = u.base.budget :=
    base u (WhirHonestQueryPhases.read u recipes space fields st.1) st.2
  unfold pick
  rw [eq,len,fixed,two_mul,← Nat.add_assoc]
  exact Nat.add_le_add_right (room u recipes space aux l fields w) _

private theorem transfer {X : Type} (p : Program State) (d : State → Fixed)
    (f : World → X) (install : World → X → Fixed)
    (eq : ∀ v, d (answer p v) = install v (f v)) :
    wrong (OracleProgram.bind p (fun t => .pure (d t))) =
      {v | let j := f v
           v ∈ WhirPbsCase.wrong (request (assignment (install v j)))} := by
  ext v
  change v ∈ WhirPbsCase.wrong (request (assignment
    (value (OracleProgram.bind p (fun t => .pure (d t))) v))) ↔ _
  rw [(computed v p d).1,eq]
  rfl

theorem same : wrong (pick u recipes space aux l fields) =
    WhirHonestQueryRisk.violation aux l u recipes space fields :=
  transfer (pre u recipes space aux l fields) (decode u recipes space fields)
    (WhirHonestQuerySampling.selected u recipes space aux l fields)
    (WhirHonestQuerySelector.installed aux l u) (exactState u recipes space aux l fields)

theorem threshold (hq : limit u l ≤ 2^46) :
    let bad := WhirHonestQueryRisk.logs (pick u recipes space aux l fields)
    WhirHonestLogCount.count bad * 2^81 ≤ 256 ^ WhirHonestLogCount.width bad := by
  apply (WhirHonestQueryRisk.exact_test _ 81).mp
  rw [same]
  exact WhirHonestWindowOutput.installed u recipes space aux l fields hq

end
end FormalProof4FHE.HasteBoots.WhirHonestWindowCalls
