module
public import FormalProof4FHE.HasteBoots.WhirHonestFallbackTape
public import FormalProof4FHE.HasteBoots.WhirHonestFallbackGuess
public import FormalProof4FHE.HasteBoots.WhirHonestFallbackPacket
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRoot

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestFallbackRun
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestAdaptiveWire (wire select pick)
open WhirHonestAdaptiveReport (Prepared config prepared)
open WhirRepresentative (step)
open WhirAuxFork (Parent)
open WhirRootRegistration (packets)
open WhirHonestAdaptiveVerifier (program)
open WhirHonestQueryState (State finish collectState)
open WhirHonestQueryPhases (read)
open WhirFixedAssignment (Fixed compiled)
open WhirGroundQueries (answer)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

open WhirHonestAdaptiveRoot (Same starts accepted)
open WhirHonestWireRun (Matched)
open WhirHonestFallbackPacket (stamp)
open WhirHonestQueryPhases (initial)
open WhirHonestFourRoots (budget)
open WhirHonestWireReady (Sampled)

set_option maxHeartbeats 800000 in
private theorem recover (st : State) (a : Parent)
    (root : WhirRootRegistration.root a = (st.2 0).2)
    (ne : stamp (packets (compiled (finish u (read u recipes space fields st.1) st.2)).reg a) ≠
      stamp (recipes (st.1.1 0)).base) :
    let z := read u recipes space fields st.1
    (st.2 0).2 = st.1.1 0 ∧
    WhirHonestStageRegistry.Ready u.base.d u.base.fuel u.aux z.2 (WhirHonestQuerySchedule.plan u z.1) := by
  let z := read u recipes space fields st.1
  have h := congrArg (fun x : InputPlan u => stamp x.base)
    (WhirHonestFallbackTape.seed u recipes space fields st)
  obtain ⟨eq,ready⟩ := WhirHonestFallbackPacket.actual u z.1 z.2 st.2 a (fun e => ne (e.trans h))
  exact ⟨root.symm.trans (eq.trans (WhirHonestWireReady.key u recipes space fields st)),ready⟩

open WhirHonestAdaptiveReceipts (evidence)
open WhirGoldFour (K)

def Avoid (pr : Digest) (w : World) (obs : List Observation) (y : K) :=
  ∀ (fuel m r : ℕ) (spec : WhirStageReader.Spec m r) (msg : WhirStageReader.Message spec),
    WhirStageAudit.Draws pr fuel spec msg w obs → msg.out.second.2 ≠ y

private theorem different (c : WhirLogSelection.Case) (hl : 0 < c.gl) (hr : 0 < c.gr)
    (a : Parent) (w : World) (obs : List Observation) (y : K)
    (proof : WhirHonestAdaptiveReceipts.Receipts c hl hr a w obs)
    (safe : Avoid c.d w obs y) : stamp (packets c.reg a) ≠ y :=
  safe c.fuel _ _ _ (packets c.reg a).left.payload proof.1.1

set_option maxHeartbeats 1000000 in
private theorem observed (st : State) (w : World) (obs : List Observation) (a : Parent)
    (root : WhirRootRegistration.root a = (st.2 0).2)
    (captured : evidence u recipes space fields posL posR st a w obs)
    (rs : Roots) (first : st.1.1 = rs)
    (avoid : Avoid u.base.d w obs (stamp (recipes (rs 0)).base))
    (live : let z := read u recipes space fields st.1
            WhirHonestStageRegistry.Ready u.base.d u.base.fuel u.aux z.2
              (WhirHonestQuerySchedule.plan u z.1) → Sampled u w z) :
    (st.2 0).2 = st.1.1 0 ∧ Sampled u w (read u recipes space fields st.1) := by
  subst rs
  let z := read u recipes space fields st.1
  let c := compiled (finish u z st.2)
  have neq := different c posL posR a w obs (stamp (recipes (st.1.1 0)).base) captured avoid
  have h := recover u recipes space fields st a root neq
  exact ⟨h.1,live h.2⟩

private theorem finalRoot (pre : OracleProgram.Program State) (w : World) (a : Parent)
    (v : WhirForkVerifier.Wire u.base.k) (o : WhirForkVerifier.Output u.base.k)
    (hit : let _ := u.base.nz
           (WhirSharedMachine.history (step u.base.k) u.base.budget
             (program u.base.pow18 u.base.d u.base.ctx u.base.budget pre
               (select u recipes space fields posL posR)) w).1 = .inr (some (a,v,o))) :
    WhirRootRegistration.root a = ((answer pre w).2 0).2 := by
  let _ := u.base.nz
  let st := answer pre w
  exact accepted w (prepared u.base.pow18 u.base.d u.base.ctx u.base.budget pre
    (select u recipes space fields posL posR) hit)
    (starts u posL posR (read u recipes space fields st.1) st.2)

open WhirHonestAdaptiveReceipts (Captured)
open WhirLifetimeSearch (path)
open OracleProgram (Program)

set_option maxHeartbeats 800000 in
private theorem combine (pre : Program State) (p : Program Roots)
    (short : WhirHonestFallbackKeys.Short p)
    (cost : ∀ w, WhirHonestAdaptivePlan.cost p w ≤ u.base.budget)
    (first : WhirHonestFallbackTape.First pre p)
    (live : WhirHonestFallbackTape.Live u recipes space fields pre)
    (capture : ∀ w, let _ := u.base.nz
                    Captured u.base.pow18 u.base.d u.base.ctx u.base.budget pre
                      (select u recipes space fields posL posR) (evidence u recipes space fields posL posR)
                      ((u.base.gl + u.base.gr) * 21 + 40) w) :
    let _ := u.base.nz
    let sel := select u recipes space fields posL posR
    let start := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel
    ∃ b : Set World, law b ≤ WhirPriorScalars.rate u.base.budget 1 ∧
      ∀ w ∉ b, ∀ a v o, (WhirSharedMachine.history (step u.base.k) u.base.budget start w).1 =
        .inr (some (a,v,o)) → Same pre w ∧ Sampled u w (read u recipes space fields (answer pre w).1) := by
  intro inst sel start
  obtain ⟨b,bound,good⟩ := WhirHonestFallbackGuess.charge p u.base.budget (step u.base.k)
    start u.base.d (fun rs => stamp (recipes (rs 0)).base) short
  refine ⟨b,bound,?_⟩
  intro w out a v o hit
  exact observed u recipes space fields posL posR (answer pre w) w _ a
    (finalRoot u recipes space fields posL posR pre w a v o hit)
    (capture w a v o hit).1 (answer p w) (first w) (good w out (cost w)) (live w)

private theorem length (room : budget l ≤ u.base.budget) (w : World) :
    WhirHonestAdaptivePlan.cost (initial u recipes aux l) w ≤ u.base.budget := by
  unfold initial WhirHonestRootSchedule.pick
  rw [WhirHonestOuterCost.initial]
  exact room

set_option maxHeartbeats 400000 in
theorem charge (room : budget l ≤ u.base.budget) :
    ∃ b : Set World, law b ≤ WhirPriorScalars.rate u.base.budget 1 ∧
      ∀ w ∉ b, Matched u recipes space aux l fields posL posR w →
        Same (collectState u recipes space aux l fields) w ∧
        Sampled u w (read u recipes space fields (answer (collectState u recipes space aux l fields) w).1) := by
  let _ := u.base.nz
  obtain ⟨b,cost,good⟩ := combine u recipes space fields posL posR
    (collectState u recipes space aux l fields) (initial u recipes aux l)
    (by unfold initial WhirHonestRootSchedule.pick; exact WhirHonestFallbackKeys.initial _ _ _ _) (length u recipes aux l room)
    (WhirHonestFallbackTape.roots u recipes space aux l fields)
    (WhirHonestFallbackTape.sampled u recipes space aux l fields)
    (WhirHonestAdaptiveReceipts.state u recipes space aux l fields posL posR)
  refine ⟨b,cost,?_⟩
  rintro w out ⟨⟨a,v,o⟩,_,hit⟩
  exact good w out a v o hit

end
end FormalProof4FHE.HasteBoots.WhirHonestFallbackRun
