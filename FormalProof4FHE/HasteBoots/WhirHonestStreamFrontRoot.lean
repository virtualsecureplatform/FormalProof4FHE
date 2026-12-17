module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamFrontChecks
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRoot
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveReceipts
import all FormalProof4FHE.HasteBoots.WhirHonestFallbackRun

@[expose] public section
/-! Recover the selected root and sampling receipts from the adaptive run, including fallback. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamFrontRoot
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestQueryState (State collectState decode)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirLifetimeSearch (path)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (program)
open WhirHonestAdaptiveWire (select)
open WhirRepresentative (step)
open WhirSharedMachine (history)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestNonceScope (Guarded Early)
open WhirHonestWireTrees (Good)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    {X : Type} (p : Program X) (f : X → Roots → Fields u.base.index u.base.k)
    (i : X → Bool)
    (hl : 0 < u.base.gl) (hr : 0 < u.base.gr)

open WhirHonestStreamFront

open WhirHonestAdaptiveReport (prepared)
open WhirHonestAdaptiveReceipts (recordedOf minimum)
open WhirHonestAdaptiveRoot (accepted starts)
open WhirHonestWireRun (selectedRaw)
open WhirHonestQueryPhases (initial)
open WhirHonestFallbackPacket (stamp)
open WhirHonestFallbackRun (observed length)
open WhirRootRegistration (root)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output)

def raw (y : X × State) := selectedRaw u recipes space (f y.1) y.2

def matched (w : World) :=
  ∃ v, value (raw u recipes space f (answer (front u recipes space aux l p f i) w)) w = some v ∧
    (history (step u.base.k) u.base.budget (joint u recipes space aux l p f i hl hr) w).1 = .inr (some v)

def fits (cap : ℕ) (w : World) :=
  WhirHonestWindowScalar.Fits (front u recipes space aux l p f i) u.base.budget cap
    (step u.base.k) (joint u recipes space aux l p f i hl hr) w

variable (w : World) (a : Parent) (v : Wire u.base.k) (o : Output u.base.k)
    (hit : (history (step u.base.k) u.base.budget (joint u recipes space aux l p f i hl hr) w).1 =
      .inr (some (a,v,o)))

include hit in
theorem captured :
    let y := answer (front u recipes space aux l p f i) w
    let obs := (history (step u.base.k) u.base.budget (joint u recipes space aux l p f i hl hr) w).2
    WhirHonestAdaptiveReceipts.evidence u recipes space (f y.1) hl hr y.2 a w obs ∧
    (u.base.gl + u.base.gr) * 21 + 40 ≤ u.base.budget := by
  let _ := u.base.nz
  let y := answer (front u recipes space aux l p f i) w
  have pass := prepared u.base.pow18 u.base.d u.base.ctx u.base.budget
    (front u recipes space aux l p f i) (choose u recipes space f hl hr) hit
  have receipt := recordedOf u hl hr (job u recipes space f y) y.2.2
    (prog := joint u recipes space aux l p f i hl hr) (p := v) (o := o) pass
  exact ⟨receipt,(minimum u hl hr _ _ w a _ receipt).trans
    (OracleMachineExposure.log_length_le _ _ _ _)⟩

include hit in
theorem rootAt : root a = ((answer (front u recipes space aux l p f i) w).2.2 0).2 := by
  let _ := u.base.nz
  let y := answer (front u recipes space aux l p f i) w
  exact accepted w (prepared u.base.pow18 u.base.d u.base.ctx u.base.budget
    (front u recipes space aux l p f i) (choose u recipes space f hl hr) hit)
    (starts u hl hr (job u recipes space f y) y.2.2)

theorem groups (hq : u.base.budget ≤ WhirHonestWidePrice.ceiling)
    (yes : matched u recipes space aux l p f i hl hr w) : u.base.gl ≤ 2^64 ∧ u.base.gr ≤ 2^64 := by
  obtain ⟨⟨b,t,r⟩,_,ok⟩ := yes
  have h := (captured u recipes space aux l p f i hl hr w b t r ok).2
  unfold WhirHonestWidePrice.ceiling at hq
  constructor <;> omega

private theorem jobLive (y : X × State) (h : live u w (job u recipes space f y)) :
    let z := WhirHonestQueryPhases.read u recipes space (f y.1) y.2.1
    WhirHonestStageRegistry.Ready u.base.d u.base.fuel u.aux z.2
      (WhirHonestQuerySchedule.plan u z.1) → WhirHonestWireReady.Sampled u w z := by
  unfold live job at h
  exact h

set_option maxHeartbeats 800000 in
private theorem recover (y : X × State) (obs : List Observation) (rs : Roots)
    (same : root a = (y.2.2 0).2)
    (ev : WhirHonestAdaptiveReceipts.evidence u recipes space (f y.1) hl hr y.2 a w obs)
    (first : y.2.1.1 = rs)
    (avoid : WhirHonestFallbackRun.Avoid u.base.d w obs (stamp (recipes (rs 0)).base))
    (live : WhirHonestStreamFront.live u w (job u recipes space f y)) :
    (y.2.2 0).2 = y.2.1.1 0 ∧ WhirHonestWireReady.Sampled u w (job u recipes space f y) := by
  unfold job
  exact observed u recipes space (f y.1) hl hr y.2 w obs a same ev rs first avoid
    (jobLive u recipes space f w y live)

set_option maxHeartbeats 600000 in
private theorem run (init : Program Roots) (short : WhirHonestFallbackKeys.Short init)
    (len : ∀ z, cost init z ≤ u.base.budget)
    (same : ∀ z, (answer (front u recipes space aux l p f i) z).2.1.1 = answer init z) :
    ∃ e : Set World, law e ≤ WhirPriorScalars.rate u.base.budget 1 ∧
      ∀ z ∉ e, matched u recipes space aux l p f i hl hr z →
        let y := answer (front u recipes space aux l p f i) z
        (y.2.2 0).2 = y.2.1.1 0 ∧ WhirHonestWireReady.Sampled u z (job u recipes space f y) := by
  obtain ⟨b,sz,good⟩ := WhirHonestFallbackGuess.charge init u.base.budget
    (step u.base.k) (joint u recipes space aux l p f i hl hr) u.base.d (fun rs => stamp (recipes (rs 0)).base)
    short
  refine ⟨b,sz,?_⟩
  rintro z out ⟨⟨d,t,r⟩,_,ok⟩ y
  exact recover u recipes space f hl hr z d y
    (history (step u.base.k) u.base.budget (joint u recipes space aux l p f i hl hr) z).2 (answer init z)
    (rootAt u recipes space aux l p f i hl hr z d t r ok)
    (captured u recipes space aux l p f i hl hr z d t r ok).1
    (same z) (good z out (len z)) (sampled u recipes space aux l p f i z)

theorem charge (room : WhirHonestFourRoots.budget l ≤ u.base.budget) :
    ∃ e : Set World, law e ≤ WhirPriorScalars.rate u.base.budget 1 ∧
      ∀ z ∉ e, matched u recipes space aux l p f i hl hr z →
        let y := answer (front u recipes space aux l p f i) z
        (y.2.2 0).2 = y.2.1.1 0 ∧ WhirHonestWireReady.Sampled u z (job u recipes space f y) :=
  run u recipes space aux l p f i hl hr (initial u recipes aux l)
    (by unfold initial WhirHonestRootSchedule.pick; exact WhirHonestFallbackKeys.initial _ _ _ _)
    (length u recipes aux l room) (roots u recipes space aux l p f i)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamFrontRoot
