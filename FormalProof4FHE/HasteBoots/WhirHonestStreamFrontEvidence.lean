module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamFrontStages
import all FormalProof4FHE.HasteBoots.WhirHonestWireReport
import all FormalProof4FHE.HasteBoots.WhirHonestStreamReport
import all FormalProof4FHE.HasteBoots.WhirHonestWideEvidence

@[expose] public section
/-! Extract one witness for both measurements without a union bound over prepared headers. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamFrontEvidence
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

open WhirHonestStreamFrontRoot (matched fits raw rootAt)
open WhirHonestStreamFrontStages (protectedAt combined)
open WhirHonestStreamEightyPrice (Window)
open WhirHonestStreamTruth (witnessed)

def output (y : X × State) := compiled (decode u recipes space (f y.1) y.2)

set_option maxHeartbeats 800000 in
private theorem recover (w : World) (good : Good w p) (yes : matched u recipes space aux l p f i hl hr w)
    (localOK : protectedAt u recipes space aux l p f i hl hr w)
    (same : let y := answer (front u recipes space aux l p f i) w
            (y.2.2 0).2 = y.2.1.1 0)
    (sample : WhirHonestWireReady.Sampled u w
      (job u recipes space f (answer (front u recipes space aux l p f i) w)))
    (main : WhirHonestMainProtection.Protected u (joint u recipes space aux l p f i hl hr)
      (job u recipes space f (answer (front u recipes space aux l p f i) w)) w)
    (scalar : WhirHonestScalarSelection.Tests u (joint u recipes space aux l p f i hl hr)
      (job u recipes space f (answer (front u recipes space aux l p f i) w)) w) :
    witnessed (output u recipes space f (answer (front u recipes space aux l p f i) w)) w := by
  let _ := u.base.nz
  let pre := front u recipes space aux l p f i
  let start := joint u recipes space aux l p f i hl hr
  let sel := choose u recipes space f hl hr
  let y := answer pre w
  obtain ⟨⟨a,t,o⟩,ok,hit⟩ := yes
  obtain ⟨valid,⟨stages,folds⟩,safe,forest⟩ := localOK
  have ev := WhirHonestWireReport.evidenceAt u recipes space (f y.1) hl hr y.2 start
    (path pre w) w a t o ok
    (WhirHonestWireTrees.concat w pre
      (fun z => WhirHonestOuterRun.core u.base.pow18 u.base.d u.base.ctx u.base.budget (sel z)))
    (clean u recipes space aux l p f i w good) ((rootAt u recipes space aux l p f i hl hr w a t o hit).trans same) sample forest
  have pass := WhirHonestAdaptiveReport.prepared u.base.pow18 u.base.d u.base.ctx
    u.base.budget pre sel hit
  have reports := valid a t o hit
  refine WhirHonestStreamReport.state u recipes space (f y.1) y.2 hl hr start w a t o ok ?_
  exact WhirHonestWireRelease.atState u recipes space (f y.1) hl hr start y.2 w a t o
    hit pass reports.1 reports.2 ⟨stages,folds⟩ safe ev main ⟨.inr scalar.1,.inr scalar.2⟩

theorem certified (mode : Window) (hp : Early p) (cap : ℕ) (routes : WhirHonestWindowStages.Routes u)
    (hq : u.base.budget = mode.size) (hn : cap * u.base.n ≤ 2^140)
    (gl : u.base.gl ≤ 2^64) (gr : u.base.gr ≤ 2^64) :
    ∃ e : Set World, law e + 1 / 2^105 ≤ mode.risk ∧ ∀ w ∉ e,
      Good w p → (path (front u recipes space aux l p f i) w).length ≤ u.base.budget →
      fits u recipes space aux l p f i hl hr cap w → matched u recipes space aux l p f i hl hr w →
      witnessed (output u recipes space f (answer (front u recipes space aux l p f i) w)) w := by
  let _ := u.base.nz
  let pre := front u recipes space aux l p f i
  let start := joint u recipes space aux l p f i hl hr
  let sel := choose u recipes space f hl hr
  let guard := guarded u recipes space aux l p f i (WhirHonestNonceScope.forget hp)
  have room : WhirHonestFourRoots.budget l ≤ u.base.budget := by
    rw [hq]
    exact (WhirHonestWideDimensions.roots l).trans (by cases mode <;> decide)
  obtain ⟨e,se,he⟩ := combined u recipes space aux l p f i hl hr mode hp cap routes hq hn gl gr
  obtain ⟨b,sb,hb⟩ := WhirHonestMainProtection.general u start pre
    (job u recipes space f) (WhirHonestNonceScope.trials guard)
  obtain ⟨c,sc,hc⟩ := WhirHonestScalarSelection.both u pre
    (fun y => WhirHonestOuterRun.core u.base.pow18 u.base.d u.base.ctx u.base.budget (sel y))
    (job u recipes space f) guard
  obtain ⟨d,sd,hd⟩ := WhirHonestStreamFrontRoot.charge u recipes space aux l p f i hl hr room
  have bc := (measure_union_le b c).trans (add_le_add sb sc)
  have all := (measure_union_le e (b ∪ c)).trans (add_le_add se bc)
  refine ⟨(e ∪ (b ∪ c)) ∪ d,(add_le_add ((measure_union_le _ _).trans
    (add_le_add all sd)) le_rfl).trans ?_,?_⟩
  · cases mode with
    | standard =>
      rw [hq]
      exact WhirHonestStreamEightyPrice.combined
    | wide => exact WhirHonestWideEvidence.price _ hq
  intro w out good short fit hit
  simp only [Set.mem_union,not_or] at out
  obtain ⟨root,sample⟩ := hd w out.2 hit
  exact recover u recipes space aux l p f i hl hr w good hit (he w out.1.1 short fit root)
    root sample (hb w out.1.2.1) (hc w out.1.2.2 short)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamFrontEvidence
