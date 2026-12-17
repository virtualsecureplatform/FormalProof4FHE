module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamFrontEvidence
import all FormalProof4FHE.HasteBoots.WhirHonestWireRun
import all FormalProof4FHE.HasteBoots.WhirHonestWindowMatched
import all FormalProof4FHE.HasteBoots.WhirHonestInstalledRisk
import all FormalProof4FHE.HasteBoots.WhirHonestStreamSemantic
import all FormalProof4FHE.HasteBoots.WhirHonestStreamReport

@[expose] public section
/-! Transfer an accepted run to the larger history and restore its original verifier budget. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamFrontPass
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

open WhirHonestWireIndex (room changeFixed)
open WhirHonestStreamFrontEvidence (output)
open WhirHonestStreamFrontRoot (raw fits matched)
open WhirHonestWireRun (atState selected)
open WhirHonestStreamTruth (witnessed)
open WhirHonestStreamSemantic (certified)

def selectedCase (w : World) :=
  output u recipes space f (answer (front u recipes space aux l p f i) w)

def pass (w : World) := value (WhirStatement.verifier (selectedCase u recipes space aux l p f i w)) w ≠ none

theorem resize (q : ℕ) :
    front (changeFixed q u) recipes (room q u recipes space) aux l p f i =
      front u recipes space aux l p f i := by
  unfold front
  apply congrArg (WhirHonestPhaseReplay.collect p)
  funext x
  unfold branch
  rw [WhirHonestStreamPrefix.samePrefix,WhirHonestWirePrefix.samePrefix]

def check (y : X × State) := WhirHonestQueryRule.verify u (job u recipes space f y) y.2.2

private theorem verify (w : World) (ok : pass u recipes space aux l p f i w) :
    value (OracleProgram.bind (front u recipes space aux l p f i) (check u recipes space f)) w ≠ none := by
  rw [WhirHonestAdaptivePlan.result]
  let y := answer (front u recipes space aux l p f i) w
  exact WhirHonestInstalledRisk.passed u (job u recipes space f y) y.2.2 w ok

theorem transfer (q : ℕ) (w : World)
    (small : cost (front u recipes space aux l p f i) w + u.base.budget ≤ q) (ok : pass u recipes space aux l p f i w) :
    let v := changeFixed q u
    let r := room q u recipes space
    cost (front v recipes r aux l p f i) w ≤ q ∧
    fits v recipes r aux l p f i hl hr u.base.budget w ∧
    matched v recipes r aux l p f i hl hr w := by
  intro v r
  let _ := v.base.nz
  let pre := front v recipes r aux l p f i
  let sel := choose v recipes r f hl hr
  let accept := raw v recipes r f
  let test := check u recipes space f
  have le := (Nat.le_add_left _ _).trans small
  have eq : pre = front u recipes space aux l p f i := resize u recipes space aux l p f i q
  have yes : value (OracleProgram.bind pre test) w ≠ none := by
    rw [eq]
    exact verify u recipes space aux l p f i w ok
  have enough : cost pre w + u.base.budget ≤ q := by rw [eq]; exact small
  have run := fun (y : X × State) (h : value (test y) w ≠ none) =>
    selected u.base.budget v hl hr (job v recipes r f y) y.2.2 w
      (atState q u recipes space (f y.1) y.2 le w h)
  exact ⟨(Nat.le_add_right _ _).trans enough,
    WhirHonestWindowMatched.compose u.base.pow18 u.base.d u.base.ctx u.base.budget q
      pre sel accept test w run yes,
    WhirHonestWireRun.compose u.base.pow18 u.base.d u.base.ctx u.base.budget q
      pre sel accept test w enough run yes⟩

open WhirHonestQueryState (finish)
open WhirHonestWireIndex (changeCase)

private theorem lower {q : ℕ} (c : WhirLogSelection.Case) (hl : 0 < c.gl) (hr : 0 < c.gr)
    (w : World) (le : c.budget ≤ q) (ok : WhirHonestWireLift.Passed c w)
    (h : witnessed (changeCase q c) w) : witnessed c w :=
  WhirHonestStreamTruth.restore c hl hr w q le ok h

private theorem backJob {q : ℕ} (z : WhirHonestQuerySchedule.Job u × World)
    (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair)
    (hl : 0 < u.base.gl) (hr : 0 < u.base.gr) (w : World) (le : u.base.budget ≤ q)
    (ok : WhirHonestWireLift.Passed (compiled (finish u z rs)) w)
    (h : witnessed (changeCase q (compiled (finish u z rs))) w) :
    witnessed (compiled (finish u z rs)) w :=
  lower (compiled (finish u z rs)) hl hr w le ok h

include hl hr in
private theorem original {q : ℕ} (y : X × State) (w : World) (le : u.base.budget ≤ q)
    (ok : value (WhirStatement.verifier (output u recipes space f y)) w ≠ none)
    (h : witnessed (output (changeFixed q u) recipes (room q u recipes space) f y) w) :
    certified (output u recipes space f y) w := by
  unfold output at h
  rw [WhirHonestWireLift.decodedAt q u recipes space (f y.1)] at h
  refine WhirHonestStreamSemantic.recover _ w ?_ ok
  refine backJob u (job u recipes space f y) y.2.2 hl hr w le ?_ h
  exact WhirHonestWireLift.inner u (job u recipes space f y) y.2.2 w
    (WhirHonestInstalledRisk.passed u (job u recipes space f y) y.2.2 w ok)

include hl hr in
theorem restore {q : ℕ} (w : World) (le : u.base.budget ≤ q) (ok : pass u recipes space aux l p f i w)
    (h : witnessed (selectedCase (changeFixed q u) recipes
      (room q u recipes space) aux l p f i w) w) :
    certified (selectedCase u recipes space aux l p f i w) w := by
  unfold selectedCase at h
  rw [resize u recipes space aux l p f i q] at h
  exact original u recipes space f hl hr (answer (front u recipes space aux l p f i) w) w le ok h

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamFrontPass
