module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamPrefix
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveReceipts
import all FormalProof4FHE.HasteBoots.WhirHonestFallbackRun
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRoot

@[expose] public section
/-! Bound fallback use on the installed transcript and recover its receipt evidence. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamCapture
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

open WhirHonestInstalledState (pre)
open WhirHonestWireRun (selectedRaw)
open WhirHonestAdaptiveReceipts (Captured capture evidence recordedOf minimum)
open WhirHonestFallbackRun (combine length)
open WhirHonestAdaptiveRoot (Same atRoot starts)
open WhirHonestQueryPhases (initial)
open WhirHonestFourRoots (budget)
open WhirHonestWireReady (Sampled)
open WhirHonestAdaptivePlan (value)
open WhirSharedMachine (history)

def Matched (w : World) :=
  let _ := u.base.nz
  let pre := pre u recipes space aux l fields
  let sel := select u recipes space fields posL posR
  ∃ v, value (selectedRaw u recipes space fields (answer pre w)) w = some v ∧
    (history (step u.base.k) u.base.budget
      (program u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel) w).1 = .inr (some v)

def Fits (b : ℕ) (w : World) :=
  let _ := u.base.nz
  let pre := pre u recipes space aux l fields
  let sel := select u recipes space fields posL posR
  WhirHonestWindowScalar.Fits pre u.base.budget b (step u.base.k)
    (program u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel) w

theorem state (w : World) :
    let _ := u.base.nz
    Captured u.base.pow18 u.base.d u.base.ctx u.base.budget (pre u recipes space aux l fields)
      (select u recipes space fields posL posR) (evidence u recipes space fields posL posR)
      ((u.base.gl + u.base.gr) * 21 + 40) w := by
  intro inst
  refine capture _ _ _ _ _ _ _ _ _ ?_ ?_
  · intro st prog a p o ok
    exact recordedOf u posL posR (read u recipes space fields st.1) st.2
      (prog := prog) (p := p) (o := o) ok
  · intro st a log ok
    exact minimum u posL posR (read u recipes space fields st.1) st.2 w a log ok

set_option maxHeartbeats 400000 in
theorem charge (room : budget l ≤ u.base.budget) :
    ∃ b : Set World, law b ≤ WhirPriorScalars.rate u.base.budget 1 ∧
      ∀ w ∉ b, Matched u recipes space aux l fields posL posR w →
        Same (pre u recipes space aux l fields) w ∧
        Sampled u w (read u recipes space fields (answer (pre u recipes space aux l fields) w).1) := by
  let _ := u.base.nz
  obtain ⟨b,cost,good⟩ := combine u recipes space fields posL posR
    (pre u recipes space aux l fields) (initial u recipes aux l)
    (by unfold initial WhirHonestRootSchedule.pick; exact WhirHonestFallbackKeys.initial _ _ _ _) (length u recipes aux l room)
    (WhirHonestStreamPrefix.initialRoots u recipes space aux l fields)
    (WhirHonestStreamPrefix.live u recipes space aux l fields)
    (state u recipes space aux l fields posL posR)
  refine ⟨b,cost,?_⟩
  rintro w out ⟨⟨a,v,o⟩,_,hit⟩
  exact good w out a v o hit

theorem bound (w : World) (same : Same (pre u recipes space aux l fields) w) :
    let _ := u.base.nz
    WhirHonestAdaptiveRoot.Bound u.base.pow18 u.base.d u.base.ctx u.base.budget
      (pre u recipes space aux l fields) (select u recipes space fields posL posR) w := by
  intro inst
  exact atRoot w u.base.pow18 u.base.d u.base.ctx u.base.budget
    (pre u recipes space aux l fields) (select u recipes space fields posL posR)
    (fun st => starts u posL posR (read u recipes space fields st.1) st.2) same

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamCapture
