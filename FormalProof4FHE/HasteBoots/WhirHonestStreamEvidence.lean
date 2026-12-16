module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamStages
import all FormalProof4FHE.HasteBoots.WhirHonestWideEvidence
import all FormalProof4FHE.HasteBoots.WhirHonestWireReport
import all FormalProof4FHE.HasteBoots.WhirHonestScalarRelease
import all FormalProof4FHE.HasteBoots.WhirHonestMeasuredRelease

@[expose] public section
/-! Derive the complete installed wire report on one shared exception set. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamEvidence
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestQueryState (collectState)
open WhirFixedAssignment (Fixed)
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
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

open WhirHonestInstalledState (pre guarded)
open WhirHonestStreamCapture (Fits Matched)
open WhirHonestWideEvidence (price)
open WhirHonestWidePrice (ceiling)
open WhirHonestWindowStages (Routes)
open WhirHonestAdaptivePlan (cost value)
open WhirHonestWireRelease (result)

def Report (w : World) :=
  let _ := u.base.nz
  let pre := pre u recipes space aux l fields
  let st := answer pre w
  let z := WhirHonestQueryPhases.read u recipes space fields st.1
  let joint := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre
    (select u recipes space fields posL posR)
  ∃ a p o, value (WhirHonestWireRun.selectedRaw u recipes space fields st) w = some (a,p,o) ∧
    (history (step u.base.k) u.base.budget joint w).1 = .inr (some (a,p,o)) ∧
    result u posL posR z st.2 joint w a p o

theorem groups (hq : u.base.budget = ceiling) (w : World)
    (matched : Matched u recipes space aux l fields posL posR w) :
    u.base.gl ≤ 2^64 ∧ u.base.gr ≤ 2^64 := by
  let _ := u.base.nz
  obtain ⟨⟨a,p,o⟩,_,hit⟩ := matched
  have h := (WhirHonestStreamCapture.state u recipes space aux l fields posL posR w a p o hit).2
  unfold ceiling at hq
  constructor <;> omega

theorem certified (cap : ℕ) (routes : Routes u) (hq : u.base.budget = ceiling)
    (hl : u.base.gl ≤ 2^64) (hr : u.base.gr ≤ 2^64) (hn : cap * u.base.n ≤ 2^140) :
    ∃ e : Set World, law e + 1 / 2^105 ≤ 1 / 2^78 ∧ ∀ w ∉ e,
      cost (pre u recipes space aux l fields) w ≤ u.base.budget →
      Fits u recipes space aux l fields posL posR cap w →
      Matched u recipes space aux l fields posL posR w →
      u.claim.output = WhirPbsRelation.result u.claim ∧
        Report u recipes space aux l fields posL posR w := by
  let _ := u.base.nz
  let pre := pre u recipes space aux l fields
  let sel := select u recipes space fields posL posR
  let start := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel
  have room : WhirHonestFourRoots.budget l ≤ u.base.budget := by
    rw [hq]
    exact (WhirHonestWideDimensions.roots l).trans (by decide)
  obtain ⟨e,se,he⟩ := WhirHonestStreamStages.protectedRun u recipes space aux l fields posL posR
    cap routes hq hl hr hn
  obtain ⟨f,sf,hf⟩ := WhirHonestMainProtection.general u start pre
    (fun st => WhirHonestQueryPhases.read u recipes space fields st.1)
    (WhirHonestNonceScope.trials (guarded u recipes space aux l fields))
  obtain ⟨g,sg,hg⟩ := WhirHonestMeasuredRelease.forPrefix u recipes space fields pre
    (guarded u recipes space aux l fields) posL posR
  obtain ⟨b,sb,hb⟩ := WhirHonestStreamCapture.charge u recipes space aux l fields posL posR room
  have fg := (measure_union_le f g).trans (add_le_add sf sg)
  have all := (measure_union_le e (f ∪ g)).trans (add_le_add se fg)
  refine ⟨(e ∪ (f ∪ g)) ∪ b,(add_le_add ((measure_union_le _ _).trans
    (add_le_add all sb)) le_rfl).trans (price _ hq),?_⟩
  intro w out len fit hit
  simp only [Set.mem_union,not_or] at out
  obtain ⟨root,ok⟩ := hb w out.2 hit
  obtain ⟨safe,wire⟩ := he w out.1.1 fit root
  refine ⟨?_,WhirHonestScalarRelease.applyTests u recipes space fields posL posR pre w
    (hg w out.1.2.2 len) ?_⟩
  case refine_2 =>
    refine WhirHonestWireReport.combine u recipes space fields posL posR pre w hit
      (WhirHonestStreamPrefix.clean u recipes space aux l fields w)
      (WhirHonestStreamCapture.bound u recipes space aux l fields posL posR w root)
      ok wire safe.1 ?_ ?_ safe.2.2.2 (hf w out.1.2.1)
    · intro x done t rs
      dsimp only [pre]
      rw [WhirHonestStreamPrefix.common]
      exact safe.2.1 x done t rs
    · intro x done t rs
      dsimp only [pre]
      rw [WhirHonestStreamPrefix.common]
      exact safe.2.2.1 x done t rs
  obtain ⟨v,_,done⟩ := hit
  exact WhirHonestAdaptiveOutput.output u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel
    u.claim (WhirHonestAdaptiveOutput.installed u recipes space fields posL posR) w safe.1 v done

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamEvidence
