module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamClaims
public import FormalProof4FHE.HasteBoots.WhirHonestPrimaryObserved
import all FormalProof4FHE.HasteBoots.WhirHonestOuterClaims

@[expose] public section
/-! Use actual primary work with the compressed collector, without a sampler tail. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamMeasured
open MeasureTheory
open WhirHonestAdaptiveClaims (sound completed)
open WhirHonestStreamClaims (bad dimensions included registered)
open WhirHonestWidePrice (limit)
open WhirHonestPrimarySize (work)
open WhirHonestStreamCache (packed exactReplay guarded)
open WhirGroundQueries (answer)
open WhirHonestOuterClaims (certified)
open WhirHonestStreamHistory (count packedCost)
open WhirHonestWideOpening (price)
open WhirHonestAdaptiveWire (select)
open WhirHonestRuleRisk (violation)
open WhirHonestWideLookup (requests_le)
open WhirHonestWideDimensions (roots)
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestQueryState (collectState)
open WhirHonestQueryRule (verifier)
open WhirHonestAdaptivePlan (value cost charge)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

def fits (q : ℕ) (w : World) :=
  cost (packed (collectState u recipes space aux l fields)) w +
    work u recipes space aux l fields w ≤ q

private theorem primaryCost (hl : 0 < u.base.gl) (hr : 0 < u.base.gr) (w : World) :
    let _ := u.base.nz
    let s := select u recipes space fields hl hr (answer (collectState u recipes space aux l fields) w)
    cost (WhirHonestOuterRun.core u.base.pow18 u.base.d u.base.ctx u.base.budget s) w =
      work u recipes space aux l fields w := by
  have eq := WhirHonestPrimarySize.splitCost u recipes space aux l fields hl hr w
  unfold WhirHonestPrimaryRun.lengthAt WhirHonestAdaptiveVerifier.program at eq
  rw [charge] at eq
  exact Nat.add_left_cancel eq

set_option maxHeartbeats 1600000 in
theorem observed (q : ℕ) (hq : q ≤ 2^128) :
    law {w | w ∈ bad u recipes space aux l fields ∧ fits u recipes space aux l fields q w} ≤
      price u.base.pow18 q u.base.budget u.base.n := by
  let _ := u.base.nz
  by_cases pos : 0 < u.base.gl ∧ 0 < u.base.gr
  · let pre := collectState u recipes space aux l fields
    let choose := select u recipes space fields pos.1 pos.2
    obtain ⟨e,se,he⟩ := WhirHonestAdaptiveClaims.simultaneous u.base.pow18 u.base.d u.base.ctx
      q u.base.budget (packed pre) choose (guarded pre) hq
    refine (measure_mono ?_).trans se
    rintro w ⟨⟨ok,no⟩,fit⟩
    by_contra out
    obtain ⟨a,hit⟩ := WhirHonestOuterClaims.primary u recipes space aux l fields pos.1 pos.2 w ok
    have good := he w out
    dsimp only at good
    rw [(exactReplay pre (WhirHonestNonceState.guarded u recipes space aux l fields) w).1] at good
    apply no
    refine ⟨pos.1,pos.2,a,hit,good ?_ a hit⟩
    exact (Nat.add_le_add_left (primaryCost u recipes space aux l fields pos.1 pos.2 w).le _).trans fit
  · refine (measure_mono (t := (∅ : Set World)) ?_).trans (measure_empty.le.trans bot_le)
    exact fun w h => (pos (WhirHonestOuterRisk.groups u recipes space aux l fields w h.1.1)).elim

theorem window :
    law {w | w ∈ bad u recipes space aux l fields ∧ fits u recipes space aux l fields limit w} ≤
      1 / 2^81 := by
  by_cases yes : ∃ w, value (verifier u recipes space aux l fields) w ≠ none
  · obtain ⟨w,ok⟩ := yes
    have hn := (dimensions u recipes space aux l fields w ok).1
    exact (observed u recipes space aux l fields limit WhirHonestWidePrice.range.2).trans
      ((le_add_right le_rfl).trans (WhirHonestWidePrice.output _ _ _ hn))
  · refine (measure_mono (t := (∅ : Set World)) ?_).trans (measure_empty.le.trans bot_le)
    exact fun w h => (yes ⟨w,h.1.1⟩).elim

theorem short :
    law {w | w ∈ bad u recipes space aux l fields ∧
      work u recipes space aux l fields w ≤ 53176380189155} ≤ 1 / 2^81 := by
  refine (measure_mono ?_).trans (window u recipes space aux l fields)
  rintro w ⟨badRun,small⟩
  refine ⟨badRun,(Nat.add_le_add_right (packedCost l w u recipes space aux fields) _).trans ?_⟩
  obtain ⟨left,right,_⟩ := WhirHonestPrimarySize.bounds u recipes space aux l fields w badRun.1
  rw [WhirHonestStreamHistory.formula]
  have r := roots l
  have h := requests_le u
  unfold limit
  omega

theorem configured (le : u.base.budget ≤ 53176380189155) :
    law (bad u recipes space aux l fields) ≤ 1 / 2^81 := by
  refine (measure_mono ?_).trans (short u recipes space aux l fields)
  exact fun w h => ⟨h,(WhirHonestPrimarySize.bounds u recipes space aux l fields w h.1).2.2.trans le⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamMeasured
