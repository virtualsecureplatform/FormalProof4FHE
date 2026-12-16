module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamReplay
public import FormalProof4FHE.HasteBoots.WhirHonestStreamPrice
public import FormalProof4FHE.HasteBoots.WhirHonestWideGate
public import FormalProof4FHE.HasteBoots.WhirHonestOuterClaims
import all FormalProof4FHE.HasteBoots.WhirHonestOuterClaims

@[expose] public section
/-! Simultaneous registered PBS soundness from the existing outer checks alone. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamClaims
open MeasureTheory
open WhirHonestAdaptiveClaims (sound completed)
open WhirHonestStreamPrice (cap)
open WhirHonestOuterClaims (certified)
open WhirHonestStreamHistory (count packedCost)
open WhirHonestWideOpening (price)
open WhirHonestAdaptiveWire (select)
open WhirHonestRuleRisk (violation)
open WhirHonestStreamReplay (selected claims)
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
open WhirHonestAdaptivePlan (value result)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

def bad : Set World :=
  {w | value (verifier u recipes space aux l fields) w ≠ none ∧
    ¬ certified u recipes space aux l fields w}

theorem dimensions (w : World) (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    u.base.budget * u.base.n ≤ 2^140 ∧ count l u + u.base.budget ≤ cap := by
  obtain ⟨left,right⟩ := WhirHonestWideOutput.acceptedSizes u recipes space aux l fields w ok
  unfold verifier at ok
  split at ok
  · rename_i guard
    obtain ⟨le,hn,_⟩ := (WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
      u.base.budget u.base.n).mp guard
    refine ⟨hn,?_⟩
    rw [WhirHonestStreamHistory.formula]
    have r := roots l
    have h := requests_le u
    unfold cap
    omega
  · exact (ok rfl).elim

set_option maxHeartbeats 1600000 in
theorem joint (q : ℕ) (hq : q ≤ 2^128) (room : count l u + u.base.budget ≤ q) :
    law (bad u recipes space aux l fields) ≤ price u.base.pow18 q u.base.budget u.base.n := by
  let _ := u.base.nz
  by_cases pos : 0 < u.base.gl ∧ 0 < u.base.gr
  · let pre := collectState u recipes space aux l fields
    let choose := select u recipes space fields pos.1 pos.2
    have bound := claims u.base.pow18 u.base.d u.base.ctx q u.base.budget pre choose
      (WhirHonestNonceState.guarded u recipes space aux l fields) hq
      (fun w => (Nat.add_le_add_right (packedCost l w u recipes space aux fields) _).trans room)
    refine (measure_mono ?_).trans bound
    rintro w ⟨ok,no⟩
    obtain ⟨a,hit⟩ := WhirHonestOuterClaims.primary u recipes space aux l fields pos.1 pos.2 w ok
    change WhirHonestViewRisk.failure _ _ _ _ _ w
    unfold WhirHonestViewRisk.failure
    rw [selected]
    exact ⟨a,hit,fun good => no ⟨pos.1,pos.2,a,hit,good⟩⟩
  · refine (measure_mono (t := (∅ : Set World)) ?_).trans (measure_empty.le.trans bot_le)
    exact fun w h => (pos (WhirHonestOuterRisk.groups u recipes space aux l fields w h.1)).elim

theorem registered :
    law (bad u recipes space aux l fields) ≤ 5 / 2^83 := by
  by_cases yes : ∃ w, value (verifier u recipes space aux l fields) w ≠ none
  · obtain ⟨w,ok⟩ := yes
    obtain ⟨hn,room⟩ := dimensions u recipes space aux l fields w ok
    exact (joint u recipes space aux l fields cap WhirHonestStreamPrice.range room).trans
      (WhirHonestStreamPrice.full _ _ _ hn)
  · refine (measure_mono (t := (∅ : Set World)) ?_).trans (measure_empty.le.trans bot_le)
    exact fun w h => (yes ⟨w,h.1⟩).elim

theorem smaller (hn : u.base.budget * u.base.n ≤ 2^135) :
    law (bad u recipes space aux l fields) ≤ 1 / 2^81 := by
  by_cases yes : ∃ w, value (verifier u recipes space aux l fields) w ≠ none
  · obtain ⟨w,ok⟩ := yes
    have room := (dimensions u recipes space aux l fields w ok).2
    exact (joint u recipes space aux l fields cap WhirHonestStreamPrice.range room).trans
      (WhirHonestStreamPrice.small _ _ _ hn)
  · refine (measure_mono (t := (∅ : Set World)) ?_).trans (measure_empty.le.trans bot_le)
    exact fun w h => (yes ⟨w,h.1⟩).elim

theorem included : violation u recipes space aux l fields ⊆ bad u recipes space aux l fields := by
  rintro w ⟨ne,yes⟩
  refine ⟨yes,?_⟩
  rintro ⟨hl,hr,a,_,good⟩
  exact ne (good u.claim (WhirHonestAdaptiveOutput.installed u recipes space fields hl hr _ a))

theorem output : law (violation u recipes space aux l fields) ≤ 5 / 2^83 :=
  (measure_mono (included u recipes space aux l fields)).trans
    (registered u recipes space aux l fields)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamClaims
