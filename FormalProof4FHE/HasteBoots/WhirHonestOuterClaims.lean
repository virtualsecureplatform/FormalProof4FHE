module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveClaims
public import FormalProof4FHE.HasteBoots.WhirHonestOuterRisk

@[expose] public section
/-! All registered claims at the parent returned on outer acceptance. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestOuterClaims
open MeasureTheory
open WhirHonestAdaptiveClaims (sound completed)
open WhirHonestWidePrice (limit)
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
open WhirHonestAdaptiveWire (select)
open WhirHonestAdaptivePlan (value result)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

def certified (w : World) :=
  let _ := u.base.nz
  ∃ (hl : 0 < u.base.gl) (hr : 0 < u.base.gr),
    let s := select u recipes space fields hl hr (value (collectState u recipes space aux l fields) w)
    ∃ a, completed u.base.pow18 u.base.d u.base.ctx u.base.budget s w a ∧ sound s a

private theorem primary (hl : 0 < u.base.gl) (hr : 0 < u.base.gr) (w : World)
    (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    let _ := u.base.nz
    let s := select u recipes space fields hl hr (value (collectState u recipes space aux l fields) w)
    ∃ a, completed u.base.pow18 u.base.d u.base.ctx u.base.budget s w a := by
  let _ := u.base.nz
  unfold verifier at ok
  split at ok
  · rw [result] at ok
    obtain ⟨⟨a,p,o⟩,hit⟩ := WhirHonestOuterTransfer.inner u hl hr _ _ w ok
    exact ⟨a,p,o,hit⟩
  · exact (ok rfl).elim

set_option maxHeartbeats 1600000 in
theorem acceptedClaims (hq : WhirHonestOuterTransfer.limit u l ≤ limit)
    (hn : u.base.budget * u.base.n ≤ 2^140) :
    law {w | value (verifier u recipes space aux l fields) w ≠ none ∧
      ¬ certified u recipes space aux l fields w} ≤ 1 / 2^81 := by
  let _ := u.base.nz
  by_cases pos : 0 < u.base.gl ∧ 0 < u.base.gr
  · let pre := collectState u recipes space aux l fields
    let choose := select u recipes space fields pos.1 pos.2
    obtain ⟨e,se,he⟩ := WhirHonestAdaptiveClaims.simultaneous u.base.pow18 u.base.d u.base.ctx
      limit u.base.budget pre choose (WhirHonestNonceState.guarded u recipes space aux l fields)
      WhirHonestWidePrice.range.2
    refine (measure_mono ?_).trans (se.trans ((le_add_right le_rfl).trans
      (WhirHonestWidePrice.output _ _ _ hn)))
    rintro w ⟨ok,no⟩
    by_contra out
    obtain ⟨a,hit⟩ := primary u recipes space aux l fields pos.1 pos.2 w ok
    apply no
    refine ⟨pos.1,pos.2,a,hit,he w out ?_ a hit⟩
    obtain ⟨p,o,done⟩ := hit
    exact (Nat.add_le_add (WhirHonestOuterCost.collector l w u recipes space aux fields)
      ((WhirPrefixCongruence.done u.base.budget _).mp done).1).trans hq
  · refine (measure_mono (t := (∅ : Set World)) ?_).trans ?_
    · exact fun w h => (pos (WhirHonestOuterRisk.groups u recipes space aux l fields w h.1)).elim
    · rw [measure_empty]
      exact zero_le

end
end FormalProof4FHE.HasteBoots.WhirHonestOuterClaims
