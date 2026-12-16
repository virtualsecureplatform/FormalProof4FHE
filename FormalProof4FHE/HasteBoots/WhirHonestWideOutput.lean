module
public import FormalProof4FHE.HasteBoots.WhirHonestWideLookup
public import FormalProof4FHE.HasteBoots.WhirHonestWideStage

@[expose] public section
/-! Bound incorrect output on the original verifier with no external size, fuel or cost premise. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWideOutput
open MeasureTheory
open WhirFixedAssignment (Fixed)
noncomputable section
open WhirHonestQueryRule (verifier)

open WhirHonestAdaptivePlan (value)
open InputIndexedOracle NativeTranscript
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open NativeRootMessage (Digest)
open WhirHonestRuleRisk (violation)

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

open WhirHonestWidePrice (ceiling)
open WhirHonestWideRelease (collection overflow bounded)
open WhirHonestShortRelease (formula requests)
open WhirHonestWideLookup (requests_le)
open WhirHonestWideDimensions (roots)

private def Floor (rl rr b : ℕ) := 7*rl ≤ b ∧ 7*rr ≤ b

private theorem base (w : World) (h : WhirHonestWireLift.Passed (WhirFixedAssignment.compiled u) w) :
    Floor u.base.rl u.base.rr u.base.budget :=
  WhirHonestWideStage.accepted (WhirFixedAssignment.compiled u) h

private theorem sizes (p : WhirHonestAdaptivePlan.Packet u)
    (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) (w : World)
    (h : WhirHonestWireLift.Passed
      (WhirFixedAssignment.compiled (WhirHonestQuerySelector.writeRoots u p rs)) w) :
    Floor u.base.rl u.base.rr u.base.budget :=
  base (WhirHonestQuerySelector.writeRoots u p rs) w h

private theorem selected (z : WhirHonestQuerySchedule.Job u × World)
    (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) (w : World)
    (ok : value (WhirHonestQueryRule.verify u z rs) w ≠ none) :
    7*u.base.rl ≤ u.base.budget ∧ 7*u.base.rr ≤ u.base.budget :=
  sizes (WhirHonestQueryState.base u z) (WhirHonestQueryState.packet u z) rs w
    (WhirHonestWireLift.inner u z rs w ok)

theorem acceptedSizes (w : World)
    (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    7*u.base.rl ≤ u.base.budget ∧ 7*u.base.rr ≤ u.base.budget := by
  unfold verifier at ok
  split at ok
  · rw [WhirHonestAdaptivePlan.result] at ok
    exact selected u _ _ w ok
  · exact (ok rfl).elim

theorem dimensions (w : World)
    (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    u.base.budget * u.base.n ≤ 2^140 ∧ collection u l 8 + u.base.budget ≤ ceiling := by
  have size := acceptedSizes u recipes space aux l fields w ok
  unfold verifier at ok
  split at ok
  · rename_i guard
    obtain ⟨cap,hn,_⟩ := (WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
      u.base.budget u.base.n).mp guard
    refine ⟨hn,?_⟩
    unfold collection
    rw [formula]
    have r := roots l
    have le := Nat.mul_le_mul (requests_le u) (show min u.base.fuel 8 + 3 ≤ 11 by omega)
    unfold ceiling
    omega
  · exact (ok rfl).elim

theorem tail (small : collection u l 8 + u.base.budget ≤ ceiling) :
    overflow u l 8 ≤ 1 / 2^105 := by
  unfold overflow
  split
  · exact bot_le
  · rename_i large
    unfold collection at small
    rw [min_eq_right (le_of_not_ge large)] at small
    have le := (Nat.le_add_right _ _).trans (small.trans (by decide : ceiling ≤ 2^49))
    have h : (WhirHonestShortHistory.count l u 8 : ENNReal) ≤ 2^49 := by exact_mod_cast le
    refine (mul_le_mul' h WhirHonestShortReserve.eight).trans ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num

theorem precise : law (violation u recipes space aux l fields) ≤ 3 / 2^81 := by
  by_cases yes : ∃ w, value (verifier u recipes space aux l fields) w ≠ none
  · obtain ⟨w,ok⟩ := yes
    obtain ⟨hn,small⟩ := dimensions u recipes space aux l fields w ok
    exact (bounded u recipes space aux l fields ceiling 8 (by decide) small).trans
      ((add_le_add le_rfl (tail u l small)).trans
        (WhirHonestWidePrice.precise u.base.pow18 u.base.budget u.base.n hn))
  · refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
    exact fun v bad => False.elim (yes ⟨v,bad.2⟩)

theorem output : law (violation u recipes space aux l fields) ≤ 1 / 2^79 := by
  refine (precise u recipes space aux l fields).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirHonestWideOutput
