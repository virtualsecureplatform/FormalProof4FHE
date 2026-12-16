module
public import FormalProof4FHE.HasteBoots.WhirHonestWideRelease

@[expose] public section
/-! A layout-independent request bound for the original verifier at full preflight budget. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWideDimensions
open MeasureTheory
open WhirHonestQueryRule (verifier)

open WhirHonestAdaptivePlan (value)
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open NativeRootMessage (Digest)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

open WhirHonestWidePrice (limit)
open WhirHonestWideRelease (collection overflow bounded)
open WhirHonestShortRelease (formula requests)
open WhirHonestRuleRisk (violation)

def fits := collection u l 8 + u.base.budget ≤ limit

theorem previous (old : WhirHonestShortRelease.fits u l) : fits u l :=
  le_trans old (by decide : 2^46 ≤ limit)

theorem roots : WhirHonestFourRoots.budget l ≤ 2^18 := by
  have one (i : WhirGroupSlots.Row) : WhirHonestRootSelector.Row.cost l i ≤ 2^16 := by
    unfold WhirHonestRootSelector.Row.cost
    split <;> decide
  unfold WhirHonestFourRoots.budget WhirHonestFourRoots.total
  exact (Nat.add_le_add (one 0) (Nat.add_le_add (one 1) (Nat.add_le_add (one 2) (one 3)))).trans
    (by decide)

theorem dimensions (small : requests u ≤ 1199467182637) (cap : u.base.budget ≤ 2^46) :
    fits u l := by
  unfold fits collection
  rw [formula]
  have le := Nat.mul_le_mul small (show min u.base.fuel 8 + 3 ≤ 11 by omega)
  have := roots l
  unfold limit
  omega

theorem tail (h : fits u l) : overflow u l 8 ≤ 1 / 2^107 := by
  unfold overflow
  split
  · exact bot_le
  · rename_i large
    unfold fits collection at h
    rw [min_eq_right (le_of_not_ge large)] at h
    exact WhirHonestWidePrice.tail _ ((Nat.le_add_right _ _).trans h)

private theorem guard (w : World) (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    u.base.budget ≤ 2^46 ∧ u.base.budget * u.base.n ≤ 2^140 := by
  have pass : WhirHonestQueryState.preflight u.base = true := by
    unfold verifier at ok
    split at ok
    · assumption
    · exact (ok rfl).elim
  obtain ⟨a,b,_⟩ := (WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
    u.base.budget u.base.n).mp pass
  exact ⟨a,b⟩

theorem output (room : u.base.budget ≤ 2^46 → fits u l) :
    law (violation u recipes space aux l fields) ≤ 1 / 2^81 := by
  by_cases yes : ∃ w, value (verifier u recipes space aux l fields) w ≠ none
  · obtain ⟨w,ok⟩ := yes
    obtain ⟨cap,hn⟩ := guard u recipes space aux l fields w ok
    have h := room cap
    exact (bounded u recipes space aux l fields limit 8 (by decide) h).trans
      ((add_le_add le_rfl (tail u l h)).trans
        (WhirHonestWidePrice.output u.base.pow18 u.base.budget u.base.n hn))
  · refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
    exact fun v bad => False.elim (yes ⟨v,bad.2⟩)

theorem anyLayout (small : requests u ≤ 1199467182637) :
    law (violation u recipes space aux l fields) ≤ 1 / 2^81 :=
  output u recipes space aux l fields (dimensions u l small)

end
end FormalProof4FHE.HasteBoots.WhirHonestWideDimensions
