module
public import FormalProof4FHE.HasteBoots.WhirHonestWideDimensions

@[expose] public section
/-! Derive a uniform lookup cost from the memory allocation already present in each setup. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWideLookup
open WhirLookupLayout (Key Rep Req repetitions requests slots unique)
open WhirLookupRegistration (Setup)
open WhirLookupTop (masks)
open WhirHonestShortRelease (draws)
open WhirFixedAssignment (Fixed)
noncomputable section

theorem repetitions_le (xs : List Key) : WhirLookupLayout.count xs ≤ slots xs := by
  have found (i : Rep xs) : ∃ j : Req xs, xs.get j = (unique xs).get i := by
    have mem := (WhirLookupLayout.folded xs [] _).mp
      (show (unique xs).get i ∈ unique xs from List.get_mem _ i)
    exact List.mem_iff_get.mp (mem.resolve_left (by simp))
  choose f same using found
  have inj : Function.Injective f := by
    intro i j eq
    apply (WhirLookupLayout.distinct xs).get_inj_iff.mp
    rw [← same i,← same j,eq]
  exact Finset.sum_le_sum_of_injOn f inj.injOn (Finset.subset_univ _)
    (fun i _ => by rw [requests,same]; exact le_rfl) (fun _ _ _ => Nat.zero_le _)

theorem layers (s : Setup) :
    4 * WhirHonestLookupCost.draws (s := s) (List.finRange s.layers) ≤ masks s.layers := by
  unfold WhirHonestLookupCost.draws masks
  rw [Nat.mul_comm,← List.ofFn_eq_map,List.sum_ofFn]
  apply Nat.mul_le_mul_right
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_le_sum
  intro i hi
  rw [dite_eq_left (Finset.mem_range.mp hi)]
  change i + 3 ≤ 1 + 3*(i+1)
  omega

theorem setup (s : Setup) : draws s ≤ 8065 := by
  have cap := s.fits
  unfold WhirLookupTop.first at cap
  have space : WhirStageWeights.usable = 32264 := by decide
  have groups := repetitions_le s.keys
  have cost := layers s
  unfold draws
  omega

theorem requests_le (u : Fixed) :
    WhirHonestShortRelease.requests u ≤ u.base.rl + u.base.rr + 16144 := by
  unfold WhirHonestShortRelease.requests
  have left := setup u.base.br
  have right := setup u.base.ks
  omega

open MeasureTheory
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

theorem output (small : u.base.rl + u.base.rr ≤ 1199467166493) :
    law (violation u recipes space aux l fields) ≤ 1 / 2^81 :=
  WhirHonestWideDimensions.anyLayout u recipes space aux l fields
    ((requests_le u).trans (by omega))

end
end FormalProof4FHE.HasteBoots.WhirHonestWideLookup
