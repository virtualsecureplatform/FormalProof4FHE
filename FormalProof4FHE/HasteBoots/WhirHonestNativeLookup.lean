module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeBounds

@[expose] public section
/-! Allocate the 18 blind rotation and 13 key switching requests before deduplication. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeLookup
open NativeFields (Goldilocks)
open WhirLookupLayout (Key Rep Req repetitions requests slots unique heights)
open WhirLookupRegistration (Setup)
open WhirLookupTop (first masks)
open WhirStageWeights (usable)
open WhirGkrTerminal (start)
noncomputable section

def brSizes : List ℕ :=
  [257,257,257,257,256,256,256,256,1021,257,257,257,257,256,256,256,256,1021]

def ksSizes : List ℕ := [32,64,64,64,64,64,64,64,64,64,64,64,31]

abbrev Tables (sizes : List ℕ) := (i : Fin sizes.length) →
  Fin (sizes.get i) → List Goldilocks

variable {sizes : List ℕ} (data : Tables sizes)

def keys := List.ofFn fun i => (⟨1,List.ofFn (data i)⟩ : Key)

theorem count : slots (keys data) = sizes.length := by
  have one : requests (keys data) = fun _ => 1 := by
    funext i
    obtain ⟨j,eq⟩ := List.mem_ofFn.mp (List.get_mem (keys data) i)
    unfold requests
    rw [← eq]
  rw [slots,one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  exact List.length_ofFn

theorem total (xs : List Key) :
    WhirLookupLayout.length xs ≤ (xs.map (fun k => k.table.length)).sum := by
  have found (i : Rep xs) : ∃ j : Req xs, xs.get j = (unique xs).get i := by
    have mem := (WhirLookupLayout.folded xs [] _).mp
      (show (unique xs).get i ∈ unique xs from List.get_mem _ i)
    exact List.mem_iff_get.mp (mem.resolve_left (by simp))
  choose f same using found
  have inj : Function.Injective f := by
    intro i j eq
    apply (WhirLookupLayout.distinct xs).get_inj_iff.mp
    rw [← same i,← same j,eq]
  have eq : (xs.map (fun k => k.table.length)).sum =
      ∑ i : Req xs, (xs.get i).table.length := by
    rw [← List.sum_ofFn,← Function.comp_def (f := fun k : Key => k.table.length) (g := xs.get),
      ← List.map_ofFn,List.ofFn_get]
  rw [eq]
  exact Finset.sum_le_sum_of_injOn f inj.injOn (Finset.subset_univ _)
    (fun i _ => by rw [same]; exact le_rfl) (fun _ _ _ => Nat.zero_le _)

theorem height : WhirLookupLayout.length (keys data) ≤ sizes.sum := by
  refine (total _).trans ?_
  simp only [keys,List.map_ofFn,Function.comp_def,List.length_ofFn,List.ofFn_get,le_refl]

variable (b : Tables brSizes) (d : Tables ksSizes)

theorem brHeight : WhirLookupLayout.length (keys b) ≤ 6146 := height b
theorem ksHeight : WhirLookupLayout.length (keys d) ≤ 767 := height d

theorem brMasks : masks 20 = 2600 := by decide
theorem ksMasks : masks 10 = 700 := by decide

def br : Setup := ⟨keys b,0,20,by
  rw [first,count,brMasks]
  have h := brHeight b
  have u : usable = 32264 := by decide
  have l : brSizes.length = 18 := rfl
  omega⟩

def ks : Setup := ⟨keys d,21504,10,by
  rw [first,count,ksMasks]
  have h := ksHeight d
  have u : usable = 32264 := by decide
  have l : ksSizes.length = 13 := rfl
  omega⟩

theorem split : start (br b) ≤ (ks d).off := by
  unfold start WhirTopFraction.masks WhirTopFraction.start first
  simp only [br,ks,count,brMasks,show brSizes.length = 18 from rfl]
  have := brHeight b
  omega

theorem endAt : start (ks d) ≤ 27239 := by
  unfold start WhirTopFraction.masks WhirTopFraction.start first
  simp only [ks,count,ksMasks,show ksSizes.length = 13 from rfl]
  have := ksHeight d
  omega

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeLookup
