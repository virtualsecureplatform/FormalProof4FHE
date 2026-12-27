import FormalProof4FHE.LWE.GSWOneCircularGridExposureMoments

/-! # One reference pair for each support -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.GridExposure

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open FreshLabels (Kernel)
open AffineRelations (group terms IsRelation)
open ClassRank (Directions includeShift Supports Fits Energy gap Secure)
open FreshEntropy (reserve Source)
open NativeHints (address relevant body upperPart penalty erase_lower)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RelationNoise (coefficient)
open Finsupp (linearCombination)
open UpperClass (fiber phase)
open ParityGrid (Layout through)
open GridMoments (table supportAt layer)
open NativeHints (expose)
open NativeCarry (shift)

open GridMoments (character sign)
section

variable {t a n : ℕ}
local notation "Subsets" => Finset (Fin t)

theorem single (U : Subsets) (i : Fin t) :
    character (fun j ↦ decide (j = i)) U = if i ∈ U then -1 else 1 := by
  unfold character
  have h (j : Fin t) (hj : j ≠ i) : sign (decide (j = i)) = 1 := by
    simp [hj,sign,GridMoments.bit]
  split
  · rename_i hi
    rw [Finset.prod_eq_single_of_mem i hi (fun j _ ↦ h j)]
    simp [sign,GridMoments.bit]
  rename_i hi
  exact Finset.prod_eq_one fun j hj ↦ h j (by rintro rfl; contradiction)

theorem separate {U V : Subsets} (he : ∀ x, character x U = character x V) : U = V := by
  ext i
  have h := he (fun j ↦ decide (j = i))
  rw [single,single] at h
  split at h <;> split at h <;> first | omega | simp_all

variable (ι : Layout n t (a+2))

theorem self (i : Fin n) : supportAt ι i i = ∅ := by
  apply separate
  intro x
  rw [GridMoments.interaction,GridMoments.twice]
  simp [character]

theorem split_pair (U : Subsets) (hu : U.card ≤ 2*(a+2)) :
    ∃ p : Fin n × Fin n, supportAt ι p.1 p.2 = U := by
  obtain ⟨w,hw,he⟩ := GridMoments.realize U
  obtain ⟨p,hp⟩ := ParityGrid.padded (r := a+2) (w.take (a+2)) (by simp)
  obtain ⟨q,hq⟩ := ParityGrid.padded (r := a+2) (w.drop (a+2))
    (by rw [List.length_drop,hw]; omega)
  refine ⟨(ι p,ι q),separate fun x ↦ ?_⟩
  dsimp
  rw [GridMoments.interaction,ParityGrid.at_slot,ParityGrid.at_slot,hp,hq,
    ← GridMoments.xor,← ParityGrid.append,List.take_append_drop,GridMoments.evaluate,he]

/-- Fix one pair for each support. The translation and the key are not inputs. -/
noncomputable def pivot (U : Subsets) : Fin n × Fin n :=
  if h : U.card ≤ 2*(a+2) then (split_pair ι U h).choose
  else (ι (fun _ ↦ none),ι (fun _ ↦ none))

theorem represents (T : Subsets) (ht : T.card = a+3) :
    supportAt ι (pivot ι T).1 (pivot ι T).2 = T := by
  have hh : T.card ≤ 2*(a+2) := by omega
  rw [pivot,dite_eq_left hh]
  exact (split_pair ι T hh).choose_spec

theorem distinct (T : Subsets) (ht : T.card = a+3) : (pivot ι T).1 ≠ (pivot ι T).2 := by
  intro he
  have h := represents ι T ht
  rw [he,self] at h
  rw [← h,Finset.card_empty] at ht
  omega

theorem digits (M : Subsets → ℤ) (U : Subsets) :
    layer (a+2) M U = ∑ T ∈ U.powersetCard (a+3), M T % 2 := by
  rw [layer,Finset.powersetCard_eq_filter,Finset.sum_filter]

theorem sum_layer (M : Subsets → ℤ) (U : Subsets) :
    layer (a+2) M U = ∑ T ∈ U.powersetCard (a+3),
      layer (a+2) M (supportAt ι (pivot ι T).1 (pivot ι T).2) := by
  rw [digits]
  apply Finset.sum_congr rfl
  intro T ht
  have he := (Finset.mem_powersetCard.mp ht).2
  rw [represents ι T he,digits,← he,Finset.powersetCard_self,Finset.sum_singleton]

end

end FormalProof4FHE.LWE.GSWOneCircular.GridExposure
