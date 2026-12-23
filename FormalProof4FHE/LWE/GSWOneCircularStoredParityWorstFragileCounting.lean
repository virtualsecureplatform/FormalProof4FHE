import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileGuess

/-! # Counting the pairs still uncovered on each line -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "Idx" => Fin (prime k ^ 2)

def leftover (T : Finset (Fin M)) (U : Idx → Finset (Fin N)) (i : Idx) :=
  (edges k T i).filter fun p ↦ ¬∃ x ∈ p, x ∈ U i

theorem unique_edge {T : Finset (Fin M)} {i j : Idx} {p : Finset (Fin N)}
    (hi : p ∈ edges k T i) (hj : p ∈ edges k T j) : i = j := by
  have hp : depth k ≤ prime k :=
    (Nat.pow_le_pow_right (by unfold scale; omega : 0 < scale k)
      (by decide : 2 ≤ 3)).trans (spec k).2.1.le
  obtain ⟨_,hc,ha⟩ := Finset.mem_filter.mp hi
  have hb := (Finset.mem_filter.mp hj).2.2
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hc
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff] at ha hb
  exact Lines.unique hp (fits_grid k) hxy ha.1 ha.2 hb.1 hb.2

theorem leftover_sum (T : Finset (Fin M)) (U : Idx → Finset (Fin N)) :
    (∑ i, (leftover k T U i).card) = (Finset.univ.biUnion (leftover k T U)).card := by
  symm
  apply Finset.card_biUnion
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro p hi hj
  exact hij (unique_edge k (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1)

theorem augment (T : Finset (Fin M)) (U : Idx → Finset (Fin N)) (i : Idx) :
    ∃ V, covers k T i V ∧ V.card ≤ (U i).card + (leftover k T U i).card := by
  have h (p : ↥(leftover k T U i)) : p.val.Nonempty := by
    have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).2.1
    exact Finset.card_pos.mp (by omega)
  choose a ha using h
  refine ⟨U i ∪ Finset.univ.image a,?_,?_⟩
  · intro p hp
    by_cases he : ∃ x ∈ p, x ∈ U i
    · obtain ⟨x,hx,hy⟩ := he
      exact ⟨x,hx,Finset.mem_union_left _ hy⟩
    let v : ↥(leftover k T U i) := ⟨p,Finset.mem_filter.mpr ⟨hp,he⟩⟩
    exact ⟨a v,ha v,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)⟩
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  simpa using (Finset.card_image_le (s := Finset.univ) (f := a))

theorem find_line (T : Finset (Fin M)) (U : Idx → Finset (Fin N)) (l : ℕ)
    (h : (∑ i, (U i).card) + (Finset.univ.biUnion (leftover k T U)).card <
      prime k ^ 2 * (l+1)) :
    ∃ i V, covers k T i V ∧ V.card ≤ l := by
  rw [← leftover_sum,← Finset.sum_add_distrib] at h
  by_contra! hn
  apply h.not_ge
  have hm (i : Idx) : l+1 ≤ (U i).card + (leftover k T U i).card := by
    obtain ⟨V,hv,hc⟩ := augment k T U i
    exact (hn i V hv).trans_le hc
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hm i)

theorem sparse_cover (d l : ℕ) (X : Batch k) (T : Finset (Fin M))
    (ht : certifies k f d X T) (hc : (pairs k T).card ≤ scale k ^ 6 * (l+1)) :
    covered k f d l X := by
  let U : Idx → Finset (Fin N) := fun _ ↦ ∅
  have hs : Finset.univ.biUnion (leftover k T U) ⊆ pairs k T := by
    intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
  have h := ((Finset.card_le_card hs).trans hc).trans_lt
    (Nat.mul_lt_mul_of_pos_right (prime_bounds k).1 (Nat.succ_pos l))
  obtain ⟨i,V,hv,hl⟩ := find_line k T U l (by simpa [U] using h)
  exact ⟨T,i,V,ht,hv,hl⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
