import FormalProof4FHE.LWE.GSWOneCircularFieldBlocksLines

/-! # Counting selected pairs at the native parameters -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.FieldBlocks
open Filter
open PairPacking (Meets Packing)

/-! ## Counting all ordered pairs in an arbitrary selection of whole blocks -/

section

variable {n m : ℕ} {I : Type} {H : I → Finset (Fin n)}

def edges (H : I → Finset (Fin n)) (S : Finset I) := S.biUnion fun i ↦ (H i).offDiag

theorem mem {S : Finset I} {p : Fin n × Fin n} :
    p ∈ edges H S ↔ ∃ i ∈ S, Meets (H i) p := by
  simp only [edges,Finset.mem_biUnion,Finset.mem_offDiag,Meets]

theorem separate (h : Packing H m) {i j : I} (hne : i ≠ j) :
    Disjoint (H i).offDiag (H j).offDiag := by
  refine Finset.disjoint_left.mpr fun p hi hj ↦ ?_
  obtain ⟨hx,hy,hp⟩ := Finset.mem_offDiag.mp hi
  obtain ⟨hu,hv,_⟩ := Finset.mem_offDiag.mp hj
  exact hne (h.2 i j _ _ hp hx hy hu hv)

theorem count (h : Packing H m) (S : Finset I) :
    (edges H S).card = S.card * (m*(m-1)) := by
  rw [edges,Finset.card_biUnion (fun _ _ _ _ hn ↦ separate h hn)]
  simp only [Finset.offDiag_card,h.1,Finset.sum_const,smul_eq_mul,Nat.mul_sub,mul_one]

end

def allowance (l s : ℕ) := s / (2*l)

theorem fits (l s : ℕ) : 2*l * allowance l s ≤ s := Nat.mul_div_le _ _

theorem lower {l s : ℕ} (hl : 0 < l) (h : 2*l ≤ s) : s ≤ 4*l*allowance l s := by
  have he : s < (allowance l s + 1) * (2*l) := (Nat.div_lt_iff_lt_mul (by positivity)).mp
    (Nat.lt_succ_self _)
  have hr : 1 ≤ allowance l s := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa)
  nlinarith

theorem area {n m q l : ℕ} (hm : 2 ≤ m) (hn : n < 2*(m*q))
    (hl : 0 < l) (h : 2*l ≤ q^2) :
    n^2 ≤ 32*l*(allowance l (q^2)*(m*(m-1))) := by
  have hu : m^2 ≤ 2*(m*(m-1)) := by
    rw [sq,← mul_assoc,mul_comm 2 m,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  calc
    _ ≤ (2*(m*q))^2 := Nat.pow_le_pow_left hn.le 2
    _ = 4*m^2*q^2 := by ring
    _ ≤ 4*(2*(m*(m-1)))*(4*l*allowance l (q^2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) (lower hl h)
    _ = _ := by ring

/-! ## Whole blocks at the native key length and the reduced LWE dimension -/

section

open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot square_bound)
open IntervalBits (band)
open PrecisionGates (twoWidths)

structure Design (n m l : ℕ) where
  size : ℕ
  plenty : 2*l ≤ size
  blocks : Fin size → Finset (Fin n)
  packed : Packing blocks m
  large : n^2 ≤ 32*l*(allowance l size*(m*(m-1)))

section

variable {n m l : ℕ} (D : Design n m l)

theorem exists_design (hm : 2 ≤ m) (hn : 2*m^2 ≤ n) (hl : 0 < l) (hh : 2*l ≤ m^2) :
    Nonempty (Design n m l) := by
  obtain ⟨q,_,hq,_,h,H,hH⟩ := lines (by omega : 0 < m) hn
  have hp := hh.trans (Nat.pow_le_pow_left hq 2)
  exact ⟨q^2,hp,H,hH,area hm h hl hp⟩

theorem available :
    ∃ S : Finset (Fin D.size), S.card = allowance l D.size ∧
      n^2 ≤ 32*l*(edges D.blocks S).card := by
  have h : allowance l D.size ≤ (Finset.univ : Finset (Fin D.size)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact Nat.div_le_self _ _
  obtain ⟨S,_,he⟩ := Finset.exists_subset_card_eq h
  refine ⟨S,he,?_⟩
  rw [count D.packed,he]
  exact D.large

theorem for_any {S : Finset (Fin D.size)} (he : S.card = allowance l D.size) :
    n^2 ≤ 32*l*(edges D.blocks S).card := by
  rw [count D.packed,he]
  exact D.large

end

abbrev Native (k : ℕ) := Design (dimension k) (twoWidths (atRoot k)) (band k)

theorem fits_key (k : ℕ) (hk : 9 ≤ k) : Nonempty (Native k) := by
  have h : (atRoot k+1)^2 ≤ 9*(k+1) := PrecisionGates.at_root k hk
  have ht : 4*(k+1) ≤ (atRoot k+1)^2 := (square_bound k).trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
  apply exists_design
  · rw [twoWidths]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  · rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq,twoWidths]
    have hp : 324 ≤ (k+1)^3 := (by norm_num : 324 ≤ 10^3).trans
      (Nat.pow_le_pow_left (by omega) _)
    calc
      _ ≤ 2*(2*(9*(k+1)))^2 := by gcongr
      _ = 2*(324*(k+1)^2) := by ring
      _ ≤ 2*((k+1)^3*(k+1)^2) := by gcongr
      _ = _ := by ring
  · unfold band
    positivity
  rw [band,twoWidths]
  have hx := Nat.log_le_self 2 k
  have hu : Nat.log 2 k + 1 ≤ (atRoot k+1)^2 := by omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)).trans (by rw [mul_pow]; omega)

end

end FormalProof4FHE.LWE.GSWOneCircular.FieldBlocks
