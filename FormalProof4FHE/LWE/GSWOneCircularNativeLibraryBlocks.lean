import FormalProof4FHE.LWE.GSWOneCircularNativeAdaptiveGates

/-! # One polynomial list of blocks for all sparse graphs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLibrary
open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Extrapolate (score)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Switch.Slice.Partial.Graph.Gates.Unread (Entries rows heavy minimum loss negligible_loss)
open NativeInterior (Avoids)
open Tangent.Clique.Direct.Reorder.Block
open Sketch (accept)

/-! ## How often a block meets both endpoints of an edge -/

section

variable {n d : ℕ}
local notation "Edge" => Triangle.Index n
local notation "Graph" => Finset (Triangle.Index n)
local notation "Block" => Finset (Fin n)
local notation "blocks" => Finset.powersetCard d (Finset.univ : Finset (Fin n))

def Free (A : Block) (G : Graph) : Prop :=
  ∀ u ∈ G, (Half.pair u).1 ∈ A → (Half.pair u).2 ∉ A

def Sparse (size : ℕ) (G : Graph) : Prop :=
  2 * G.card * size.choose 2 ≤ n.choose 2

def spoiled (size : ℕ) (u : Edge) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard size).filter fun A ↦
    (Half.pair u).1 ∈ A ∧ (Half.pair u).2 ∈ A

theorem edge_count (u : Edge) :
    (spoiled d u).card ≤ (n - 2).choose (d - 2) := by
  let B : Block := {(Half.pair u).1, (Half.pair u).2}
  have hB : B.card = 2 := by
    obtain ⟨i, j, h, rfl⟩ := Triangle.covers u
    simp [B, Half.pair_rank, h.ne]
  have sub : ∀ A ∈ spoiled d u, B ⊆ A := by
    intro A hA
    obtain ⟨_, hi, hj⟩ := Finset.mem_filter.mp hA
    intro i h
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> assumption
  have hcard : (Bᶜ.powersetCard (d - 2)).card = (n - 2).choose (d - 2) := by
    simp [Finset.card_powersetCard, Finset.card_compl, hB]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun A ↦ A \ B)
  · intro A hA
    have ha := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · exact fun i hi ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    · rw [Finset.card_sdiff_of_subset (sub A hA), ha, hB]
  · intro A hA A' hA' he
    change A \ B = A' \ B at he
    exact (Finset.sdiff_union_of_subset (sub A hA)).symm.trans
      ((congrArg (· ∪ B) he).trans (Finset.sdiff_union_of_subset (sub A' hA')))

theorem half (hd : 2 ≤ d) (G : Graph) (hg : Sparse d G) :
    2 * ((blocks).filter fun A ↦ ¬Free A G).card ≤ (blocks).card := by
  have sub : ((blocks).filter fun A ↦ ¬Free A G) ⊆ G.biUnion (spoiled d) := by
    intro A hA
    obtain ⟨hA, hn⟩ := Finset.mem_filter.mp hA
    unfold Free at hn
    push Not at hn
    obtain ⟨u, hu, hi, hj⟩ := hn
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨hA, hi, hj⟩⟩
  have hu := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have hb := hu.trans (Finset.sum_le_sum fun u _ ↦ edge_count (d := d) u)
  rw [Finset.sum_const, smul_eq_mul] at hb
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hd)
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_mul hd]
  calc
    _ ≤ 2 * (G.card * (n - 2).choose (d - 2)) * d.choose 2 := by gcongr
    _ = (2 * G.card * d.choose 2) * (n - 2).choose (d - 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hg

end

/-! ## A common list for all sparse graphs -/

section

variable {n d : ℕ}
local notation "Graph" => Finset (Triangle.Index n)
local notation "Block" => Finset (Fin n)
local notation "blocks" => Finset.powersetCard d (Finset.univ : Finset (Fin n))

theorem cover_half (hd : 2 ≤ d) (hn : d ≤ n) (S : Finset Graph)
    (hs : ∀ G ∈ S, Sparse d G) :
    ∃ A : Block, A.card = d ∧ 2 * (S.filter fun G ↦ ¬Free A G).card ≤ S.card := by
  have hp : (blocks).Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hn)
  obtain ⟨A, ha, hmin⟩ := Finset.exists_min_image (blocks)
    (fun B ↦ (S.filter fun G ↦ ¬Free B G).card) hp
  refine ⟨A, (Finset.mem_powersetCard.mp ha).2, ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Finset.card_pos.mpr hp)
  calc
    _ = ∑ _B ∈ (blocks), 2 * (S.filter fun G ↦ ¬Free A G).card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ B ∈ (blocks), 2 * (S.filter fun G ↦ ¬Free B G).card :=
      Finset.sum_le_sum fun B hb ↦ Nat.mul_le_mul_left _ (hmin B hb)
    _ = ∑ G ∈ S, 2 * ((blocks).filter fun B ↦ ¬Free B G).card := by
      simp only [Finset.card_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _G ∈ S, (blocks).card :=
      Finset.sum_le_sum fun G hg ↦ half hd G (hs G hg)
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

theorem shrink (hd : 2 ≤ d) (hn : d ≤ n) (m : ℕ) (S : Finset Graph)
    (hs : ∀ G ∈ S, Sparse d G) (h : S.card < 2 ^ m) :
    ∃ B : Fin m → Block, (∀ i, (B i).card = d) ∧ ∀ G ∈ S, ∃ i, Free (B i) G := by
  induction m generalizing S with
  | zero =>
    have he : S = ∅ := Finset.card_eq_zero.mp (by simpa using h)
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp [he]⟩
  | succ m ih =>
    obtain ⟨A, ha, hh⟩ := cover_half hd hn S hs
    rw [pow_succ] at h
    obtain ⟨B, hb, hgood⟩ := ih (S.filter fun G ↦ ¬Free A G)
      (fun G hg ↦ hs G (Finset.mem_filter.mp hg).1) (by omega)
    refine ⟨Fin.cons A B, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using ha
      | succ j => simpa only [Fin.cons_succ] using hb j
    · intro G hg
      by_cases hf : Free A G
      · exact ⟨0, by simpa only [Fin.cons_zero] using hf⟩
      obtain ⟨i, hi⟩ := hgood G (Finset.mem_filter.mpr ⟨hg, hf⟩)
      exact ⟨i.succ, by simpa only [Fin.cons_succ] using hi⟩

theorem library (hd : 2 ≤ d) (hn : d ≤ n) :
    ∃ B : Fin (n.choose 2 + 1) → Block,
      (∀ i, (B i).card = d) ∧ ∀ G : Graph, Sparse d G → ∃ i, Free (B i) G := by
  let S := (Finset.univ : Graph).powerset.filter (Sparse d)
  have h : S.card < 2 ^ (n.choose 2 + 1) := by
    apply lt_of_le_of_lt (Finset.card_filter_le _ _)
    rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
    exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)
  obtain ⟨B, hb, hg⟩ := shrink hd hn _ S (fun _ ht ↦ (Finset.mem_filter.mp ht).2) h
  exact ⟨B, hb, fun G hG ↦ hg G (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hG⟩)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLibrary
