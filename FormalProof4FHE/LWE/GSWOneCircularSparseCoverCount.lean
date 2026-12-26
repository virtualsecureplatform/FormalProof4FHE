import FormalProof4FHE.LWE.GSWOneCircularWordBudgetSecurity
import FormalProof4FHE.LWE.GSWOneCircularPrecisionTraceBudget

/-! # Finding a common family of blocks with few flagged pairs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SparseCover

open Tangent.Clique.Direct.Reorder.Block
open NativeLibrary (Free edge_count spoiled)
open Finset

/-! ## Counting the flagged pairs in a random set of coordinates -/

section

variable {n d t : ℕ}
local notation "Edge" => Triangle.Index n
local notation "Graph" => Finset (Triangle.Index n)
local notation "Block" => Finset (Fin n)
local notation "sets" => Finset.powersetCard d (Finset.univ : Finset (Fin n))

def inside (A : Block) (u : Edge) :=
  (Half.pair u).1 ∈ A ∧ (Half.pair u).2 ∈ A

noncomputable def hits (A : Block) (G : Graph) := G.filter (inside A)

def Few (d t : ℕ) (G : Graph) :=
  2 * G.card * d.choose 2 ≤ (t+1) * n.choose 2

theorem count (G : Graph) :
    (∑ A ∈ sets, (hits A G).card) ≤ G.card * (n-2).choose (d-2) := by
  simp only [hits,Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ u ∈ G, (spoiled d u).card := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [spoiled,Finset.card_filter]
      exact Finset.sum_congr rfl fun A _ ↦ by
        by_cases h : inside A u
        · simp [h,show _ ∧ _ from h]
        simp [h,show ¬(_ ∧ _) from h]
    _ ≤ ∑ _ ∈ G, (n-2).choose (d-2) := Finset.sum_le_sum fun u _ ↦ edge_count u
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem half (hd : 2 ≤ d) (G : Graph) (hg : Few d t G) :
    2 * ((sets).filter fun A ↦ t < (hits A G).card).card ≤ (sets).card := by
  let U := (sets).filter fun A ↦ t < (hits A G).card
  have he : U.card * (t+1) ≤ G.card * (n-2).choose (d-2) := by
    calc
      _ = ∑ _ ∈ U, (t+1) := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ A ∈ U, (hits A G).card :=
        sum_le_sum fun A h ↦ (mem_filter.mp h).2
      _ ≤ ∑ A ∈ sets, (hits A G).card :=
        Finset.sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ _ := count G
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by omega : 0 < t+1) (Nat.choose_pos hd))
  change 2 * U.card * _ ≤ _
  calc
    _ = 2 * (U.card * (t+1)) * d.choose 2 := by ring
    _ ≤ 2 * (G.card * (n-2).choose (d-2)) * d.choose 2 := by gcongr
    _ = 2 * G.card * d.choose 2 * (n-2).choose (d-2) := by ring
    _ ≤ (t+1) * n.choose 2 * (n-2).choose (d-2) := Nat.mul_le_mul_right _ hg
    _ = _ := by
      rw [card_powersetCard,card_univ,Fintype.card_fin,mul_left_comm (n.choose d) (t+1),
        Nat.choose_mul hd]
      ring

end

/-! ## A common list of larger coordinate blocks -/

section

variable {n d m t : ℕ}
local notation "Graph" => Finset (Triangle.Index n)
local notation "Block" => Finset (Fin n)
local notation "sets" => Finset.powersetCard d (Finset.univ : Finset (Fin n))

/-- If at most half of a finite universe is bad for each requirement,
one list of m elements meets every one of fewer than 2^m requirements. -/
theorem common {X Y : Type} (S : Finset X) (hs : S.Nonempty) (T : Finset Y)
    (ht : T.card < 2^m) (bad : Y → Finset X) (hb : ∀ y ∈ T, 2*(bad y).card ≤ S.card) :
    ∃ f : Fin m → X, (∀ i, f i ∈ S) ∧ ∀ y ∈ T, ∃ i, f i ∉ bad y := by
  let choices (A : Finset X) : Finset (Fin m → X) := Fintype.piFinset (fun _ ↦ A)
  have hc (A) : (choices A).card = A.card^m := by
    unfold choices
    rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  have hsmall : (T.biUnion (choices ∘ bad)).card < (choices S).card := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (2:ℕ)^m)
    calc
      _ ≤ 2^m * ∑ y ∈ T, (choices (bad y)).card :=
        Nat.mul_le_mul_left _ (Finset.card_biUnion_le (t := choices ∘ bad))
      _ ≤ ∑ _ ∈ T, S.card^m := by
        rw [Finset.mul_sum]
        refine sum_le_sum fun y hy ↦ ?_
        rw [hc,← mul_pow]
        exact Nat.pow_le_pow_left (hb y hy) _
      _ = T.card * S.card^m := by rw [sum_const,smul_eq_mul]
      _ < _ := by
        rw [hc]
        exact Nat.mul_lt_mul_of_pos_right ht (pow_pos (Finset.card_pos.mpr hs) _)
  by_contra! h
  apply hsmall.not_ge
  apply Finset.card_le_card
  intro f hf
  obtain ⟨y,hy,he⟩ := h f (Fintype.mem_piFinset.mp hf)
  exact Finset.mem_biUnion.mpr ⟨y,hy,Fintype.mem_piFinset.mpr he⟩

theorem coarse (hd : 2 ≤ d) (hn : d ≤ n) (t : ℕ) :
    ∃ B : Fin (n.choose 2 + 1) → Block, (∀ i, (B i).card = d) ∧
      ∀ G : Graph, Few d t G → ∃ i, (hits (B i) G).card ≤ t := by
  let T := (univ : Graph).powerset.filter (Few d t)
  have ht : T.card < 2^(n.choose 2+1) := by
    apply lt_of_le_of_lt (card_filter_le _ _)
    rw [card_powerset,card_univ,Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have hs : (sets).Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hn)
  obtain ⟨B,hB,hc⟩ := common _ hs _ ht
    (fun G ↦ (sets).filter fun A ↦ t < (hits A G).card)
    (fun G hg ↦ half hd G (mem_filter.mp hg).2)
  refine ⟨B,fun i ↦ (mem_powersetCard.mp (hB i)).2,fun G hg ↦ ?_⟩
  obtain ⟨i,hi⟩ := hc G (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hg⟩)
  exact ⟨i,le_of_not_gt (fun he ↦ hi (mem_filter.mpr ⟨hB i,he⟩))⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.SparseCover
