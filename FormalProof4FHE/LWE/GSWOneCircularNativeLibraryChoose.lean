import FormalProof4FHE.LWE.GSWOneCircularNativeLibraryBlocks

/-! # Selecting blocks and accounting for extra rows with polynomial gates -/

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

/-! ## Selecting the first free block -/

section

variable {n d : ℕ}
local notation "Edge" => Triangle.Index n
local notation "Graph" => Finset (Triangle.Index n)
local notation "Block" => Finset (Fin n)

variable {m r : ℕ} {X : Type} {S : Signals X}
local notation "Idx" => Fin (m + 1)
local notation "Book" => Fin (m+1) → Finset (Fin n)
open IntervalCover.Circuit.Gates.Validation (every)
open NativeAdaptive (counter count_gate)

def Valid (B : Book) (G : Graph) (i : Idx) := Free (B i) G ∨ i = Fin.last m

noncomputable def candidates (B : Book) (G : Graph) := Finset.univ.filter (Valid B G)

theorem mem_candidates (B : Book) (G : Graph) (i : Idx) :
    i ∈ candidates B G ↔ Valid B G i := by simp [candidates]

theorem nonempty (B : Book) (G : Graph) : (candidates B G).Nonempty :=
  ⟨Fin.last m, (mem_candidates B G _).mpr (.inr rfl)⟩

noncomputable def first (B : Book) (G : Graph) :=
  (candidates B G).min' (nonempty B G)

theorem first_iff (B : Book) (G : Graph) (i : Idx) :
    first B G = i ↔ Valid B G i ∧ ∀ j, Valid B G j → i ≤ j := by
  constructor
  · rintro rfl
    exact ⟨(mem_candidates B G _).mp (Finset.min'_mem _ (nonempty B G)),
      fun j h ↦ Finset.min'_le _ j ((mem_candidates B G j).mpr h)⟩
  rintro ⟨hi, hj⟩
  exact le_antisymm (Finset.min'_le _ _ ((mem_candidates B G i).mpr hi))
    (Finset.le_min' _ _ _ fun j h ↦ hj j ((mem_candidates B G _).mp h))

theorem first_free (B : Book) (G : Graph) (h : ∃ i, Free (B i) G) :
    Free (B (first B G)) G := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨hv, hmin⟩ := (first_iff B G _).mp rfl
  rcases hv with ha | he
  · exact ha
  have hle := hmin i (.inl hi)
  rw [le_antisymm hle (he.symm ▸ Fin.le_last i)]
  exact hi

def freeCost (n r : ℕ) := n^2 * (counter n r + 0 + 1 + 1)

theorem free_gate (A : Block) (V : X → Entries n)
    (hv : ∀ u j, Builds S {fun x ↦ decide ((u,j) ∈ V x)} r) (t : ℕ) :
    Builds S {fun x ↦ decide (Free A (heavy (V x) t))} (freeCost n r) := by
  let P (u : Edge) (x : X) :=
    u ∈ heavy (V x) t → (Half.pair u).1 ∈ A → (Half.pair u).2 ∉ A
  have hp (u : Edge) : Builds S {fun x ↦ decide (P u x)} (counter n r + 0 + 1) := by
    let F := fun x ↦ rows (V x) u
    have hf (j : Fin n) : Builds S {fun x ↦ decide (j ∈ F x)} r := by
      simpa [F, rows] using hv u j
    convert combine (count_gate F hf t)
      (.constant _ (decide ((Half.pair u).1 ∈ A → (Half.pair u).2 ∉ A)))
      (fun a b ↦ (!a) || b) using 1
    congr 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [P,heavy,F]
  have hh := every P hp
  rw [Fintype.card_fin] at hh
  unfold freeCost
  convert hh.budget (Nat.mul_le_mul_right _ (Nat.choose_le_pow n 2)) using 1
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [decide_eq_true_eq]
  rfl

end

/-! ## Circuits for the block and its extra read indicators -/

section

variable {n d : ℕ}
local notation "Edge" => Triangle.Index n
local notation "Block" => Finset (Fin n)

variable {m r : ℕ} {X : Type} {S : Signals X}
local notation "Idx" => Fin (m + 1)
local notation "Book" => Fin (m+1) → Finset (Fin n)
open IntervalCover.Circuit.Gates.Validation (every)
open NativeAdaptive (counter count_gate)

def validCost (n r : ℕ) := freeCost n r + 0 + 1
def firstCost (n m r : ℕ) := validCost n r + (m + 1)*(validCost n r + 0 + 1 + 1) + 1

theorem first_gate (B : Book) (V : X → Entries n)
    (hv : ∀ u j, Builds S {fun x ↦ decide ((u,j) ∈ V x)} r) (t : ℕ) (i : Idx) :
    Builds S {fun x ↦ decide (first B (heavy (V x) t) = i)} (firstCost n m r) := by
  let Q := fun j x ↦ Valid B (heavy (V x) t) j
  have hq (j : Idx) : Builds S {fun x ↦ decide (Q j x)} (validCost n r) := by
    unfold validCost
    convert combine (free_gate (B j) V hv t) (.constant _ (decide (j = Fin.last m)))
      (· || ·) using 1
    congr 1
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    rfl
  let P := fun j x ↦ Q j x → i ≤ j
  have hp (j : Idx) : Builds S {fun x ↦ decide (P j x)} (validCost n r + 0 + 1) := by
    convert combine (hq j) (.constant _ (decide (i ≤ j))) (fun b c ↦ (!b) || c) using 1
    congr 1
    funext x
    by_cases h : Q j x <;> simp [P,h]
  have hh := every P hp
  rw [Fintype.card_fin] at hh
  unfold firstCost
  convert combine (hq i) hh (· && ·) using 1
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true,first_iff]
  rfl

def pad (A : Block) (V : Entries n) : Entries n := V ∪ (Finset.univ ×ˢ A)

theorem rows_pad (A : Block) (V : Entries n) (u : Edge) :
    rows (pad A V) u = rows V u ∪ A := by ext; simp [rows, pad]

def padCost (m r a : ℕ) := r + (m+1)*(a+0+1+1) + 1

theorem pad_gate (B : Book) (V : X → Entries n) (e : X → Idx) {c : ℕ}
    (hv : ∀ u j, Builds S {fun x ↦ decide ((u,j) ∈ V x)} r)
    (he : ∀ i, Builds S {fun x ↦ decide (e x = i)} c) (u : Edge) (j : Fin n) :
    Builds S {fun x ↦ decide ((u,j) ∈ pad (B (e x)) (V x))} (padCost m r c) := by
  let P (i : Idx) (x : X) := e x = i → j ∉ B i
  have hp (i : Idx) : Builds S {fun x ↦ decide (P i x)} (c + 0 + 1) := by
    convert combine (he i) (.constant _ (decide (j ∈ B i))) (fun b d ↦ !(b && d)) using 1
    congr 1
    funext x
    by_cases h : e x = i <;> simp [P,h]
  have hh := every P hp
  rw [Fintype.card_fin] at hh
  unfold padCost
  convert combine (hv u j) hh (fun b d ↦ b || (!d)) using 1
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [pad,P]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLibrary
