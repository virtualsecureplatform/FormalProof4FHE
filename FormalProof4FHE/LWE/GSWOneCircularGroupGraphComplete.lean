import FormalProof4FHE.LWE.GSWOneCircularGroupGraphCells

/-! # The comparison from a complete set of groups -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GroupGraph
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)
open GroupOffsets (clique reaction)

/-! ## Hiding all pair corrections outside a chosen square -/

section
variable (k : ℕ) {n : ℕ}
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Y" => Affine.Body k
local notation "m" => amount k
local notation "Qn" => Fin (FreeSet.amount k)
local notation "Jx" => Fin ((2*(k+1)^4))
local notation "Select" => Fin (FreeSet.amount k) → Fin ((2*(k+1)^4))
local notation "Layout" => Fin (FreeSet.amount k) × Fin ((2*(k+1)^4)) ↪ Fin (dimension k)
local notation "Idx" => Fin n
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Link" => Fin n → Fin n → Fin (2*(k+1)^4) → Fin (2*(k+1)^4) → Affine.Body k

/-- An embedding of m groups suffices. Outside the embedded square, every pair
can contribute an arbitrary function of its two choices to the response. -/
def Contains (qf : Link) :=
  ∃ (p : Qn ↪ Idx) (e : Layout), ∀ (i j : Qn) (a b : Jx),
    qf (p i) (p j) a b = if i = j then 0 else cell k (e (i,a)) (e (j,b))

theorem inside (e : Layout) (x : Select) :
    table (fun i j a b ↦ if i = j then 0 else cell k (e (i,a)) (e (j,b))) x =
      clique k e x := by
  rw [← selection,table]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,diagonal]
  rw [ite_eq_right h]

theorem complete {b : ℕ} {δ : ℝ} (hu : GroupOffsets.Bound k b δ)
    (F : offer) (hf : Mixture wire F b) {qf : Link} (hw : Contains k qf) (v : Y) :
    (𝔼 x : All, |reaction k F (table qf x + v)|) ≤ δ := by
  obtain ⟨p,e,h⟩ := hw
  let _ : Nonempty Jx := ⟨⟨0,by positivity⟩⟩
  rw [averaging p (fun x : All ↦ |reaction k F (table qf x + v)|)]
  apply Finset.expect_le Finset.univ_nonempty
  intro y _
  obtain ⟨z,u,he⟩ := separate p qf y
  refine le_trans (le_of_eq ?_) (GroupOffsets.mean k hu e F hf u (z+v))
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  have ht : (fun i j ↦ qf (p i) (p j)) =
      (fun i j a b ↦ if i = j then 0 else cell k (e (i,a)) (e (j,b))) := by
    funext i j a b
    exact h i j a b
  rw [he,ht,inside]
  have hr : ∀ r s t : Y, r + (s + t) + v = r + (s + v + t) := by intros; abel
  rw [hr]

end

/-! ## A graph of changed pairs containing a complete set of groups -/

section
variable (k : ℕ) {n : ℕ}
local notation "K" => (k+1)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Y" => Affine.Body k
local notation "Qn" => Fin (FreeSet.amount k)
local notation "Layout" => Fin (FreeSet.amount k) × Fin ((2*(k+1)^4)) ↪ Fin (dimension k)
local notation "Idx" => Fin n
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Link" => Fin n → Fin n → Fin (2*(k+1)^4) → Fin (2*(k+1)^4) → Affine.Body k
local notation "Links" => Finset (Fin n × Fin n)

def edges (p : Qn ↪ Idx) : Links :=
  (Finset.univ.filter (fun u : Qn × Qn ↦ u.1 ≠ u.2)).image fun u ↦ (p u.1,p u.2)

theorem edge (p : Qn ↪ Idx) {i j : Qn} (h : i ≠ j) : (p i,p j) ∈ edges k p :=
  Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

def HasClique (G : Links) := ∃ p : Qn ↪ Idx, edges k p ⊆ G

theorem larger {G H : Links} (hg : HasClique k G) (hs : G ⊆ H) : HasClique k H := by
  obtain ⟨p,hp⟩ := hg
  exact ⟨p,hp.trans hs⟩

noncomputable def pattern (e : Grid) (G : Links) : Link :=
  fun i j a b ↦ if i = j then 0 else
    if (i,j) ∈ G then cell k (e (i,a)) (e (j,b)) else 0

def restrict (e : Grid) (p : Qn ↪ Idx) : Layout :=
  ⟨fun x ↦ e (p x.1,x.2), fun _ _ hx ↦
    Prod.ext (p.injective (Prod.mk.inj (e.injective hx)).1) (Prod.mk.inj (e.injective hx)).2⟩

theorem allows (e : Grid) {G : Links} (hg : HasClique k G) :
    Contains k (pattern k e G) := by
  obtain ⟨p,h⟩ := hg
  refine ⟨p,restrict k e p,?_⟩
  intro i j a b
  by_cases he : i = j
  · subst j
    simp [pattern]
  rw [pattern,ite_eq_right (p.injective.ne he),ite_eq_left (h (edge k p he)),ite_eq_right he]
  rfl

noncomputable def move (e : Grid) (x : All) (G : Links) := table (pattern k e G) x

theorem empty (e : Grid) (x : All) : move k e x ∅ = 0 := by
  simp [move,table,pattern]

theorem mean {b : ℕ} {δ : ℝ} (hu : GroupOffsets.Bound k b δ)
    (F : offer) (hf : Mixture wire F b) (e : Grid) {G : Links} (hg : HasClique k G) (v : Y) :
    (𝔼 x : All, |reaction k F (move k e x G + v)|) ≤ δ :=
  complete k hu F hf (allows k e hg) v

theorem origin {b : ℕ} {δ : ℝ} (hu : GroupOffsets.Bound k b δ)
    (F : offer) (hf : Mixture wire F b) (e : Grid) {G : Links} (hg : HasClique k G) :
    (𝔼 x : All, |reaction k F (move k e x G)|) ≤ δ := by
  simpa only [add_zero] using mean k hu F hf e hg 0

theorem grid (hn : n ≤ K) : Nonempty (Grid) := by
  refine Function.Embedding.nonempty_of_card_le ?_
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
    Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  refine (Nat.mul_le_mul_right _ hn).trans ?_
  exact le_of_eq (by ring)

end

end FormalProof4FHE.LWE.GSWOneCircular.GroupGraph
