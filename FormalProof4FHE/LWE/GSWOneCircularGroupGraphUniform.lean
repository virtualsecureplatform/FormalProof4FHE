import FormalProof4FHE.LWE.GSWOneCircularGroupGraphComplete

/-! # Affected columns and a common bound for every graph -/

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
open FreeSet (aux)
open GroupOffsets (reaction)
open NativeHints (address)

/-! ## Affected columns in unions of group graphs -/

section
variable (k : ℕ) {n : ℕ}
local notation "w" => width (FreeSet.index k)
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "Col" => Fin (count k)
local notation "Idx" => Fin n
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Links" => Finset (Fin n × Fin n)

def Touches (e : Grid) (x : All) (G : Links) (c : Col) :=
  ∃ (i j : Idx) (l : Level), i ≠ j ∧ (i,j) ∈ G ∧ W-w ≤ l.val ∧
    address k c = some (e (i,x i),e (j,x j),l)

theorem outside (e : Grid) (x : All) (G D : Links) (c : Col)
    (hn : ¬ Touches k e x D c) :
    move k e x (G ∪ D) c = move k e x G c := by
  simp only [move,table,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases he : i = j
  · subst j
    simp [pattern]
  by_cases hd : (i,j) ∈ D
  · have hz : cell k (e (i,x i)) (e (j,x j)) c = 0 := by
      unfold cell
      cases ha : address k c with
      | none => rfl
      | some u =>
        rcases u with ⟨a,b,l⟩
        dsimp only
        split
        next h =>
          rw [h.1,h.2.1] at ha
          exact False.elim (hn ⟨i,j,l,he,hd,h.2.2.2,ha⟩)
        rfl
    simp [pattern,he,hd,hz,ite_apply]
  simp [pattern,hd]

theorem untouched (e : Grid) (x : All) (G : Links) (c : Col)
    (hn : ¬ Touches k e x G c) : move k e x G c = 0 := by
  simpa only [Finset.empty_union,empty,Pi.zero_apply] using outside k e x ∅ G c hn

theorem entry (e : Grid) (x : All) (G : Links) {c : Col} {i j : Idx} {l : Level}
    (he : i ≠ j) (hg : (i,j) ∈ G) (hl : W-w ≤ l.val)
    (ha : address k c = some (e (i,x i),e (j,x j),l)) :
    move k e x G c = (2:R)^l.val := by
  have hh : e (i,x i) ≠ e (j,x j) := e.injective.ne (fun h ↦ he (congrArg Prod.fst h))
  have hv (a b : Idx) : pattern k e G a b (x a) (x b) c =
      if i = a then if j = b then (2:R)^l.val else 0 else 0 := by
    by_cases hi : i = a
    · subst a
      by_cases hj : j = b
      · subst b
        simp [pattern,cell,he,hg,ha,hh,hl]
      have h : e (j,x j) ≠ e (b,x b) := e.injective.ne (fun h ↦ hj (congrArg Prod.fst h))
      simp [pattern,cell,ha,ite_apply,h,hj]
    have h : e (i,x i) ≠ e (a,x a) := e.injective.ne (fun h ↦ hi (congrArg Prod.fst h))
    simp [pattern,cell,ha,ite_apply,h,hi]
  simp only [move,table,Finset.sum_apply,hv,Finset.sum_ite_irrel,Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte,Finset.sum_const_zero]

end

/-! ## A common estimate over all pair functions in all exterior groups -/

section
variable (k : ℕ) {n : ℕ}
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Y" => Affine.Body k
local notation "Jx" => Fin ((2*(k+1)^4))
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Links" => Finset (Fin n × Fin n)

def Common (b : ℕ) (δ : ℝ) :=
  ∀ (F : offer), Mixture wire F b → ∀ {r : ℕ}
    (qf : Fin r → Fin r → Jx → Jx → Y), Contains k qf → ∀ v : Y,
    (𝔼 x : Fin r → Jx, |reaction k F (table qf x + v)|) ≤ δ

theorem of_common {b : ℕ} {δ : ℝ} (hu : Common k b δ)
    (F : offer) (hf : Mixture wire F b) (e : Grid) {G : Links} (hg : HasClique k G) :
    (𝔼 x : All, |reaction k F (move k e x G)|) ≤ δ := by
  simpa only [move,add_zero] using hu F hf _ (allows k e hg) 0

end

theorem uniform (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, 0 ≤ δ i ∧ (FreeSet.Ready i → Common i (P.eval i) (δ i)) := by
  obtain ⟨δ,hd,hu⟩ := GroupOffsets.uniform hl P
  refine ⟨fun i ↦ max (δ i) 0,by simpa using hd,fun i ↦ ⟨le_max_right _ _,?_⟩⟩
  intro hi F hf r qf hq v
  exact (complete i (hu i hi) F hf hq v).trans (le_max_left _ _)

end FormalProof4FHE.LWE.GSWOneCircular.GroupGraph
