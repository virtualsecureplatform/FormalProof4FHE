import FormalProof4FHE.LWE.GSWOneCircularMaskSectionsComparison

/-! # Adaptive questions about selected mask entries with all responses visible -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VisibleBodies
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open SpareEvents (centeredAt)
open NativeSpread (finite_swap)
open NativePublic (run)
open NativeHints (record)
open InsideKey (assemble)
open MaskExchange (swap)
open FreshFactors (draw)
open Mini.Remix (atRoot smaller)
open PrecisionGates (twoWidths twoWidths_fits)

open FreshFactors (Same)
open GroupDialogs (Tree Local Count)
open GroupReaders (Reads)
open MaskSections (display)
open IntervalCover.Circuit.Gates.Decode (unpack)
open NativeAux (combined)
open IntervalBits (band)
open InsideRows (score_eq)

/-! ## Fixing all but the selected mask entries -/

section

variable {X Z I : Type}

def pull (g : Z → X) : GroupDialogs.Tree X I → GroupDialogs.Tree Z I
  | .emit p => .emit p
  | .ask i f t u => .ask i (f ∘ g) (pull g t) (pull g u)

theorem counts [DecidableEq I] (g : Z → X) (t : GroupDialogs.Tree X I) (i : I) :
    Count i (pull g t) = Count i t := by
  induction t <;> simp_all only [pull,GroupDialogs.Count]

theorem run_pull (g : Z → X) (t : GroupDialogs.Tree X I) (z : Z) :
    GroupDialogs.eval (pull g t) z = GroupDialogs.eval t (g z) := by
  induction t <;> simp_all only [pull,GroupDialogs.eval,Function.comp_apply]

theorem local_pull (g : Z → X) (R : I → X → X → Prop) (S : I → Z → Z → Prop)
    (hg : ∀ i x y, S i x y → R i (g x) (g y)) (t : GroupDialogs.Tree X I) (ht : Local R t) :
    Local S (pull g t) := by
  induction t with
  | emit => trivial
  | ask i f t u hl hr =>
    obtain ⟨ha,hb,hc⟩ := ht
    exact ⟨fun x y h ↦ ha _ _ (hg i x y h),hl hb,hr hc⟩

end

section

variable (k : ℕ)
local notation "Cols" => Finset (Fin (count k))
local notation "Obs" => HelperEntropy.Observation k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool

local notation "Rows" => Finset (Fin (dimension k))

variable {L : Type} [Fintype L]
variable {m d : ℕ} {B : ℝ}

local notation "Plan" => Fin (count k) → Bool
variable {b : ℕ}

theorem precompose {F : Raw} (h : Reads k F m d b) (g : Obs → Obs)
    (hg : ∀ (C : Cols) X Z, Same k C X Z → Same k C (g X) (g Z)) :
    Reads k (F ∘ g) m d b := by
  obtain ⟨I,_,_,C,t,hm,hc,hd,hl,hb,he⟩ := h
  refine ⟨I,inferInstance,inferInstance,C,pull g t,hm,hc,hd,?_,?_,?_⟩
  · exact local_pull g _ _ (fun i ↦ hg (C i)) t hl
  · intro i
    rw [counts]
    exact hb i
  intro X
  rw [run_pull]
  exact he (g X)

/-- Every response and every mask entry outside the selected rectangle
is fixed before the interaction. -/
def overlay (T : Rows) (α : Plan) (y X : Obs) : Obs :=
  ((fun i c ↦ if i ∈ T ∧ α c = true then X.1 i c else y.1 i c),y.2)

def Access (T : Rows) (α : Plan) (F : Raw) (m d b : ℕ) :=
  ∀ y, Reads k (F ∘ overlay k T α y) m d b

theorem change {T : Rows} {α : Plan} {F : Raw} (ha : Access k T α F m d b) (g : Obs → Obs)
    (hg : ∀ (C : Cols) X Z, Same k C X Z → Same k C (g X) (g Z))
    (he : ∀ X, overlay k T α (g 0) (g X) = g X) :
    ColumnProducts.Access k (F ∘ g) m d ((2:ℝ)^b) := by
  have ht := precompose k (ha (g 0)) g hg
  have hu : (F ∘ overlay k T α (g 0)) ∘ g = F ∘ g := by funext X; simp [he]
  rw [hu] at ht
  exact GroupReaders.access k ht

end

/-! ## Applying a group interaction to the transformed observation -/

section

variable (k : ℕ)
local notation "Cols" => Finset (Fin (count k))
local notation "Mask" => PlantedMasks.Mask k
local notation "Obs" => HelperEntropy.Observation k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool

local notation "Pos" => Fin (dimension k)
local notation "Rows" => Finset (Fin (dimension k))

variable {L : Type} [Fintype L]
variable {m d : ℕ} {B : ℝ}

local notation "sel" => Affine.Digits.Splice.select k
local notation "allCols" => fun _ : Fin (count k) ↦ true
local notation "Plan" => Fin (count k) → Bool
variable {b : ℕ}

theorem separate (α : Plan) (y : Obs) (C : Cols) {X Z : Obs} (he : Same k C X Z) :
    Same k C (sel α X y) (sel α Z y) := by
  intro c hc
  obtain ⟨h,h'⟩ := he c hc
  simp [Affine.Digits.Splice.select,h,h']

theorem equality (T : Rows) (α : Plan) (y : Obs) (p : Pos) (hp : p ∈ T) (A : Mask)
    (X : Obs) :
    let g := fun W ↦ sel α (display k (T.erase p) p A W) y
    overlay k T α (g 0) (g X) = g X := by
  intro g
  apply Prod.ext
  · ext i c
    by_cases hi : i ∈ T
    · by_cases hc : α c = true
      · simp [overlay,hi,hc]
      simp [overlay,g,Affine.Digits.Splice.select,hc]
    have hn : i ≠ p := fun hh ↦ hi (hh.symm ▸ hp)
    have he : i ∉ T.erase p := fun h ↦ hi (Finset.mem_of_mem_erase h)
    simp [overlay,hi,g,Affine.Digits.Splice.select,MaskSections.outside k _ p i he hn]
  funext c
  simp [overlay,g,Affine.Digits.Splice.select,MaskSections.response k _ p (Finset.notMem_erase p T)]

theorem transform (T : Rows) (α : Plan) {F : Raw} (ha : Access k T α F m d b) (y : Obs) :
    MaskSections.Access k T (fun X ↦ F (sel α X y)) m d ((2:ℝ)^b) := by
  intro p hp A
  let g := fun W ↦ sel α (display k (T.erase p) p A W) y
  exact change k ha g (fun C _ _ h ↦ separate k α y C (MaskSections.same k _ p A _ h))
    (equality k T α y p hp A)

theorem all_columns {T : Rows} {F : Raw} (ha : Access k T (allCols) F m d b) :
    MaskSections.Access k T F m d ((2:ℝ)^b) := by
  have he (X : Obs) : sel (allCols) X 0 = X := by
    apply Prod.ext
    · ext; simp [Affine.Digits.Splice.select]
    funext c; simp [Affine.Digits.Splice.select]
  simpa only [he] using transform k T _ ha 0

end

end FormalProof4FHE.LWE.GSWOneCircular.VisibleBodies
