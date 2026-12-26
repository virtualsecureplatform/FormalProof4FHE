import FormalProof4FHE.LWE.GSWOneCircularDisplacedBlocksBound

/-! # Counting the effects of simultaneous GSW mask shifts -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.DisplacedBlocks

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Small Mixture)
open StoredParity.Circuit
open NativeHints (response)
open NativeFixedBody (test uniform patch)
open NativeTag (OnMasks)
open NativeSketch (centered)
open NativeBlock (Apart Consistent Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open IntervalDepth (change_test costAt residue translate total collect comparison)
open Tangent.Clique.Direct.Reorder.Block (cubic)

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "Q" => StoredParity.signal (native k) (publicSamples k)

open PairedGadget (strip orient choose diagonal orientation strip_represents direction
  direction_eq part part_full)
open NativeTranspose (transposed exchange)
open NativeLinearHint (coeffs stamp_mask stamp_body)

local notation "Box" => NativeTranspose.Interior k

/-- The quadratic terms assigned to a control vary with the selected block. -/
def table (T : Cells) : Box := strip k (orient k (choose k T))

def linear (T : Cells) : Mask := coeffs k none - diagonal k (orient k (choose k T))

def shift (T : Cells) (s : Ks) : Mask := transposed (table k T) s - linear k T

theorem phase (T : Cells) (s : Ks) : binaryEmbed s ᵥ* (-shift k T s) = Q s := by
  have he : PairedGadget.Represents k (table k T) (linear k T) :=
    strip_represents k _ _ (orientation k (choose k T))
  rw [shift,vecMul_neg,vecMul_sub,exchange,he s,stamp_mask,stamp_body,neg_sub,
    ← NativePatch.stamp_offset]
  rfl

/-- The part varying with bits of the block. -/
def inside (T : Cells) (s : Ks) : Mask :=
  ∑ j ∈ T, if s j then direction k T j else 0

def outside (T : Cells) (s : Ks) : Mask :=
  part k (table k T) 0 Tᶜ s - linear k T

theorem inside_eq (T : Cells) (s : Ks) :
    inside k T s = part k (table k T) 0 T s := by
  unfold inside part
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [table,direction_eq k T j hj,Pi.zero_apply,sub_zero]

theorem split_shift (T : Cells) (s t : Ks) (h : Apart T s t) :
    shift k T t = outside k T s + inside k T t := by
  have ht : part k (table k T) 0 Tᶜ s = part k (table k T) 0 Tᶜ t := by
    unfold part
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [h j (Finset.mem_compl.mp hj)]
  have hs : part k (table k T) 0 T t + part k (table k T) 0 Tᶜ t =
      transposed (table k T) t := by
    have hz : transposed (0 : Box) t = 0 := by
      ext i c
      simp [transposed]
    have hf := part_full k (table k T) 0 t
    rw [hz,sub_zero] at hf
    rw [← hf]
    unfold part
    rw [← Finset.sum_union disjoint_compl_right,Finset.union_compl]
  rw [shift,outside,ht,inside_eq,← hs]
  abel

/-- At body b, the binary sums of all the directions give at most m
different acceptance functions on the entire mask matrix. -/
def Patterns (m : ℕ) (f : ViewObserver k) (b : Body) (T : Cells) :=
  ∃ L : Finset Mask, L.card ≤ m ∧ ∀ t, ∃ r ∈ L, Same k f b (inside k T t) r

theorem cover {d m : ℕ} (f : ViewObserver k) (b : Body) (T : Cells)
    (ht : d ≤ T.card) (h : Patterns k m f b T) :
    Covered k d m f Q b := by
  obtain ⟨L,hL,hl⟩ := h
  refine ⟨fun _ ↦ T, shift k T,fun _ _ _ ↦ rfl,fun _ ↦ ht,phase k T,?_⟩
  intro s
  refine ⟨L.image (outside k T s + ·),Finset.card_image_le.trans hL,?_⟩
  intro t hst
  obtain ⟨r,hr,he⟩ := hl t
  refine ⟨_,Finset.mem_image_of_mem _ hr,?_⟩
  intro A
  rw [split_shift k T s t hst,← add_assoc,← add_assoc]
  exact he _

/-- Invariance for each generator gives a singleton family of translates. -/
theorem singleton (f : ViewObserver k) (b : Body) (T : Cells)
    (h : ∀ j ∈ T, Same k f b (direction k T j) 0) : Patterns k 1 f b T := by
  refine ⟨{0},by simp,fun t ↦ ⟨0,Finset.mem_singleton_self _,?_⟩⟩
  intro A
  have hs (U : Cells) (hu : U ⊆ T) :
      response k f (A + ∑ j ∈ U, if t j then direction k T j else 0) b =
        response k f (A+0) b := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert j U hj ih =>
      obtain ⟨hj',hu⟩ := Finset.insert_subset_iff.mp hu
      rw [Finset.sum_insert hj,add_comm (if t j then direction k T j else 0),← add_assoc]
      cases ht : t j
      · simp only [Bool.false_eq_true,ite_false,add_zero]
        simpa only [add_zero] using ih hu
      simp only [ite_true]
      rw [h j hj',add_zero]
      exact ih hu
  exact hs T (Finset.Subset.refl T)

theorem Same.add {f : ViewObserver k} {b : Body} {x y u v : Mask}
    (hx : Same k f b x y) (hu : Same k f b u v) : Same k f b (x+u) (y+v) := by
  intro A
  rw [← add_assoc,hu,add_right_comm,← add_assoc,add_right_comm A y,hx]

theorem sum_same {f : ViewObserver k} {b : Body} (T : Cells) (x y : Pos → Mask)
    (h : ∀ j ∈ T, Same k f b (x j) (y j)) :
    Same k f b (∑ j ∈ T, x j) (∑ j ∈ T, y j) := by
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact fun _ ↦ rfl
  | @insert j T hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact Same.add k (h j (Finset.mem_insert_self j T))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Each selected translation acts like one of a fixed number of translations.
The representatives and the choice for each direction may depend on the body. -/
def Classes (a : ℕ) (f : ViewObserver k) (b : Body) (T : Cells) :=
  ∃ (tag : Pos → Fin a) (rep : Fin a → Mask),
    ∀ j ∈ T, Same k f b (direction k T j) (rep (tag j))

theorem histogram {a : ℕ} (T : Cells) (tag : Pos → Fin a) (rep : Fin a → Mask)
    (s : Ks) :
    ∃ u : Fin a → Fin (N+1),
      (∑ j ∈ T, if s j then rep (tag j) else 0) = ∑ i, (u i).val • rep i := by
  let U := fun i ↦ T.filter (fun j ↦ s j = true ∧ tag j = i)
  have hu (i) : (U i).card < N+1 :=
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (Fintype.card_fin _).le)
  refine ⟨fun i ↦ ⟨(U i).card,hu i⟩,?_⟩
  simp only [← Finset.sum_const,U,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases s j <;> simp

theorem patterns_of_classes {a : ℕ} (f : ViewObserver k) (b : Body) (T : Cells)
    (h : Classes k a f b T) : Patterns k ((N+1)^a) f b T := by
  obtain ⟨tag,rep,hr⟩ := h
  let F := fun u : Fin a → Fin (N+1) ↦ ∑ i, (u i).val • rep i
  refine ⟨Finset.univ.image F,Finset.card_image_le.trans ?_,?_⟩
  · simp
  intro s
  obtain ⟨u,hu⟩ := histogram k T tag rep s
  refine ⟨F u,Finset.mem_image_of_mem _ (Finset.mem_univ u),?_⟩
  unfold F inside
  rw [← hu]
  apply sum_same
  intro j hj
  cases hs : s j
  · exact fun _ ↦ rfl
  exact hr j hj

end FormalProof4FHE.LWE.GSWOneCircular.DisplacedBlocks
