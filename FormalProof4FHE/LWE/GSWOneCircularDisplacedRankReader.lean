import FormalProof4FHE.LWE.GSWOneCircularDisplacedRankBound

/-! # Using public samples to select a product coefficient -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.DisplacedRank

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open StoredParity.Circuit
open NativeHints (response)
/-! ## Public columns are fixed under the simultaneous shifts -/

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
local notation "Cells" => Finset (Fin (dimension k))

open DisplacedBlocks (inside coordinate Patterns)
open PairedGadget (direction)
open NativePad (field field_public)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalCover.Circuit.Gates.Decode (unpack)
local notation "Z" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "Col" => Fin (count k)
local notation "tag" => publicColumn (native k) (n := N) (p := pub)
local notation "raw" => unpack (native k) (publicSamples k) (n := N)
local notation "Head" => Fin (dimension k) → ZMod (modulus k)

def column (c : Fin pub) (A : Mask) : Head := fun i ↦ A i (tag c)

def entry (i : Pos) (c : Col) : Mask →ₗ[Z] Z :=
  { toFun := fun A ↦ A i c
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

theorem direction_public (T : Cells) (j i : Pos) (c : Fin pub) :
    entry k i (tag c) (direction k T j) = 0 := by
  suffices ∀ c : Col, field k c = none → entry k i c (direction k T j) = 0 from
    this _ (field_public k c)
  intro c hc
  change (match field k c with
    | none => (0:Z)
    | some (a,v,e) =>
      if a = j ∧ (Fin.cases none some v : Option (Pos)) = some i ∧ i ∈ T ∧ j ≠ i
      then (2:Z)^e.val else 0) = _
  rw [hc]

theorem column_shift (c : Fin pub) (T : Cells) (A : Mask) (s : Ks) :
    column k c (A + inside k T s) = column k c A := by
  funext i
  change entry k i (tag c) (A + inside k T s) = entry k i (tag c) A
  simp only [inside,map_add,map_sum,apply_ite (entry k i (tag c)),direction_public,
    map_zero,ite_self,Finset.sum_const_zero,add_zero]

noncomputable def flag (x : Bool) : ℝ := if x then 1 else 0

/-! ## Two public columns address one product coefficient -/

def slot (A : Mask) (j i : Pos) : Z := coordinate k (fun _ ↦ i) A j

theorem slot_shift (T : Cells) (A : Mask) (s : Ks) (j i : Pos) :
    slot k (A + inside k T s) j i =
      slot k A j i + if s j = true ∧ j ∈ T ∧ i ∈ T ∧ j ≠ i then 1 else 0 := by
  let l : Fin (TFHE.Gadget.Base.Parameters.levels (native k)) :=
    ⟨0,by change 0 < (k+1)^2; positivity⟩
  let read := entry k i (levelRow k (j,i.succ) l)
  have h (w) : read (direction k T w) = if j = w ∧ i ∈ T ∧ w ≠ i then 1 else 0 := by
    change (match field k (levelRow k (j,i.succ) l) with
      | none => (0:Z)
      | some (a,v,e) =>
        if a = w ∧ (Fin.cases none some v : Option (Pos)) = some i ∧ i ∈ T ∧ w ≠ i
        then (2:Z)^e.val else 0) = _
    rw [NativePad.field_level]
    simp [l]
  change read (A + inside k T s) = read A + _
  rw [map_add,inside,map_sum]
  apply congrArg (read A + ·)
  by_cases hj : j ∈ T
  · rw [Finset.sum_eq_single_of_mem j hj]
    · cases s j <;> simp [h,hj]
    intro w _ hw
    simp [apply_ite read,h,Ne.symm hw]
  rw [ite_eq_right (fun he ↦ hj he.2.1)]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hne : j ≠ w := by rintro rfl; exact hj hw
  simp [apply_ite read,h,hne]

/-- The same observer for every possible choice of the block. Two untouched
public columns address the control and the coefficient to be read. -/
def inspectPair (c d : Fin pub) (choose : (Head) → Pos) (g : Body → Z → Bool) : ViewObserver k :=
  fun X ↦
    let A := (raw X).1
    pure (g (raw X).2 (slot k A (choose (column k c A)) (choose (column k d A))))

theorem pair_eq (T : Cells) (c d : Fin pub) (choose : (Head) → Pos) (g : Body → Z → Bool)
    (b : Body) (A : Mask) (s : Ks) :
    response k (inspectPair k c d choose g) (A + inside k T s) b =
      let j := choose (column k c A)
      let i := choose (column k d A)
      flag (g b (slot k A j i + if s j = true ∧ j ∈ T ∧ i ∈ T ∧ j ≠ i then 1 else 0)) := by
  simp only [response,inspectPair,unpack,GSWMixedStoredView.readView_storeTranscript,column_shift,
    slot_shift]
  have he (x : Bool) : Pr[= true | (pure x : ProbComp Bool)].toReal = flag x := by
    cases x <;> simp [flag]
  exact he _

theorem pair_rank (T : Cells) (c d : Fin pub) (choose : (Head) → Pos) (g : Body → Z → Bool)
    (b : Body) : (table k T (inspectPair k c d choose g) b).rank ≤ 2 * N := by
  let F := fun A ↦ choose (column k c A)
  let G := fun (A : Mask) (v : Bool) ↦
    let i := choose (column k d A)
    flag (g b (slot k A (F A) i + if v = true ∧ F A ∈ T ∧ i ∈ T ∧ F A ≠ i then 1 else 0))
  refine le_trans (routed k T _ b F (fun j s ↦ s j) G (pair_eq k T c d choose g b)) ?_
  simp [mul_comm]

/-- Independent prescribed addresses with every product coefficient zero. -/
def primed (c : Fin pub) (z w : Head) : Mask :=
  Matrix.of fun i a ↦ match field k a with
    | none => if a = tag c then z i else w i
    | some _ => 0

theorem primed_left (c : Fin pub) (z w : Head) :
    column k c (primed k c z w) = z := by
  funext i
  simp [column,primed,field_public]

theorem primed_right {c d : Fin pub} (cd : c ≠ d) (z w : Head) :
    column k d (primed k c z w) = w := by
  have h : tag d ≠ tag c := fun e ↦ cd (Fin.ext (congrArg (fun a : Col ↦ a.val) e.symm))
  funext i
  simp [column,primed,field_public,h]

theorem primed_slot (c : Fin pub) (z w : Head) (j i : Pos) :
    slot k (primed k c z w) j i = 0 := by
  let l : Fin (TFHE.Gadget.Base.Parameters.levels (native k)) :=
    ⟨0,by change 0 < (k+1)^2; positivity⟩
  have h (a : Col) (ha : field k a = some (j,i.succ,l)) : primed k c z w i a = 0 := by
    change (match field k a with
      | none => if a = tag c then z i else w i
      | some _ => 0) = 0
    rw [ha]
  exact h _ (NativePad.field_level k _ _ _)

theorem pair_count {m : ℕ} (T : Cells) (ht : 1 < T.card) {c d : Fin pub} (cd : c ≠ d)
    (choose : (Head) → Pos) (hc : Function.Surjective choose)
    (g : Body → Z → Bool) (b : Body) (hg : g b 0 ≠ g b 1)
    (h : Patterns k m (inspectPair k c d choose g) b T) : 2^T.card ≤ m := by
  obtain ⟨L,hL,hl⟩ := h
  choose r hr he using hl
  let F := fun y : (↥T → Bool) ↦ (⟨r (NativeTag.fill k T y),hr _⟩ : L)
  have hinj : Function.Injective F := by
    intro x y hxy
    have h₀ : r (NativeTag.fill k T x) = r (NativeTag.fill k T y) := congrArg Subtype.val hxy
    funext j
    obtain ⟨i,hi,hij⟩ := Finset.exists_mem_ne ht j.val
    obtain ⟨z,hz⟩ := hc j.val
    obtain ⟨w,hw⟩ := hc i
    have hx := he (NativeTag.fill k T x) (primed k c z w)
    have hy := he (NativeTag.fill k T y) (primed k c z w)
    rw [h₀] at hx
    have heq := hx.trans hy.symm
    simp only [pair_eq,primed_left,primed_right k cd,hz,hw,primed_slot,zero_add,
      j.property,hi,true_and] at heq
    have hf (a : ↥T → Bool) : NativeTag.fill k T a j.val = a j := by
      simp [NativeTag.fill,j.property]
    rw [hf,hf] at heq
    cases h₁ : x j <;> cases h₂ : y j <;> try rfl
    all_goals
      cases h₃ : g b 0 <;> cases h₄ : g b 1 <;> simp [h₁,h₂,h₃,h₄,flag,Ne.symm hij] at heq hg
  have hcard := Fintype.card_le_of_injective F hinj
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at hcard
  exact hcard.trans hL

end FormalProof4FHE.LWE.GSWOneCircular.DisplacedRank
