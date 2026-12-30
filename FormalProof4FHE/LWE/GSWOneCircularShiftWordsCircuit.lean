import FormalProof4FHE.LWE.GSWOneCircularLiftGameSecurity

/-! # Shared fixed additions on a table with few shifted entries -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ShiftWords
open scoped FormalProof4FHE
open GSWSelfKey Prediction
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open SharedAdder (partialSum)
open HelperEntropy (high)
open LiftCircuit (Cell filled)
open Restriction (Masks)

/-! ## Adding a fixed operand to all bits with shared carries -/

section

variable {X : Type} {S : Signals X} {q l w u v a d b n m : ℕ}

/-- With one fixed operand, the sum bit and next carry are each a
Boolean function of just the current input bit and the carry. -/
theorem step {p t : X → Bool} (hp : p ∈ S) (ht : t ∈ S) (b : Bool) :
    Builds S ({fun x ↦ p x ^^ (b ^^ t x)} ∪
      {fun x ↦ Bool.atLeastTwo (p x) b (t x)}) 2 :=
  .parallel (.gate hp ht (fun u v ↦ u ^^ (b ^^ v)))
    (.gate hp ht (fun u v ↦ Bool.atLeastTwo u b v))

theorem ripple (f : X → BitVec w) (g : BitVec w)
    (hf : ∀ i < w, (fun x ↦ (f x).getLsbD i) ∈ S)
    (n : ℕ) (hn : n ≤ w) : Builds S (partialSum f (fun _ ↦ g) n) (2*n) := by
  induction n with
  | zero =>
    simp only [partialSum,BitVec.carry_zero,mul_zero]
    exact Builds.series (.constant S false) (.wires (by simp))
  | succ n ih =>
    let U := S ∪ partialSum f (fun _ ↦ g) n
    have hu : Builds S U (2*n) := by
      simpa only [zero_add] using (Builds.wires (Set.Subset.refl S)).parallel (ih (by omega))
    have hs := step (S := U) (Or.inl (hf n hn))
      (t := fun x ↦ BitVec.carry n (f x) g false) (Or.inr (Or.inr rfl)) (g.getLsbD n)
    have hw := (Builds.wires (Set.Subset.refl U)).parallel hs
    rw [Nat.mul_succ]
    refine hu.series (hw.series (.wires ?_))
    rintro p (⟨j,hj,rfl⟩ | rfl)
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl|rfl
      · exact Or.inl (Or.inr (Or.inl ⟨j,hl,rfl⟩))
      · simp only [BitVec.getLsbD_add (show j < w from hn)]
        exact Or.inr (Or.inl rfl)
    · simp only [BitVec.carry_succ]
      exact Or.inr (Or.inr rfl)

theorem add (hq : q = 2^w) {f : X → ZMod q} (hf : Has S w f 0) (y : ZMod q) :
    Has S w (fun x ↦ f x + y) (2*w) := by
  have h := ripple (S := wires w f) (fun x ↦ word w (f x)) (word w y)
    (fun i hi ↦ ⟨⟨i,hi⟩,rfl⟩) w le_rfl
  refine (hf.series (h.series (.wires ?_))).budget (by omega)
  rintro _ ⟨i,rfl⟩
  exact Or.inl ⟨i,i.isLt,by simp only [word_add hq]⟩

end

/-! ## Accounting for the translated words of each column -/

section

variable {X : Type} {S : Signals X} {q l w u v a d b n m : ℕ}

variable {ι : Type} [Fintype ι]

/-- Count a bank of outputs with possibly different gate costs. -/
theorem gather (U : ι → Signals X) (cost : ι → ℕ)
    (h : ∀ i, Builds S (U i) (cost i)) : Builds S (⋃ i, U i) (∑ i, cost i) := by
  have aux (T : Finset ι) : Builds S (⋃ i ∈ T, U i) (∑ i ∈ T, cost i) := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty,Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty]
      exact .wires (Set.empty_subset _)
    | @insert i T hi ih =>
      rw [Finset.sum_insert hi,Finset.set_biUnion_insert]
      exact .parallel (h i) ih
  simpa using aux Finset.univ

def outputs (w : ℕ) (F : Fin m → ι → X → ZMod q) : Signals X :=
  ⋃ j, ⋃ i, wires w (F j i)

omit [Fintype ι] in
theorem wire (F : Fin m → ι → X → ZMod q) (j : Fin m) (i : ι) (t : Fin w) :
    (fun x ↦ (word w (F j i x)).getLsbD t.val) ∈ outputs w F :=
  Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨i, ⟨t,rfl⟩⟩⟩

/-- If only two rows per column may cost gates, the number of
columns alone bounds the number of additions. -/
theorem sparse (F : Fin m → ι → X → ZMod q)
    (h : ∀ j i, Has S w (F j i) a)
    (hz : ∀ j, ∃ r t, ∀ i, i ≠ r → i ≠ t → Has S w (F j i) 0) :
    Builds S (outputs w F) (m*(a+a)) := by
  apply StoredParity.Circuit.Correction.Worst.Padding.gather
  intro j
  obtain ⟨r,t,ht⟩ := hz j
  let cost (i : ι) := (if i = r then a else 0) + (if i = t then a else 0)
  have he : (∑ i, cost i) = a+a := by simp [cost,Finset.sum_add_distrib]
  rw [← he]
  apply gather
  intro i
  by_cases hr : i = r
  · exact (h j i).budget (by simp [cost,hr])
  by_cases hu : i = t
  · exact (h j i).budget (by simp [cost,hu])
  exact (ht i hr hu).budget (Nat.zero_le _)

end

/-! ## All bits of a lifted word with a fixed translation -/

section

variable {X : Type} {S : Signals X} {q l w u v a d b n m : ℕ}

variable {W : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "Q" => ZMod q
local notation "View" => BatchTranscript (ZMod v) d a
local notation "Src" => batch v d a w
local notation "Layout" => (Fin d ⊕ Fin b ≃ Fin n)
local notation "Out" => Masks v b a
local notation "Low" => BatchTranscript (ZMod u) n m
local notation "Body" => Fin m → ZMod q

theorem translated (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v) (hw : W = l+w)
    {F : View → Q} (hf : Cell q u v d a w hq F) (z : Q) :
    Has Src W (fun X ↦ F X + z) (2*w) := by
  obtain ⟨g,y,hg,he⟩ := hf
  obtain ⟨t,p,hp⟩ := LiftCircuit.decompose hq (y+z)
  have eq (X : View) : F X + z = (t.val:Q) + high hq (g X+p) := by
    rw [he,add_assoc,hp,map_add]
    abel
  simp only [hw,eq]
  exact HelperEntropy.join_has hu hv hq t (add hv hg p)

omit [NeZero q] [NeZero v] in
theorem free (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v) (hw : W = l+w)
    (e : Layout) (x : Bits b) (B : Out) (j : Fin m → Fin a) (L : Low) (f : Body)
    (i : Fin n) (h : Fin m) :
    Has Src W (fun X ↦ (filled e x B j L f X).1 i h) 0 := by
  let g (X : View) := Sum.elim X.1 B (e.symm i) (j h)
  have hg : Has Src w g 0 := by
    unfold g
    cases e.symm i with
    | inl r => exact input.mask _ _
    | inr r => exact constant _
  rw [hw]
  exact HelperEntropy.join_has hu hv hq (L.1 i h) hg

end

/-! ## Counting the shared additions in a table -/

section

variable {X : Type} {S : Signals X} {q l w u v a d b n m : ℕ}

variable {W : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "Q" => ZMod q
local notation "View" => BatchTranscript (ZMod v) d a
local notation "Src" => batch v d a w
local notation "Layout" => (Fin d ⊕ Fin b ≃ Fin n)
local notation "Out" => Masks v b a
local notation "Low" => BatchTranscript (ZMod u) n m
local notation "Body" => Fin m → ZMod q

/-- At most one mask offset per column can be nonzero. The response
is free to have a different offset on every column. -/
def Sparse (z : Fin m → Option (Fin n) → Q) :=
  ∀ j, ∃ i, ∀ h : Fin n, some h ≠ i → z j (some h) = 0

def fields (e : Layout) (x : Bits b) (B : Out) (j : Fin m → Fin a)
    (L : Low) (f : Body) (z : Fin m → Option (Fin n) → Q)
    (h : Fin m) (i : Option (Fin n)) (X : View) : Q :=
  (match i with
    | none => (filled e x B j L f X).2 h
    | some k => (filled e x B j L f X).1 k h) + z h i

theorem table (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v) (hw : W = l+w)
    (e : Layout) (x : Bits b) (B : Out) (j : Fin m → Fin a) (L : Low) (f : Body)
    (z : Fin m → Option (Fin n) → Q) (hz : Sparse z) :
    Builds Src (outputs W (fields e x B j L f z)) (m*(2*w+2*w)) := by
  refine sparse _ (a := 2*w) ?_ ?_
  · rintro h (_|i)
    · exact translated hu hv hq hw (LiftCircuit.body hq e x B j L f h) _
    · exact translated hu hv hq hw (LiftCircuit.mask hq e x B j L f i h) _
  intro h
  obtain ⟨i,hi⟩ := hz h
  refine ⟨none,i,?_⟩
  rintro (_|t) ht hs
  · exact False.elim (ht rfl)
  change Has Src W (fun X ↦ (filled e x B j L f X).1 t h + z h (some t)) 0
  simp only [hi t hs,add_zero]
  exact free hu hv hq hw e x B j L f t h

end

end FormalProof4FHE.LWE.GSWOneCircular.ShiftWords
