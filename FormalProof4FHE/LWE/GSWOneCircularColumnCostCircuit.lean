import FormalProof4FHE.LWE.GSWOneCircularColumnInsertBatch
import FormalProof4FHE.LWE.GSWOneCircularShiftWordsCircuit

/-! # Charging only the selected key and challenge columns -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ColumnCost
open scoped FormalProof4FHE
open GSWSelfKey Prediction
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open LiftCircuit (filled)
open Restriction (Masks)
open ColumnInsert (fill put)
open ShiftWords (outputs Sparse fields)
open Finset

/-! ## Inserting selected input columns by wiring -/

section

variable {q d l m n : ℕ} [NeZero q]

variable {t w : ℕ} {H : Finset (Fin m)}
local notation "Col" a:arg => Fin a → Fin d → ZMod q
local notation "From" => BatchTranscript (ZMod q) d t
local notation "Idx" => ({j // j ∈ H} ↪ Fin t)

omit [NeZero q] in
theorem mask (e : Idx) (U : Col m) (X : From) (i : Fin d) (j : Fin m) :
    (fill e U X).1 i j = if h : j ∈ H then X.1 i (e ⟨j,h⟩) else U j i := by
  change put e _ U j i = _
  by_cases h : j ∈ H
  · simp [put,h]
    rfl
  · simp [put,h]

omit [NeZero q] in
theorem body (e : Idx) (U : Col m) (X : From) (j : Fin m) :
    (fill e U X).2 j = if h : j ∈ H then X.2 (e ⟨j,h⟩) else 0 := rfl

omit [NeZero q] in
theorem copy (e : Idx) (U : Col m) :
    Builds (batch q d t w) (pull (fill e U) (batch q d m w)) 0 := by
  have hs : BatchSize (batch q d t w) w (fill e U) 0 := by
    constructor
    · intro i j
      by_cases h : j ∈ H
      · simp only [mask,h,↓reduceDIte]
        exact input.mask _ _
      simp only [mask,h,↓reduceDIte]
      exact constant _
    intro j
    by_cases h : j ∈ H
    · simp only [body,h,↓reduceDIte]
      exact input.body _
    simp only [body,h,↓reduceDIte]
    exact constant _
  simpa only [mul_zero] using bundle hs

omit [NeZero q] in
theorem empty (e : Idx) (U : Col m) (h : H = ∅) (X Y : From) :
    fill e U X = fill e U Y := by
  subst H
  apply Prod.ext
  · ext i j
    simp [mask]
  funext j
  simp [body]

end

/-! ## The cost of a live column and the constancy of the others -/

section

variable {X : Type} {S : Signals X} {q l w u v a d b n m : ℕ}

variable {W : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "Src" => batch v d a w
local notation "Layout" => (Fin d ⊕ Fin b ≃ Fin n)
local notation "Out" => Masks v b a
local notation "Low" => BatchTranscript (ZMod u) n m
local notation "Body" => Fin m → ZMod q

variable {t : ℕ} {H : Finset (Fin a)}
local notation "Idx" => ({j // j ∈ H} ↪ Fin t)
local notation "Mask" => (Fin a → Fin d → ZMod v)
local notation "From" => BatchTranscript (ZMod v) d t
local notation "Line" => Option (Fin n)
local notation "Offset" => Fin m → Option (Fin n) → ZMod q

theorem one (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v) (hw : W = l+w)
    (e : Layout) (x : Bits b) (B : Out) (j : Fin m → Fin a) (L : Low) (f : Body)
    (z : Offset) (hz : Sparse z) (h : Fin m) :
    Builds Src (⋃ i, wires W (fields e x B j L f z h i)) (2*w+2*w) := by
  let one := fun _ : Fin 1 ↦ h
  have hs : Sparse (z ∘ one) := fun _ ↦ hz h
  have he := ShiftWords.table hu hv hq hw e x B (j ∘ one) (SplitLift.take one L)
    (f ∘ one) (z ∘ one) hs
  rw [one_mul] at he
  refine he.series (.wires ?_)
  rintro p hp
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
  refine Set.mem_iUnion.mpr ⟨0,Set.mem_iUnion.mpr ⟨i,?_⟩⟩
  cases i <;> exact hi

omit [NeZero q] [NeZero u] [NeZero v] in
theorem inactive (p : Idx) (U : Mask)
    (e : Layout) (x : Bits b) (B : Out) (j : Fin m → Fin a) (L : Low) (f : Body)
    (z : Offset) (h : Fin m) (hh : j h ∉ H) (i : Line) (X Y : From) :
    fields e x B j L f z h i (fill p U X) = fields e x B j L f z h i (fill p U Y) := by
  have he : ∀ r, (BlockLWE.install e x B (fill p U X)).1 r (j h) =
      (BlockLWE.install e x B (fill p U Y)).1 r (j h) := by
    intro r
    change Sum.elim (fill p U X).1 B (e.symm r) (j h) =
      Sum.elim (fill p U Y).1 B (e.symm r) (j h)
    cases e.symm r with
    | inl k =>
      change (fill p U X).1 k (j h) = (fill p U Y).1 k (j h)
      simp [mask,hh]
    | inr k => rfl
  have hy : (BlockLWE.install e x B (fill p U X)).2 (j h) =
      (BlockLWE.install e x B (fill p U Y)).2 (j h) := by
    simp [BlockLWE.install,body,hh]
  cases i <;> simp only [fields,filled,NativeResize.widen,NativeResize.merge,
    HelperEntropy.join,SplitLift.take,Pi.add_apply,Matrix.of_apply,he,hy]

end

/-! ## No charge for the columns generated entirely from constants -/

section

variable {X : Type} {S : Signals X} {q l w u v a d b n m : ℕ}

variable {W : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "Layout" => (Fin d ⊕ Fin b ≃ Fin n)
local notation "Out" => Masks v b a
local notation "Low" => BatchTranscript (ZMod u) n m
local notation "Body" => Fin m → ZMod q

variable {t : ℕ} {H : Finset (Fin a)}
local notation "Idx" => ({j // j ∈ H} ↪ Fin t)
local notation "Mask" => (Fin a → Fin d → ZMod v)
local notation "From" => BatchTranscript (ZMod v) d t
local notation "Line" => Option (Fin n)
local notation "Offset" => Fin m → Option (Fin n) → ZMod q

theorem table (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v) (hw : W = l+w)
    (p : Idx) (U : Mask) (e : Layout) (x : Bits b) (B : Out) (j : Fin m → Fin a)
    (L : Low) (f : Body) (z : Offset) (hz : Sparse z) :
    Builds (batch v d t w) (pull (fill p U) (outputs W (fields e x B j L f z)))
      (∑ h, if j h ∈ H then 2*w+2*w else 0) := by
  let F := fields e x B j L f z
  let G (h : Fin m) := ⋃ i, wires W (F h i)
  change Builds _ (pull _ (⋃ h, G h)) _
  rw [pull,Set.image_iUnion]
  apply ShiftWords.gather
  intro h
  by_cases hh : j h ∈ H
  · rw [ite_eq_left hh]
    simpa only [zero_add,pull] using!
      (copy (w := w) p U).series ((one hu hv hq hw e x B j L f z hz h).subst (fill p U))
  rw [ite_eq_right hh]
  have he (i : Line) (X : From) : F h i (fill p U X) = F h i (fill p U 0) :=
    inactive p U e x B j L f z h hh i X 0
  have hs := ShiftWords.gather (S := batch v d t w)
    (fun i : Line ↦ wires W (fun _ : From ↦ F h i (fill p U 0)))
    (fun _ ↦ 0) (fun _ ↦ constant _)
  simp only [sum_const_zero] at hs
  refine hs.series (.wires ?_)
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨i,k,rfl⟩ := Set.mem_iUnion.mp ha
  refine Set.mem_iUnion.mpr ⟨i,k,?_⟩
  funext X
  simp only [Function.comp_apply,he]

/-- Count the key positions once and the candidate positions twice. -/
theorem total {c : ℕ} (T : Finset (Fin (m+c))) (w : ℕ) :
    (∑ h : Fin m, if Fin.castAdd c h ∈ T then 2*w+2*w else 0) +
      ((∑ h : Fin c, if Fin.natAdd m h ∈ T then 2*w+2*w else 0) +
       (∑ h : Fin c, if Fin.natAdd m h ∈ T then 2*w+2*w else 0)) ≤ T.card * (8*w) := by
  have he : (∑ h, if h ∈ T then 2*w+2*w else 0) = T.card*(2*w+2*w) := by
    rw [← sum_filter]
    simp
  rw [Fin.sum_univ_add] at he
  rw [show T.card*(8*w) = T.card*(2*w+2*w) + T.card*(2*w+2*w) by ring]
  omega

end

end FormalProof4FHE.LWE.GSWOneCircular.ColumnCost
