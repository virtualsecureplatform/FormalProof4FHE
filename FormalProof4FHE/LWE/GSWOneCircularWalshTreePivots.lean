import FormalProof4FHE.LWE.GSWOneCircularWalshBandSecurity

/-! # Preserving adaptive paths by changing pivot coordinates -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshTree

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct

open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal

/-! ## Translation-invariant equality of measurement lists -/

section

variable {n q m r t : ℕ}
local notation "K" => Bits n
local notation "Coords" => Finset (Fin n)
local notation "Map" => Bits n → Bits q

/-- The partition induced by the answers is preserved by translations. -/
def Stable (L : Map) :=
  ∀ u v, L u = L v → ∀ t, L (combine u t) = L (combine v t)

theorem Stable.respects {L : Map} (h : Stable L) : Respects L := by
  intro u v he
  simpa [show combine v v = emptyBits from funext fun j ↦ by simp [combine,emptyBits]]
    using h u v he v

theorem Stable.shift {L : Map} (h : Stable L) {u : K} (hu : L u = L emptyBits) (s : K) :
    L (combine u s) = L s := by
  simpa [show combine (emptyBits : K) s = s from funext fun i ↦ by simp [combine,emptyBits]]
    using h u _ hu s

theorem answers_stable (Z : Fin q → K) : Stable (answers Z) := by
  intro u v he s
  funext j
  have h : walsh (Z j) (combine u s) = walsh (Z j) (combine v s) := by
    apply Int.cast_injective (α := ℝ)
    rw [NativeBias.character,NativeBias.character,answers_eq Z he j]
  simp [answers,h]

def stack (L : Map) (M : K → Bits m) (s : K) : Bits (q+m) :=
  Fin.append (L s) (M s)

theorem stack_eq (L : Map) (M : K → Bits m) (u v : K) :
    stack L M u = stack L M v ↔ L u = L v ∧ M u = M v := by
  constructor
  · intro h
    exact ⟨funext fun i ↦ by simpa [stack] using congrFun h (Fin.castAdd m i),
      funext fun i ↦ by simpa [stack] using congrFun h (Fin.natAdd q i)⟩
  rintro ⟨h,h'⟩
  simp [stack,h,h']

theorem Stable.stack {L : Map} {M : K → Bits m} (hl : Stable L) (hm : Stable M) :
    Stable (WalshTree.stack L M) := by
  intro u v h s
  obtain ⟨h₁,h₂⟩ := (stack_eq ..).mp h
  exact (stack_eq ..).mpr ⟨hl u v h₁ s,hm u v h₂ s⟩

def dropSet (A : Coords) (s : K) : K := fun i ↦ if i ∈ A then false else s i

theorem drop_xor (A : Coords) (s t : K) :
    dropSet A (combine s t) = combine (dropSet A s) (dropSet A t) := by
  funext i
  by_cases h : i ∈ A <;> simp [dropSet,h,combine]

theorem Stable.drop {L : Map} (hl : Stable L) (A : Coords) : Stable (L ∘ dropSet A) := by
  intro u v h s
  simp only [Function.comp_apply,drop_xor]
  exact hl _ _ h _

end

/-! ## Small pivot sets for prescribed parity answers -/

section

variable {n q m r t : ℕ}
local notation "K" => Bits n
local notation "Coords" => Finset (Fin n)
local notation "Map" => Bits n → Bits q

/-- Any attainable answer can be realized by changing just the coordinates in I. -/
def Spans (L : Map) (I : Coords) := ∀ x, ∃ y, Supported I y ∧ L y = L x

theorem pivots {L : Map} (hl : Stable L) :
    ∃ I : Coords, I.card ≤ q ∧ Spans L I ∧ Distinct L I := by
  let Z := Finset.univ.filter (Spans L)
  have ht : Spans L Finset.univ := fun x ↦ ⟨x,by simp [Supported],rfl⟩
  obtain ⟨I,hi,hm⟩ := Finset.exists_min_image Z Finset.card ⟨Finset.univ,by simp [Z,ht]⟩
  have hs := (Finset.mem_filter.mp hi).2
  suffices hh : Distinct L I from ⟨I,distinct_size L hh,hs,hh⟩
  intro u v hu hv he
  by_contra hn
  obtain ⟨i,h⟩ := Function.ne_iff.mp hn
  have hI : i ∈ I := by
    by_contra hc
    exact h ((hu i hc).trans (hv i hc).symm)
  have hzero := hl.respects _ _ he
  have hbit : combine u v i = true := by simpa [combine]
  have hsm : Spans L (I.erase i) := by
    intro x
    obtain ⟨w,hw,hw'⟩ := hs x
    by_cases hb : w i = true
    · refine ⟨combine (combine u v) w,?_,(hl.shift hzero w).trans hw'⟩
      intro j hj
      by_cases heq : j = i
      · subst j
        rw [show combine (combine u v) w i = xor (combine u v i) (w i) from rfl,hbit,hb]
        rfl
      have hnj : j ∉ I := fun hm ↦ hj (Finset.mem_erase.mpr ⟨heq,hm⟩)
      simp [combine,hu j hnj,hv j hnj,hw j hnj]
    refine ⟨w,?_,hw'⟩
    intro j hj
    by_cases heq : j = i
    · subst j; simpa using hb
    exact hw j (fun h' ↦ hj (Finset.mem_erase.mpr ⟨heq,h'⟩))
  have hle := hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsm⟩)
  exact (Finset.card_erase_lt_of_mem hI).not_ge hle

theorem representatives {L : Map} (hl : Stable L) :
    ∃ (I : Coords) (p : K → K), I.card ≤ q ∧
      (∀ x, Supported I (p x)) ∧ (∀ x, L (p x) = L x) ∧
      ∀ x y, L x = L y → p x = p y := by
  obtain ⟨I,hi,hh,hd⟩ := pivots hl
  choose p hp he using hh
  exact ⟨I,p,hi,hp,he,fun x y h ↦ hd _ _ (hp x) (hp y)
    ((he x).trans (h.trans (he y).symm))⟩

end

/-! ## Random shifts preserving both earlier coordinates and parity answers -/

section

variable {n q m r t : ℕ}
local notation "K" => Bits n
local notation "Coords" => Finset (Fin n)
local notation "Map" => Bits n → Bits q

/-- Change free bits according to x and add the compensating pivot bits. -/
def changeBy (A : Coords) (c : K → K) (x : K) : K := combine (dropSet A x) (c x)

structure Correct (C : Coords) (L : Map) (A : Coords) (c : K → K) : Prop where
  size : A.card ≤ C.card + q
  confined : ∀ x, Supported A (c x)
  consistent : ∀ x y, L (dropSet A x) = L (dropSet A y) → c x = c y
  keeps : ∀ x i, i ∈ C → changeBy A c x i = false
  kernel : ∀ x, L (changeBy A c x) = L emptyBits

theorem correction (C : Coords) {L : Map} (hl : Stable L) :
    ∃ A c, Correct C L A c := by
  obtain ⟨I,p,hi,hp,he,ht⟩ := representatives (hl.drop C)
  let A := C ∪ I
  let c := fun x ↦ dropSet C (p (dropSet A x))
  have hd (x) : dropSet C (dropSet A x) = dropSet A x := by
    funext i
    by_cases h : i ∈ C <;> simp [dropSet,A,h]
  refine ⟨A,c,(Finset.card_union_le C I).trans (by omega),?_,?_,?_,?_⟩
  · intro x i h
    have h' : i ∉ I := fun hh ↦ h (Finset.mem_union_right _ hh)
    simp [c,dropSet,hp _ i h']
  · intro x y h
    apply congrArg (dropSet C)
    exact ht _ _ (by simp only [Function.comp_apply,hd,h])
  · intro x i h
    simp [changeBy,A,c,combine,dropSet,h]
  intro x
  refine hl.respects _ _ ?_
  symm
  simpa only [Function.comp_apply,hd] using he (dropSet A x)

theorem Correct.same {C A : Coords} {L : Map} {M : K → Bits m} {c : K → K}
    (hc : Correct C L A c) (hm : Stable M) (s x y : K)
    (he : stack L M (dropSet A x) = stack L M (dropSet A y)) :
    c x = c y ∧ M (combine (changeBy A c x) s) = M (combine (changeBy A c y) s) := by
  obtain ⟨h,h'⟩ := (stack_eq ..).mp he
  have hk := hc.consistent _ _ h
  refine ⟨hk,hm _ _ ?_ s⟩
  rw [changeBy,changeBy,hk]
  exact hm _ _ h' _

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshTree
