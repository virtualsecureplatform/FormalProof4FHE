import FormalProof4FHE.LWE.GSWOneCircularHintSlicesStored

/-! # Complete relative information in groups of hints assigned to an endpoint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintRecords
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
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HiddenHint (erase)
open Restriction (join)

open HintSlices (Valid)
open ShiftSecret (stars)

/-! ## Grouping internal pair hints by a chosen endpoint -/

section

/-! ## A uniform mixture of shifts of the internal hints -/

section
variable (k : ℕ)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Rows" => Bits (Nat.choose (aux k) 2)

variable {u v : ℕ} (e : Fin u ⊕ Fin v ≃ Fin (aux k))
local notation "outsideSet" => UnaryHint.outside k e
local notation "inner" => FixedBlock.remaining (UnaryHint.outside k e)

def owner (a : Rows) (j : Col) := if a j then (Half.pair j).1 else (Half.pair j).2

theorem owns (a : Rows) (j : Col) (hj : j ∈ inner) :
    ∃ i, owner k a j = e (.inl i) := by
  have hx : owner k a j ∉ outsideSet := by
    obtain ⟨i,l,h,rfl⟩ := Triangle.covers j
    rw [FixedBlock.stays] at hj
    rw [owner,Half.pair_rank]
    split
    · exact hj.1
    exact hj.2
  obtain ⟨i,hi⟩ := e.surjective (owner k a j)
  cases i with
  | inl i => exact ⟨i,hi.symm⟩
  | inr i => exact False.elim (hx (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩))

noncomputable def familyAt (a z : Rows) (x : Bits u) :=
  stars k outsideSet a (join e Bool (x,fun _ ↦ false)) z

theorem valid (a z : Rows) : Valid k (familyAt k e a z) := by
  refine ⟨v,e,fun _ ↦ false,ShiftSecret.retained k outsideSet a,z,
    ShiftSecret.orientation k e _ a,?_⟩
  funext x
  exact ShiftSecret.restore k _ a _ z

theorem action (a z : Rows) (x : Bits u) (j : Col) :
    familyAt k e a z x j =
      if j ∈ inner then z j ^^ join e Bool (x,fun _ ↦ false) (owner k a j) else z j := by
  cases hx : a j <;> simp [familyAt,ShiftSecret.stars,ShiftSecret.coin,owner,hx]

theorem uniform (a : Rows) (f : Rows → ℝ) :
    (𝔼 z, 𝔼 x, f (familyAt k e a z x)) = 𝔼 h, f h := by
  rw [Finset.expect_comm]
  conv_rhs => rw [← Finset.expect_const (ι := Bits u) Finset.univ_nonempty (𝔼 h, f h)]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  have ht : Function.Involutive (fun z ↦ familyAt k e a z x) := by
    intro z
    funext j
    by_cases hj : j ∈ inner <;> simp [action,hj]
  exact Fintype.expect_equiv (ht.toPerm _) _ _ fun _ ↦ rfl

end

end

/-! ## A lossless record up to one bit per endpoint -/

section

/-! ## Relative bits at every internal edge except the erased position -/

section
variable (k : ℕ)
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Rows" => Bits (Nat.choose (aux k) 2)

variable {u v : ℕ} (e : Fin u ⊕ Fin v ≃ Fin (aux k))
local notation "inner" => FixedBlock.remaining (UnaryHint.outside k e)

variable (a : Bits (Nat.choose (aux k) 2)) (c : Fin (Nat.choose (aux k) 2))

def member (i : I) (j : Col) := j ∈ inner ∧ j ≠ c ∧ owner k a j = i

noncomputable def rep (i : I) : Col :=
  if h : ∃ j, member k e a c i j then h.choose else c

theorem selected {j : Col} (hj : j ∈ inner) (hc : j ≠ c) :
    member k e a c (owner k a j) (rep k e a c (owner k a j)) := by
  have h : ∃ l, member k e a c (owner k a j) l := ⟨j,hj,hc,rfl⟩
  rw [rep,dite_eq_left h]
  exact h.choose_spec

noncomputable def summary (z : Rows) : Rows := fun j ↦
  if j = c then false else
  if j ∈ inner then z j ^^ z (rep k e a c (owner k a j)) else z j

noncomputable def pins (z : Rows) : Bits u :=
  fun i ↦ erase k c z (rep k e a c (e (.inl i)))

theorem erased (z : Rows) : summary k e a c (erase k c z) = summary k e a c z := by
  funext j
  by_cases hc : j=c
  · simp [summary,hc]
  by_cases hj : j ∈ inner
  · have hm := selected k e a c hj hc
    simp [summary,hc,hj,HiddenHint.digit,hm.2.1]
  simp [summary,hc,hj,HiddenHint.digit]

theorem invariant (z : Rows) (x : Bits u) :
    summary k e a c (familyAt k e a z x) = summary k e a c z := by
  funext j
  by_cases hc : j=c
  · simp [summary,hc]
  by_cases hj : j ∈ inner
  · have hm := selected k e a c hj hc
    simp only [summary,hc,↓reduceIte,hj,action,hm.1,hm.2.2]
    rw [Bool.xor_right_comm]
    simp
  simp [summary,hc,hj,action]

theorem recover (z y : Rows)
    (hs : summary k e a c z = summary k e a c y)
    (hp : pins k e a c z = pins k e a c y) : erase k c z = erase k c y := by
  funext j
  by_cases hc : j=c
  · simp [HiddenHint.digit,hc]
  have ht := congrFun hs j
  by_cases hj : j ∈ inner
  · obtain ⟨i,hi⟩ := owns k e a j hj
    have hm := selected k e a c hj hc
    have hh := congrFun hp i
    simp only [pins,← hi,HiddenHint.digit,hm.2.1,↓reduceIte] at hh
    simp only [summary,hc,↓reduceIte,hj,hh] at ht
    simpa [HiddenHint.digit,hc] using congrArg (fun b ↦ b ^^ y (rep k e a c (owner k a j))) ht
  simpa [summary,hc,hj,HiddenHint.digit] using ht

theorem relative (z : Rows) {i j : Col} (hi : i ∈ inner) (hj : j ∈ inner)
    (hic : i ≠ c) (hjc : j ≠ c) (ho : owner k a i = owner k a j) :
    (summary k e a c z i ^^ summary k e a c z j) = (z i ^^ z j) := by
  simp only [summary,hic,hjc,↓reduceIte,hi,hj,ho]
  rw [Bool.xor_right_comm]
  simp

end

end

end FormalProof4FHE.LWE.GSWOneCircular.HintRecords
