import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftTrade

/-! # From zero vertex sums to changes on at most six unordered pairs -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

variable (A : Anchors (dimension k))

def vertex (i : I) : Prop := i = A.p ∨ i = A.q ∨ i = A.r

def TriangleOnly (z : Piv) : Prop :=
  ∀ i j, entry z i j ≠ 0 → vertex k A i ∧ vertex k A j

theorem cleanup (z : Balanced k) (h : ∀ i j, Far k A i j → entry z.val i j = 0) :
    TriangleOnly k A z.val := by
  have hz (i : I) (hi : ¬ vertex k A i) (j : I) : entry z.val i j = 0 := by
    have he (a : I) (ha : a ≠ A.p) : entry z.val i a = 0 := by
      by_cases ha' : i = a
      · subst a; simp [entry_eq]
      exact h i a (by unfold vertex at hi; unfold Far; grind)
    by_cases hj : j = A.p
    · subst j
      have ht : (∑ a, entry z.val i a) = 0 := congrFun (AddMonoidHom.mem_ker.mp z.property) i
      rw [Finset.sum_eq_single A.p (fun a _ ha ↦ he a ha) (by simp)] at ht
      exact ht
    exact he j hj
  intro i j hij
  exact ⟨Classical.byContradiction fun hn ↦ hij (hz i hn j),
    Classical.byContradiction fun hn ↦ hij ((symmetric k z.val i j).trans (hz j hn i))⟩

def Local (z : Piv) : Prop :=
  degrees k z = 0 ∧ (TriangleOnly k A z ∨
    ∃ (i j : I) (a : ℕ), Far k A i j ∧ z = a • trade k A i j)

theorem local_zero : Local k A 0 := by
  refine ⟨map_zero _,Or.inl ?_⟩
  intro i j h
  exact (h (by rw [entry_eq]; split <;> rfl)).elim

theorem local_correct (z : Piv) (i j : I) (h : Far k A i j) :
    Local k A (correct k A z i j) := by
  refine ⟨?_,Or.inr ⟨i,j,_,h,rfl⟩⟩
  rw [correct,map_nsmul,balanced k A i j h,smul_zero]

theorem eliminate (F : Piv → ℝ) {ε : ℝ}
    (h : ∀ z w, Local k A w → |F (z+w) - F z| ≤ ε)
    (S : Finset (I × I)) (z : Balanced k)
    (hz : ∀ i j, Far k A i j → (i,j) ∉ S → entry z.val i j = 0) :
    |F z.val - F 0| ≤ ((S.card : ℝ) + 1) * ε := by
  have hn : 0 ≤ ε := (abs_nonneg _).trans (h 0 0 (local_zero k A))
  induction S using Finset.induction_on generalizing z with
  | empty =>
    have hl : Local k A z.val := ⟨AddMonoidHom.mem_ker.mp z.property,
      Or.inl (cleanup k A z fun i j he ↦ hz i j he (by simp))⟩
    simpa using h 0 z.val hl
  | @insert x S hx ih =>
    obtain ⟨i,j⟩ := x
    rw [Finset.card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    by_cases hf : Far k A i j
    · let w := correct k A z.val i j
      have hw : Local k A w := local_correct k A z.val i j hf
      let y : Balanced k := ⟨z.val + w,AddMonoidHom.mem_ker.mpr
        (by rw [map_add,hw.1,AddMonoidHom.mem_ker.mp z.property,zero_add])⟩
      have hy : ∀ a b, Far k A a b → (a,b) ∉ S → entry y.val a b = 0 := by
        intro a b hab hs
        change entry (z.val + correct k A z.val i j) a b = _
        rw [corrected k A z.val i j hf a b hab]
        split
        · rfl
        next he => exact hz a b hab (by simp; grind)
      have ht := h z.val w hw
      rw [abs_sub_comm] at ht
      apply (abs_sub_le (F z.val) (F y.val) (F 0)).trans
      exact (add_le_add ht (ih y hy)).trans (by linarith)
    have ht := ih z (fun a b hab hs ↦ hz a b hab (by simp; grind))
    linarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice
