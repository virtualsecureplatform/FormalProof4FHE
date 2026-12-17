import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationLayout

/-! # Only simultaneous changes of one key bit and one message bit survive -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine (Secret)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => depth k
local notation "w" => scale k ^ 3
local notation "H" => depth k * scale k ^ 3
local notation "Z" => Bits (H)
local notation "A" => Bits (depth k)
local notation "B" => Bits (H - depth k)

variable {n : ℕ}

def toggle (i : Fin n) (a : Bits n) : Bits n :=
  fun j ↦ if j = i then !(a j) else a j

theorem twice (i : Fin n) : Function.Involutive (toggle i) := by
  intro a
  funext j
  by_cases h : j = i <;> simp [toggle,h]

def splice (l : ℕ) (a b : Bits n) : Bits n := fun j ↦ if j.val < l then b j else a j

theorem toggle_splice (i : Fin n) (a b : Bits n) :
    splice i.val (toggle i a) b = toggle i (splice i.val a b) := by
  funext j
  by_cases h : j = i <;> simp [toggle,splice,h]

variable (F : Bits n → Bits n → ℝ)

def rectangle (i : Fin n) (a c : Bits n) :=
  F a c - F a (toggle i c) - F (toggle i a) c + F (toggle i a) (toggle i c)

theorem adjacent (i : Fin n) (a b : Bits n) :
    F a (splice (i.val+1) a b) + F a (splice (i.val+1) a (toggle i b)) =
      F a (splice i.val a b) + F a (toggle i (splice i.val a b)) := by
  have step (x : Bits n) : splice (i.val+1) a x =
      if a i = x i then splice i.val a x else toggle i (splice i.val a x) := by
    funext j
    by_cases h : j = i
    · subst j
      cases ha : a i <;> cases hx : x i <;> simp [splice,toggle,ha,hx]
    have hj : j.val ≠ i.val := mt Fin.ext h
    have he : j.val < i.val + 1 ↔ j.val < i.val := by omega
    split <;> simp [splice,toggle,he,h]
  have ignore : splice i.val a (toggle i b) = splice i.val a b := by
    funext j
    by_cases h : j = i <;> simp [splice,toggle,h]
  rw [step,step,ignore]
  have hi : toggle i b i = !(b i) := by simp [toggle]
  rw [hi]
  cases ha : a i <;> cases hb : b i <;> simp [add_comm]

noncomputable def stageAt (l : ℕ) := 𝔼 a, 𝔼 b, F a (splice l a b)

noncomputable def edge (i : Fin n) :=
  𝔼 a, 𝔼 b, rectangle F i a (splice i.val a b)

theorem edge_eq (i : Fin n) :
    edge F i = 4 * (stageAt F i.val - stageAt F (i.val+1)) := by
  let P : Equiv.Perm (Bits n) := ⟨toggle i,toggle i,twice i,twice i⟩
  let f (a b : Bits n) := F a (splice i.val a b) - F a (toggle i (splice i.val a b))
  have h1 (a : Bits n) : (𝔼 b, f a b) = 2 *
      ((𝔼 b, F a (splice i.val a b)) - 𝔼 b, F a (splice (i.val+1) a b)) := by
    have hp : (𝔼 b, F a (splice (i.val+1) a (toggle i b))) =
        𝔼 b, F a (splice (i.val+1) a b) :=
      Fintype.expect_equiv P _ _ fun _ ↦ rfl
    have ht := congrArg (fun g : Bits n → ℝ ↦ 𝔼 b, g b) (funext (adjacent F i a))
    simp only [Finset.expect_add_distrib] at ht
    rw [hp] at ht
    unfold f
    rw [Finset.expect_sub_distrib]
    linarith only [ht]
  have h2 : (𝔼 a, 𝔼 b, f (toggle i a) b) = 𝔼 a, 𝔼 b, f a b :=
    Fintype.expect_equiv P _ _ fun _ ↦ rfl
  have he (a b : Bits n) : rectangle F i a (splice i.val a b) = f a b + f (toggle i a) b := by
    unfold f rectangle
    rw [toggle_splice,twice i _]
    ring
  simp_rw [edge,he,Finset.expect_add_distrib,h2,h1,← Finset.mul_expect,
    Finset.expect_sub_distrib]
  unfold stageAt
  ring

theorem telescope :
    (𝔼 a, F a a) - (𝔼 a, 𝔼 b, F a b) = (∑ i, edge F i) / 4 := by
  have z (a b : Bits n) : splice 0 a b = a := by funext j; simp [splice]
  have last (a b : Bits n) : splice n a b = b := by funext j; simp [splice]
  have hz : stageAt F 0 = 𝔼 a, F a a := by simp only [stageAt,z,Finset.expect_const Finset.univ_nonempty]
  have hn : stageAt F n = 𝔼 a, 𝔼 b, F a b := by simp only [stageAt,last]
  rw [← hz,← hn]
  simp_rw [edge_eq]
  have h : (∑ i : Fin n, (stageAt F i.val - stageAt F (i.val + 1))) =
      stageAt F 0 - stageAt F n := by
    rw [Finset.sum_fin_eq_sum_range,← Finset.sum_range_sub' (stageAt F) n]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [dite_eq_left (Finset.mem_range.mp hi)]
  rw [← Finset.mul_sum,h]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
