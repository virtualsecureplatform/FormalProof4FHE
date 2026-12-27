import FormalProof4FHE.LWE.GSWOneCircularClassRankSecurity
import FormalProof4FHE.LWE.GSWOneCircularGridRankSecurity

/-! # Integer characters on a translated parity grid -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.GridMoments

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters

open AffineRelations (terms point IsRelation)
open RelationNoise (coefficient)
open ParityGrid (Layout parity entry padded at_slot belongs seed code_eq)
open Finsupp (linearCombination)

/-! ## Signs and supports of the parity grid words -/

section

variable {n d r : ℕ}
local notation "Seed" => Bits d
local notation "Axis" => Option (Fin d)
local notation "Cells" => Finset (Fin d)

def bit (b : Bool) : ℤ := if b then 1 else 0

def sign (b : Bool) : ℤ := 1 - 2 * bit b

theorem xor (b c : Bool) : sign (b ^^ c) = sign b * sign c := by
  cases b <;> cases c <;> norm_num [sign,bit]

theorem twice (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign,bit]

def monomial (x : Seed) (U : Cells) := ∏ i ∈ U, bit (x i)

def character (x : Seed) (U : Cells) := ∏ i ∈ U, sign (x i)

def indices : List (Option (Fin d)) → Finset (Fin d)
  | [] => ∅
  | none :: t => indices t
  | some i :: t =>
      if i ∈ indices t then (indices t).erase i else insert i (indices t)

theorem size (w : List Axis) : (indices w).card ≤ w.length := by
  induction w with
  | nil => simp [indices]
  | cons i w ih =>
    rw [List.length_cons]
    cases i with
    | none => exact ih.trans (Nat.le_succ _)
    | some i =>
      rw [indices]
      split
      · exact Finset.card_erase_le.trans (ih.trans (Nat.le_succ _))
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)

theorem evaluate (x : Seed) (w : List Axis) :
    sign (parity w (ParityGrid.get x)) = character x (indices w) := by
  induction w with
  | nil => simp [indices,character,parity,sign,bit]
  | cons i w ih =>
    rw [ParityGrid.cons,xor,ih]
    cases i with
    | none => simp [indices,ParityGrid.get,sign,bit]
    | some i =>
      simp only [ParityGrid.get,Option.elim_some,indices,character]
      split
      next h =>
        rw [← Finset.mul_prod_erase (indices w) (fun j ↦ sign (x j)) h,← mul_assoc,twice,one_mul]
      next h => rw [Finset.prod_insert h]

theorem realize (U : Cells) :
    ∃ w : List Axis, w.length = U.card ∧ indices w = U := by
  induction U using Finset.induction_on with
  | empty => exact ⟨[],rfl,rfl⟩
  | @insert i U hi ih =>
    obtain ⟨w,h,e⟩ := ih
    exact ⟨some i :: w,by simp [h,hi],by simp [indices,e,hi]⟩

end

/-! ## Integer moments of an affine relation -/

section

variable {A : Type} {n : ℕ}

def mass (z : A →₀ ℤ) (f : A → ℤ) := ∑ a ∈ z.support, z a * f a

theorem scale (z : A →₀ ℤ) (c : ℤ) (f : A → ℤ) :
    mass z (fun a ↦ c * f a) = c * mass z f := by
  simp only [mass,Finset.mul_sum,mul_left_comm c]

theorem integrate {I : Type} (z : A →₀ ℤ) (T : Finset I) (f : A → I → ℤ) :
    mass z (fun a ↦ ∑ i ∈ T, f a i) = ∑ i ∈ T, mass z (fun a ↦ f a i) := by
  simp only [mass,Finset.mul_sum]
  exact Finset.sum_comm

variable {s : A → Bits n} {z : A →₀ ℤ}

theorem total (hz : IsRelation (fun a ↦ terms (s a)) z) :
    (∑ a ∈ z.support, z a) = 0 := by
  have hu (x : Bits n) : point (terms x) none = 1 := by
    simp [point,terms,Finset.sum_apply,Pi.single_apply]
  unfold IsRelation at hz
  have h := congrFun hz none
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
    Pi.zero_apply,hu,smul_eq_mul,mul_one] at h
  exact h

theorem linear (hz : IsRelation (fun a ↦ terms (s a)) z) (i : Fin n) :
    mass z (fun a ↦ bit (s a i)) = 0 := by
  unfold IsRelation at hz
  have hu (x : Bits n) : point (terms x) (some i) = bit (x i) := by
    simp [point,terms,bit,Finset.sum_apply,Pi.single_apply]
  have hh := congrFun hz (some i)
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
    Pi.zero_apply,hu,smul_eq_mul] at hh
  exact hh

theorem sign_zero (hz : IsRelation (fun a ↦ terms (s a)) z) (i : Fin n) :
    mass z (fun a ↦ sign (s a i)) = 0 := by
  have ht := linear hz i
  simp only [mass] at ht
  simp only [mass,sign,mul_sub,mul_one,Finset.sum_sub_distrib,total hz,
    mul_left_comm _ (2:ℤ),← Finset.mul_sum,ht,mul_zero,sub_self]

theorem polar (hz : IsRelation (fun a ↦ terms (s a)) z) (i j : Fin n) :
    mass z (fun a ↦ sign (s a i) * sign (s a j)) =
      4 * mass z (fun a ↦ bit (s a i) * bit (s a j)) := by
  have h (a : A) : z a * (sign (s a i) * sign (s a j)) =
      z a - 2 * (z a * bit (s a i)) - 2 * (z a * bit (s a j)) +
      4 * (z a * (bit (s a i) * bit (s a j))) := by unfold sign; ring
  have he := linear hz
  unfold mass at he
  simp only [mass,h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,total hz,
    he,mul_zero,sub_self,zero_add]

end

/-! ## Every short character is a measured slot -/

section

variable {n d r : ℕ}
local notation "Seed" => Bits d
local notation "Cells" => Finset (Fin d)
local notation "Pos" => Fin n

variable (ι : Layout n d r)

noncomputable def supportAt (i j : Pos) : Cells :=
  indices (ParityGrid.word ι i ++ ParityGrid.word ι j)

theorem length_le (i : Pos) : (ParityGrid.word ι i).length ≤ r := by
  unfold ParityGrid.word
  split <;> simp

theorem card_le (i j : Pos) : (supportAt ι i j).card ≤ 2*r := by
  apply (size _).trans
  rw [List.length_append,two_mul]
  exact Nat.add_le_add (length_le ι i) (length_le ι j)

theorem interaction (x : Seed) (i j : Pos) :
    character x (supportAt ι i j) =
      sign (ParityGrid.code ι x i) * sign (ParityGrid.code ι x j) := by
  rw [supportAt,← evaluate,ParityGrid.append,xor,← entry,← entry]

variable {A : Type} (l : Bits n) {s : A → Bits n} {z : A →₀ ℤ}

theorem low (hs : ∀ a, belongs ι l (s a)) (hz : IsRelation (fun a ↦ terms (s a)) z)
    (U : Cells) (hU : U.card ≤ r) :
    mass z (fun a ↦ character (seed ι l (s a)) U) = 0 := by
  obtain ⟨w,hw,he⟩ := realize U
  obtain ⟨p,hp⟩ := padded (r := r) w (hw.trans_le hU)
  have hh (a : A) :
      character (seed ι l (s a)) U = sign (l (ι p)) * sign (s a (ι p)) := by
    rw [← he,← evaluate,← hp,← at_slot ι,code_eq ι l _ (hs a),xor,mul_comm]
  simp_rw [hh]
  rw [scale,sign_zero hz,mul_zero]

theorem pair_character (hs : ∀ a, belongs ι l (s a)) (hz : IsRelation (fun a ↦ terms (s a)) z)
    (i j : Pos) :
    4 * mass z (fun a ↦ bit (s a i) * bit (s a j)) =
      sign (l i ^^ l j) * mass z (fun a ↦ character (seed ι l (s a)) (supportAt ι i j)) := by
  rw [← polar hz,← scale]
  apply congrArg (mass z)
  funext a
  rw [interaction,code_eq ι l _ (hs a),code_eq ι l _ (hs a),xor,xor,xor]
  cases l i <;> cases l j <;> norm_num [sign,bit] <;> ring

end

end FormalProof4FHE.LWE.GSWOneCircular.GridMoments
