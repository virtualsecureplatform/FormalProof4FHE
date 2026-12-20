module
public import FormalProof4FHE.TFHE.PBSSieveOrders
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sieve
open Double Triple.Dormant
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
variable {p q r : ℕ}
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "D" => Cone.distinct n os
local notation "U" => fun l => (List.length l:ℝ) * (1/2^40)

variable (z : Price)
open Classical in
def outstanding (z : Price) (n : ℕ) : List Op → ℝ
  | [] => 0
  | a::l => if covered n (a::l) then 0 else if Frontier.known n (a::l) then outstanding z n l
    else outstanding z n l + z l a

open Classical in
def number (n : ℕ) : List Op → ℕ
  | [] => 0
  | a::l => if covered n (a::l) then 0 else if Frontier.known n (a::l) then number n l
    else number n l + 1

theorem length : number n os ≤ os.length := by
  induction os with
  | nil => exact le_rfl
  | cons o os ih =>
    rw [number,List.length_cons]
    split_ifs <;> omega

theorem short : number n os ≤ os.length - 2299 := by
  induction os with
  | nil => exact le_rfl
  | cons o os ih =>
    by_cases hs : (o::os).length ≤ 2299
    · rw [number,ite_eq_left (small _ (n := n) hs)]
      exact Nat.zero_le _
    rw [List.length_cons] at hs
    rw [number,List.length_cons]
    have hstep : number n os + 1 ≤ os.length + 1 - 2299 := by omega
    split
    · exact Nat.zero_le _
    split
    · exact (Nat.le_succ _).trans hstep
    exact hstep

theorem nonnegative (h : ∀ l a, 0 ≤ z l a) : 0 ≤ outstanding z n os := by
  induction os with
  | nil => exact le_rfl
  | cons o os ih =>
    rw [outstanding]
    split
    · exact le_rfl
    split
    · exact ih
    exact add_nonneg ih (h _ _)

theorem monotone {w : Price} (h : ∀ l a, z l a ≤ w l a) :
    outstanding z n os ≤ outstanding w n os := by
  induction os with
  | nil => exact le_rfl
  | cons o os ih =>
    rw [outstanding,outstanding]
    split
    · exact le_rfl
    split
    · exact ih
    exact add_le_add ih (h _ _)

theorem empty (h : number n os = 0) : outstanding z n os = 0 := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [number] at h
    rw [outstanding]
    split at h <;> rename_i h₁
    · rw [ite_eq_left h₁]
    rw [ite_eq_right h₁]
    split at h
    next h₂ => rw [ite_eq_left h₂,ih h]
    omega

theorem each {b : ℝ} (h : ∀ l a, openGate n (a::l) → z l a ≤ b) :
    outstanding z n os ≤ number n os * b := by
  induction os with
  | nil => simp only [outstanding,number,Nat.cast_zero,zero_mul,le_refl]
  | cons o os ih =>
    rw [outstanding,number]
    split
    · rw [Nat.cast_zero,zero_mul]
    next hc =>
      split
      · exact ih
      next hk =>
        rw [Nat.cast_succ,add_mul,one_mul]
        exact add_le_add ih (h os o ⟨hc,hk⟩)
end Circuit.Sieve
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
