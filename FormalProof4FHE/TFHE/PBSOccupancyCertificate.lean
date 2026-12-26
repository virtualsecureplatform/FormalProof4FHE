module
public import FormalProof4FHE.TFHE.PBSOccupancyCollision
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Occupancy
open Double Triple.Dormant Hybrid
/-! From local charges to a bound on all outputs of a NAND program. -/

section
open Merge (Frame)
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (x : Hybrid.Base n)
local notation "V" => logic (Hybrid.source bits) os
local notation "P" => stockLaw rows (n+1)

local notation "S" => admit t d bits os o x
local notation "T" => screen t d bits os o x
local notation "Y" => current t bits os o x
local notation "Z" => report t bits os o x
local notation "M" => miss t d bits os o x

local notation "A" => Tilt.failure bits t d os
local notation "B" => Tilt.failure bits t d (o::os)
variable (p q r : ℕ)

/-- Phase-level surplus, with all primitive draws pooled. -/
def phaseDebt :=
  pool t d bits rows os o (phaseWord t) (scale os o p q r) (incorrect d bits os o)

/-- A cost using only the reference-weighted collision count of the
rotation data. Current output errors do not enter this quantity. -/
def expense := score t d bits rows os o rotation / (4 * scale os o p q r)

theorem phase_pos : 0 ≤ phaseDebt t d bits rows os o p q r :=
  pool_nonneg _ _ _ _ _ _ _ _ _

theorem phase_expense (hd : 42 ≤ d) :
    phaseDebt t d bits rows os o p q r ≤ expense t d bits rows os o p q r :=
  (phase_rotation t d bits rows os o _).trans
    (pool_score t d bits rows os o rotation _ _ hd (scale_pos os o p q r))

theorem phase_le :
    phaseDebt t d bits rows os o p q r ≤ debt t d bits rows os o p q r :=
  pool_le _ _ _ _ _ _ _ _ _ (phase_tag t d bits os o)

theorem phase_free (hd : 42 ≤ d) (hl : os.length ≤ o.1) (hr : os.length ≤ o.2) :
    phaseDebt t d bits rows os o p q r = 0 := by
  refine le_antisymm ((phase_le t d bits rows os o p q r).trans ?_)
    (phase_pos t d bits rows os o p q r)
  refine le_of_eq (slice_zero t d bits rows os o _ fun x u _ =>
    (primary t d bits os o x hd hl hr u).trans ?_)
  have hs : 1 ≤ scale os o p q r :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (multiplier_ge os o)
  exact le_mul_of_one_le_left (nonneg _ _ _) hs

theorem phase_step (H : Hybrid.Budget d p q) (hr : r ≤ p) :
    (P).real (Set.ofPred A) + phaseDebt t d bits rows os o p q r ≤ (P).real (Set.ofPred B) ∧
      (P).real (Set.ofPred B) ≤
        (P).real (Set.ofPred A) + phaseDebt t d bits rows os o p q r + 1/2^r :=
  pool_step t d bits rows os o p q r _ _ H hr (phase_tag t d bits os o)
end

section
open Merge (Frame)
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (x : Hybrid.Base n)
local notation "V" => logic (Hybrid.source bits) os
local notation "P" => stockLaw rows (n+1)

variable (p q r : ℕ)
local notation "J" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))

variable (a b : List Op → Op → ℝ)

theorem addUp_mono (h : ∀ l u, a l u ≤ b l u) :
    addUp a os ≤ addUp b os := by
  induction os with
  | nil => exact le_rfl
  | cons o os ih => rw [addUp,addUp];exact add_le_add ih (h _ _)

def phaseBill := addUp (fun l u => phaseDebt t d bits rows l u p q r) os

def collisionBill := addUp (fun l u => expense t d bits rows l u p q r) os

theorem bills (hd : 42 ≤ d) :
    phaseBill t d bits rows os p q r ≤ collisionBill t d bits rows os p q r :=
  addUp_mono os _ _ fun l u => phase_expense t d bits rows l u p q r hd

theorem phase_total : phaseBill t d bits rows os p q r ≤ total t d bits rows p q r os := by
  rw [total_eq]
  exact addUp_mono os _ _ fun l u => phase_le t d bits rows l u p q r

theorem phase_interval (H : Hybrid.Budget d p q) (hr : r ≤ p) :
    phaseBill t d bits rows os p q r ≤ (J) os ∧
    (J) os ≤ phaseBill t d bits rows os p q r + os.length * (1/2^r) :=
  telescope t d bits rows os r _ fun l u => phase_step t d bits rows l u p q r H hr

theorem collision_bound (H : Hybrid.Budget d p q) (hr : r ≤ p) :
    (J) os ≤ collisionBill t d bits rows os p q r + os.length * (1/2^r) :=
  (phase_interval t d bits rows os p q r H hr).2.trans
    (add_le_add (bills t d bits rows os p q r H.low) le_rfl)
end

section
open Merge (Frame)
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (x : Hybrid.Base n)
local notation "V" => logic (Hybrid.source bits) os
local notation "P" => stockLaw rows (n+1)

local notation "S" => admit t d bits os o x
local notation "T" => screen t d bits os o x
local notation "Y" => current t bits os o x
local notation "Z" => report t bits os o x
local notation "M" => miss t d bits os o x

local notation "A" => Tilt.failure bits t d os
local notation "B" => Tilt.failure bits t d (o::os)
variable (p q r : ℕ)

def allowance := 4 * scale os o p q 41 * (1/2^41)

theorem allowance_eq (he : 80 ≤ exponent os o p q) :
    allowance os o p q = multiplier os o * 2^(exponent os o p q-80) := by
  rw [allowance,scale,show exponent os o p q-41 = exponent os o p q-80+39 by omega,pow_add]
  ring

theorem allowance_pair (h : computed os o ∧ o.1 ≠ o.2) (hp : 80 ≤ p) :
    allowance os o p q = (2786:ℝ)^2 * 2^(p-80) := by
  have he : exponent os o p q = p := ite_eq_left h
  rw [allowance_eq os o p q (he.symm ▸ hp),he,multiplier,ite_eq_right h.2,ite_eq_left h.1]
  rfl

theorem allowance_one (h : ¬(computed os o ∧ o.1 ≠ o.2)) (hq : 80 ≤ q) :
    allowance os o p q = (2786:ℝ) * 2^(q-80) := by
  have he : exponent os o p q = q := ite_eq_right h
  rw [allowance_eq os o p q (he.symm ▸ hq),he,multiplier]
  split
  · rfl
  next hx =>
    rw [ite_eq_right (fun ha => h ⟨ha,hx⟩)]
    rfl

theorem from_score (H : Hybrid.Budget d p q) (hp : 41 ≤ p)
    (hs : score t d bits rows os o rotation ≤ allowance os o p q) :
    (P).real (Set.ofPred B) ≤ (P).real (Set.ofPred A) + 1/2^40 := by
  have h := score_step t d bits rows os o p q 41 _ _ H hp (rotation_tag t d bits os o) hs
  rw [show (1:ℝ)/2^41 + 1/2^41 = 1/2^40 by norm_num] at h
  exact h
end

section
open Merge (Frame)
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (x : Hybrid.Base n)
local notation "V" => logic (Hybrid.source bits) os
local notation "P" => stockLaw rows (n+1)

variable (p q r : ℕ)
local notation "J" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))

theorem phase_sufficient (H : Hybrid.Budget d p q) (hr : r ≤ p)
    (h : phaseBill t d bits rows os p q r ≤ os.length * (1/2^40 - 1/2^r)) :
    (J) os ≤ os.length * (1/2^40) := by
  rw [mul_sub] at h
  exact (phase_interval t d bits rows os p q r H hr).2.trans (le_sub_iff_add_le.mp h)

theorem collision_sufficient (H : Hybrid.Budget d p q) (hp : 41 ≤ p)
    (h : collisionBill t d bits rows os p q 41 ≤ os.length * (1/2^41)) :
    (J) os ≤ os.length * (1/2^40) := by
  refine (collision_bound t d bits rows os p q 41 H hp).trans ?_
  refine (add_le_add h le_rfl).trans ?_
  rw [←mul_add,show (1:ℝ)/2^41 + 1/2^41 = 1/2^40 by norm_num]

theorem stock42 (h : collisionBill t 42 bits rows os 190 193 41 ≤ os.length * (1/2^41)) :
    (P).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤ os.length * (1/2^40) :=
  collision_sufficient t 42 bits rows os 190 193 Hybrid.budget42 (by decide) h

theorem stock44 (h : collisionBill t 44 bits rows os 184 195 41 ≤ os.length * (1/2^41)) :
    (P).real (Set.ofPred (Tilt.failure bits t 44 os)) ≤ os.length * (1/2^40) :=
  collision_sufficient t 44 bits rows os 184 195 Hybrid.budget44 (by decide) h

theorem stock48 (h : collisionBill t 48 bits rows os 148 159 41 ≤ os.length * (1/2^41)) :
    (P).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤ os.length * (1/2^40) :=
  collision_sufficient t 48 bits rows os 148 159 Hybrid.budget48 (by decide) h
end
end Circuit.Occupancy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
