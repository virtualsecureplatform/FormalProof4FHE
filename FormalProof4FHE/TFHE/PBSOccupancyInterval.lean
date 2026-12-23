module
public import FormalProof4FHE.TFHE.PBSOccupancyFrame
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Occupancy
open Double Triple.Dormant Hybrid
/-! A two-sided bound for arbitrary fixed lists under a single shared key. -/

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

variable (c : ℝ)

/-- Unpaid failure mass, after counting each current frame for each fixed draw. -/
def slice :=
  Hybrid.mean rows fun x : Hybrid.Base n =>
    extra (admit t d bits os o x) (current t bits os o x) (screen t d bits os o x)
      (report t bits os o x) c (miss t d bits os o x)

/-- A stronger test that uses no information about the current output error. -/
def spill :=
  Hybrid.mean rows fun x : Hybrid.Base n =>
    overflow (admit t d bits os o x) (current t bits os o x) (screen t d bits os o x)
      (report t bits os o x) c

theorem mean_zero (l : ℕ) : Hybrid.mean rows (fun _ : Hybrid.Base l => 0) = 0 := by
  simp only [Hybrid.mean,mul_zero,Finset.sum_const_zero]

theorem slice_nonneg : 0 ≤ slice t d bits rows os o c :=
  (mean_zero rows n).ge.trans (Hybrid.mean_le rows fun _ => extra_nonneg _ _ _ _ _ _)

theorem slice_spill : slice t d bits rows os o c ≤ spill t d bits rows os o c :=
  Hybrid.mean_le rows fun _ => coarse _ _ _ _ _ _

theorem slice_le (hc : 0 ≤ c) :
    slice t d bits rows os o c ≤ target t d bits rows os o :=
  Hybrid.mean_le rows fun _ => lower _ _ _ _ c _ hc

theorem target_le :
    target t d bits rows os o ≤ slice t d bits rows os o c + c * benchmark t d bits rows os o := by
  rw [slice,benchmark,← Hybrid.mean_mul,← Hybrid.mean_add]
  exact Hybrid.mean_le rows fun _ => upper _ _ _ _ _ _

theorem slice_zero (h : ∀ x : Hybrid.Base n, ∀ u, miss t d bits os o x u →
    mass (admit t d bits os o x) (current t bits os o x) u ≤
      c * mass (screen t d bits os o x) (report t bits os o x) u) :
    slice t d bits rows os o c = 0 := by
  refine le_antisymm (le_trans ?_ (mean_zero rows n).le) (slice_nonneg t d bits rows os o c)
  refine Hybrid.mean_le rows fun x => ?_
  exact (absent _ _ _ _ c _ (h x)).le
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

def exponent := if computed os o ∧ o.1 ≠ o.2 then p else q

def scale := (2:ℝ)^(exponent os o p q - r) * multiplier os o

theorem scale_nonneg : 0 ≤ scale os o p q r :=
  mul_nonneg (by positivity) (multiplier_pos os o)

theorem amplify {a b m : ℝ} {j : ℕ} (hr : r ≤ j)
    (ha : 0 ≤ a) (hh : a + m * b ≤ 1/2^j) :
    a + ((2:ℝ)^(j-r) * m) * b ≤ 1 / 2^r := by
  have hc : (2:ℝ)^(j-r) * (1/2^j) = 1/2^r := by
    rw [mul_one_div,div_eq_div_iff (by positivity) (by positivity),← pow_add,
      Nat.sub_add_cancel hr,one_mul]
  rw [← hc,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left ha (one_le_pow₀ (by norm_num))) le_rfl

theorem scaled (H : Hybrid.Budget d p q) (hr : r ≤ p) :
    Hybrid.initial + scale os o p q r * benchmark t d bits rows os o ≤ 1/2^r := by
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (benchmark_le t d bits rows os o) (scale_nonneg os o p q r))) ?_
  have hj : r ≤ exponent os o p q := by unfold exponent;split; exact hr;exact hr.trans H.finer
  refine amplify r hj (by unfold Hybrid.initial;positivity) ?_
  have hh := H.enough t bits rows os o
  unfold exponent
  split
  next h => rw [ite_eq_left h] at hh;exact hh
  next h => rw [ite_eq_right h] at hh;exact hh

def debt := slice t d bits rows os o (scale os o p q r)

theorem accounting (H : Hybrid.Budget d p q) (hr : r ≤ p) :
    (P).real (Set.ofPred A) + debt t d bits rows os o p q r ≤ (P).real (Set.ofPred B) ∧
      (P).real (Set.ofPred B) ≤
        (P).real (Set.ofPred A) + debt t d bits rows os o p q r + 1/2^r := by
  have h := increment t d bits rows os o H.low
  refine ⟨(add_le_add le_rfl (slice_le t d bits rows os o _ (scale_nonneg os o p q r))).trans
    h.1,h.2.trans ?_⟩
  refine (add_le_add (add_le_add le_rfl
    (target_le t d bits rows os o (scale os o p q r))) le_rfl).trans ?_
  rw [←add_assoc,add_assoc _ (_ * _),add_comm _ Hybrid.initial]
  exact add_le_add le_rfl (scaled t d bits rows os o p q r H hr)

def total (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool)
    (rows : RowLaws stock) (p q r : ℕ) : List Op → ℝ
  | [] => 0
  | a::l => total t d bits rows p q r l + debt t d bits rows l a p q r

theorem nonnegative : 0 ≤ total t d bits rows p q r os := by
  induction os with
  | nil => exact le_rfl
  | cons o os ih => exact add_nonneg ih (slice_nonneg _ _ _ _ _ _ _)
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

def addUp (u : List Op → Op → ℝ) : List Op → ℝ
  | [] => 0
  | a::l => addUp u l + u l a

theorem telescope (u : List Op → Op → ℝ)
    (h : ∀ l a, (J) l + u l a ≤ (J) (a::l) ∧
      (J) (a::l) ≤ (J) l + u l a + 1/2^r) :
    addUp u os ≤ (J) os ∧ (J) os ≤ addUp u os + os.length * (1/2^r) := by
  induction os with
  | nil =>
    have he : Set.ofPred (Tilt.failure bits t d []) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_,hi,_⟩ => Nat.not_lt_zero _ hi
    simp only [addUp,he,measureReal_empty,List.length_nil,Nat.cast_zero,
      zero_mul,add_zero,le_refl,and_self]
  | cons o os ih =>
    obtain ⟨hl,hu⟩ := h os o
    rw [addUp,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine ⟨(add_le_add ih.1 le_rfl).trans hl,hu.trans ?_⟩
    refine (add_le_add (add_le_add ih.2 le_rfl) le_rfl).trans ?_
    exact le_of_eq (by ac_rfl)

theorem total_eq : total t d bits rows p q r os =
    addUp (fun l a => debt t d bits rows l a p q r) os := by
  induction os with
  | nil => rfl
  | cons o os ih => rw [total,addUp,ih]

/-- The loss between the two sides is at most one budget of 2^(-r) per instruction. -/
theorem interval (H : Hybrid.Budget d p q) (hr : r ≤ p) :
    total t d bits rows p q r os ≤ (J) os ∧
    (J) os ≤ total t d bits rows p q r os + os.length * (1/2^r) := by
  rw [total_eq]
  exact telescope t d bits rows os r _ fun l a => accounting t d bits rows l a p q r H hr

theorem sufficient (H : Hybrid.Budget d p q) (hr : r ≤ p)
    (hb : total t d bits rows p q r os ≤ os.length * (1/2^40 - 1/2^r)) :
    (J) os ≤ os.length * (1/2^40) := by
  rw [mul_sub] at hb
  exact (interval t d bits rows os p q r H hr).2.trans (le_sub_iff_add_le.mp hb)
end
end Circuit.Occupancy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
