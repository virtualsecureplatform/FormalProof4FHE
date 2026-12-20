module
public import FormalProof4FHE.TFHE.PBSOccupancySupport
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Occupancy
open Double Triple.Dormant Hybrid
/-! Combining draws that have the same label. -/

section
variable {D : Type} [Fintype D] (a b : D → ℝ) (c : ℝ) (m h : D → Prop)

def valueOf := ∑ i, (a i - c * b i) * flag (h i)

def discrepancy := ∑ i, max (a i - c * b i) 0 * flag (m i)

def choose (i : D) := m i ∧ 0 < a i - c * b i

omit [Fintype D] in
theorem admissible (i : D) (hi : choose a b c m i) : m i := hi.1

theorem attained : discrepancy a b c m = valueOf a b c (choose a b c m) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : 0 < a i - c * b i
  · simp only [max_eq_left hi.le,choose,hi,and_true]
  rw [max_eq_right (le_of_not_gt hi),zero_mul,flag_false fun hx => hi hx.2,mul_zero]

theorem variational (hp : ∀ i, h i → m i) :
    valueOf a b c h ≤ discrepancy a b c m :=
  Finset.sum_le_sum fun i _ => mul_le_mul (le_max_left _ _) (monoFlag (hp i))
    (flag_nonneg _) (le_max_right _ _)

theorem split_value :
    valueOf a b c h = (∑ i, a i * flag (h i)) - c * ∑ i, b i * flag (h i) := by
  simp only [valueOf,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

theorem selector {I J : Type} [Fintype I] [Fintype J] (s : I → Prop)
    (f : I → D) (u : J → Prop) (g : J → D) (hp : ∀ i, h i → m i) :
    risk s f h - c * risk u g h ≤ extra s f u g c m := by
  rw [separate,separate,←split_value]
  exact variational _ _ _ _ _ hp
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

variable {D : Type} [Fintype D] (g : Hybrid.Base n → Frame → D) (c : ℝ)
variable (m h : D → Prop)

def prob {I : Type} [Fintype I] (s : Hybrid.Base n → I → Prop)
    (y : Hybrid.Base n → I → Frame) (i : D) :=
  Hybrid.mean rows fun x => mass (s x) (g x ∘ y x) i

def realMass := prob rows g (admit t d bits os o) (current t bits os o)
def refMass := prob rows g (screen t d bits os o) (report t bits os o)

omit [Fintype D] in
theorem domination (hd : 42 ≤ d) (i : D) :
    realMass t d bits rows os o g i ≤ full os o * refMass t d bits rows os o g i := by
  rw [realMass,refMass,prob,prob,←Hybrid.mean_mul]
  exact Hybrid.mean_le rows fun x => absolute t d bits os o x hd (g x) i

theorem probabilities {I : Type} [Fintype I] (s : Hybrid.Base n → I → Prop)
    (y : Hybrid.Base n → I → Frame) :
    (∑ i, prob rows g s y i * flag (h i)) =
      Hybrid.mean rows (fun x => risk (s x) (y x) (h ∘ g x)) := by
  have he (x : Hybrid.Base n) : risk (s x) (y x) (h ∘ g x) =
      ∑ i, mass (s x) (g x ∘ y x) i * flag (h i) := separate (s x) (g x ∘ y x) h
  simp only [prob,Hybrid.mean,he,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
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

variable {D : Type} [Fintype D] (g : Hybrid.Base n → Frame → D) (c : ℝ)
variable (m h : D → Prop)

local notation "α" => realMass t d bits rows os o g
local notation "β" => refMass t d bits rows os o g

def sufficientTag :=
  ∀ (x : Hybrid.Base n) u, m (g x u) ↔ miss t d bits os o x u

theorem mean_sub (a b : Hybrid.Base n → ℝ) :
    Hybrid.mean rows (fun x => a x - b x) = Hybrid.mean rows a - Hybrid.mean rows b := by
  simp only [Hybrid.mean,mul_sub,Finset.sum_sub_distrib]

theorem evaluate :
    valueOf α β c h =
      Hybrid.mean rows (fun x => risk (admit t d bits os o x) (current t bits os o x) (h ∘ g x)) -
      c * Hybrid.mean rows (fun x => risk (screen t d bits os o x)
        (report t bits os o x) (h ∘ g x)) := by
  rw [split_value,realMass,refMass,probabilities,probabilities]

theorem data_processing (hg : sufficientTag t d bits os o g m) :
    discrepancy α β c m ≤ slice t d bits rows os o c := by
  rw [attained,evaluate,← Hybrid.mean_mul,← mean_sub]
  refine Hybrid.mean_le rows fun x => selector c (miss t d bits os o x) _ _ _ _ _ ?_
  exact fun u hu => (hg x u).mp hu.1

theorem payment (hg : sufficientTag t d bits os o g m) :
    target t d bits rows os o ≤ discrepancy α β c m + c * benchmark t d bits rows os o := by
  have he (x : Hybrid.Base n) : m ∘ g x = miss t d bits os o x :=
    funext fun u => propext (hg x u)
  have hv := variational α β c m m (fun _ h' => h')
  rw [evaluate] at hv
  simp only [he] at hv
  exact sub_le_iff_le_add.mp hv
end
end Circuit.Occupancy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
