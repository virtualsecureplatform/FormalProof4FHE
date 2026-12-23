module
public import FormalProof4FHE.TFHE.PBSOccupancyForget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Occupancy
open Double Triple.Dormant Hybrid
/-! A reference-weighted coincidence bound without a current failure test. -/

section
variable {D : Type} [Fintype D] (a b : D → ℝ) (c : ℝ) (m : D → Prop)

/-- The reference-weighted collision count, with no current failure predicate.
Absolute continuity is proved independently of this definition. -/
def collisions := ∑ i, a i ^ 2 / b i

theorem single_charge {u v : ℝ} (hv : 0 ≤ v)
    (he : v = 0 → u = 0) (hc : 0 < c) :
    max (u - c * v) 0 ≤ u^2 / v / (4*c) := by
  rcases hv.eq_or_lt with h | h
  · rw [←h,he h.symm]
    simp
  refine max_le ?_ (by positivity)
  rw [le_div_iff₀ (by positivity),le_div_iff₀ h]
  nlinarith [sq_nonneg (u - 2*c*v)]

theorem quadratic (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, b i = 0 → a i = 0) (hc : 0 < c) :
    discrepancy a b c m ≤ collisions a b / (4*c) := by
  rw [collisions,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (single_charge c (hb i) (h i) hc)
  exact mul_le_of_le_one_right (le_max_right _ _)
    ((monoFlag (b := True) (fun _ => trivial)).trans_eq (flag_true trivial))

theorem collision_value :
    collisions a b = ∑ i, a i * (a i / b i) := by
  simp only [collisions,sq,mul_div_assoc]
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

omit [Fintype D] in
theorem prob_nonneg {I : Type} [Fintype I] (s : Hybrid.Base n → I → Prop)
    (y : Hybrid.Base n → I → Frame) (i : D) :
    0 ≤ prob rows g s y i :=
  (mean_zero rows n).ge.trans (Hybrid.mean_le rows fun _ => nonneg _ _ _)

omit [Fintype D] in
theorem continuous (hd : 42 ≤ d) (i : D) (h : β i = 0) :
    α i = 0 := by
  have hl := domination t d bits rows os o g hd i
  rw [h,mul_zero] at hl
  exact le_antisymm hl (prob_nonneg rows g _ _ _)

def score := collisions α β

theorem score_ge :
    0 ≤ score t d bits rows os o g :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (prob_nonneg rows g _ _ _)

theorem pool_score (hd : 42 ≤ d) (hc : 0 < c) :
    pool t d bits rows os o g c m ≤ score t d bits rows os o g / (4*c) :=
  quadratic α β c m (prob_nonneg rows g _ _) (continuous t d bits rows os o g hd) hc

theorem multiplier_ge : 1 ≤ multiplier os o := by
  unfold multiplier Hybrid.factor
  split_ifs <;>norm_num

theorem scale_pos : 0 < scale os o p q r :=
  mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (multiplier_ge os o))

/-- A primitive counting criterion. The score has no predicate on
the error at the gate being assessed. -/
theorem score_bound (hd : 42 ≤ d)
    (hs : score t d bits rows os o g ≤ 4 * scale os o p q r * (1/2^r)) :
    pool t d bits rows os o g (scale os o p q r) m ≤ 1/2^r := by
  refine (pool_score t d bits rows os o g _ m hd (scale_pos os o p q r)).trans ?_
  rw [div_le_iff₀ (mul_pos (by norm_num) (scale_pos os o p q r)),mul_comm (1 / _)]
  exact hs
end

section
variable {I D : Type} [Fintype I] [Fintype D]

theorem weight_eq (s : I → Prop) (f : I → D) (w : D → ℝ) :
    (∑ z, mass s f z * w z) = 𝔼 i, flag (s i) * w (f i) := by
  simp only [mass,Finset.expect_mul,←Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp only [and_true]
  · intro z _ h
    rw [flag_false (fun h' => h h'.2.symm),zero_mul]
  simp

variable {n : ℕ} (rows : RowLaws stock)
variable (s : Hybrid.Base n → I → Prop) (y : Hybrid.Base n → I → Merge.Frame)
variable (g : Hybrid.Base n → Merge.Frame → D)

theorem expectation (w : D → ℝ) :
    (∑ i, prob rows g s y i * w i) =
      Hybrid.mean rows fun x => 𝔼 a, flag (s x a) * w (g x (y x a)) := by
  have he (x : Hybrid.Base n) := weight_eq (s x) (g x ∘ y x) w
  simp only [Function.comp_apply] at he
  simp only [←he,prob,Hybrid.mean,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem two_draws (b : D → ℝ) :
    collisions (prob rows g s y) b =
      Hybrid.mean rows fun x => 𝔼 a, flag (s x a) *
        ((Hybrid.mean rows fun x' => 𝔼 a',
          flag (s x' a' ∧ g x' (y x' a') = g x (y x a))) / b (g x (y x a))) := by
  rw [collision_value,expectation]
  rfl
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
variable (p q r : ℕ)

variable {D : Type} [Fintype D] (g : Hybrid.Base n → Frame → D) (c : ℝ)
variable (m h : D → Prop)

local notation "α" => realMass t d bits rows os o g
local notation "β" => refMass t d bits rows os o g

local notation "A" => Tilt.failure bits t d os
local notation "B" => Tilt.failure bits t d (o::os)
local notation "𝒸" => scale os o p q r

theorem pool_step (H : Hybrid.Budget d p q) (hr : r ≤ p)
    (hg : sufficientTag t d bits os o g m) :
    (P).real (Set.ofPred A) + pool t d bits rows os o g 𝒸 m ≤ (P).real (Set.ofPred B) ∧
      (P).real (Set.ofPred B) ≤
        (P).real (Set.ofPred A) + pool t d bits rows os o g 𝒸 m + 1/2^r := by
  have h := increment t d bits rows os o H.low
  refine ⟨(add_le_add le_rfl ((pool_le t d bits rows os o g 𝒸 m hg).trans
    (slice_le t d bits rows os o _ (scale_nonneg os o p q r)))).trans h.1,h.2.trans ?_⟩
  refine (add_le_add (add_le_add le_rfl
    (payment t d bits rows os o g 𝒸 m hg)) le_rfl).trans ?_
  rw [←add_assoc,add_assoc _ (_ * _),add_comm _ Hybrid.initial]
  exact add_le_add le_rfl (scaled t d bits rows os o p q r H hr)

theorem score_step (H : Hybrid.Budget d p q) (hr : r ≤ p)
    (hg : sufficientTag t d bits os o g m)
    (hs : score t d bits rows os o g ≤ 4 * 𝒸 * (1/2^r)) :
    (P).real (Set.ofPred B) ≤ (P).real (Set.ofPred A) + (1/2^r + 1/2^r) := by
  refine (pool_step t d bits rows os o p q r g m H hr hg).2.trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (add_le_add (score_bound t d bits rows os o p q r g m H.low hs) le_rfl)
end
end Circuit.Occupancy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
