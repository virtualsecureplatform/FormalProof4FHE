import FormalProof4FHE.LWE.GSWOneCircularSides

/-! # A two-variable central difference with a single missing center -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Sides
open Interaction Extrapolate

section Algebra

variable (r : ℕ)

noncomputable def line (f : ℕ → ℝ) :=
  (∑ i ∈ Finset.range (2*r+1), Extrapolate.weight r i * f i) / (Nat.centralBinom r : ℝ)

theorem line_congr {f g : ℕ → ℝ} (he : ∀ i ≤ 2*r, f i = g i) : line r f = line r g := by
  unfold line
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [he i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem line_mul (u : ℝ) (f : ℕ → ℝ) :
    line r (fun i ↦ u * f i) = u * line r f := by
  unfold line
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem line_sub (f g : ℕ → ℝ) :
    line r (fun i ↦ f i - g i) = line r f - line r g := by
  simp only [line, mul_sub, Finset.sum_sub_distrib, sub_div]

theorem center (x : ℝ) :
    line r (fun i ↦ if i = r then x else 0) = (-1:ℝ)^r * x := by
  have hc : (Nat.centralBinom r : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero r
  have hr : r ∈ Finset.range (2*r+1) := Finset.mem_range.mpr (by omega)
  simp only [line, mul_ite, mul_zero, Finset.sum_ite_eq', hr, ite_true]
  have hw : Extrapolate.weight r r = (-1:ℝ)^r * (Nat.centralBinom r : ℝ) := by
    simp [Extrapolate.weight, Nat.centralBinom, show 2*r-r=r by omega]
  rw [hw]
  field_simp

theorem hole (x : ℝ) :
    line r (fun i ↦ line r (fun j ↦ if i = r ∧ j = r then x else 0)) = x := by
  have he (i : ℕ) :
      line r (fun j ↦ if i = r ∧ j = r then x else 0) =
        if i = r then (-1:ℝ)^r*x else 0 := by
    by_cases hi : i = r
    · simp only [hi, true_and, ite_true, center]
    · simp [hi, line]
  simp_rw [he]
  rw [center, ← mul_assoc, ← mul_pow]
  simp

variable {α : Type} (S U : ProbComp α)

def runLine (T : ℕ → α → ProbComp Bool) := sample r T (fun _ ↦ pure false)

def factor := 2 * (2*r+1)

theorem line_delta (T : ℕ → α → ProbComp Bool) :
    (factor r : ℝ) * delta S U (runLine r T) = line r (fun i ↦ delta S U (T i)) := by
  have hz : delta S U (fun _ ↦ pure false) = 0 := by simp [delta, score]
  rw [runLine, delta_sample]
  simp only [hz, sub_zero, factor, Nat.cast_mul, Nat.cast_ofNat, line]
  field_simp

def runGrid (T : ℕ → ℕ → α → ProbComp Bool) :=
  runLine r fun i ↦ runLine r (T i)

theorem grid_delta (T : ℕ → ℕ → α → ProbComp Bool) (G : ℕ → ℕ → ℝ)
    (ht : ∀ i ≤ 2*r, ∀ j ≤ 2*r, delta S U (T i j) =
      G i j - if i = r ∧ j = r then G r r else 0) :
    (factor r : ℝ)^2 * delta S U (runGrid r T) =
      line r (fun i ↦ line r (G i)) - G r r := by
  rw [runGrid, sq, mul_assoc, line_delta, ← line_mul, ← hole r (G r r), ← line_sub]
  refine line_congr r fun i hi ↦ ?_
  rw [line_delta, ← line_sub]
  exact line_congr r fun j hj ↦ ht i hi j hj

end Algebra

variable {q d : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)
  (m r : ℕ)

local notation "N" => d.choose 2
local notation "Input" => BatchTranscript (ZMod q) m (d.choose 2)
local notation "X" => LearningWithErrors.distr (binary m (d.choose 2) χ)
local notation "Y" => LearningWithErrors.uniformDistr (binary m (d.choose 2) χ)

noncomputable def layers (G : Groups d → Groups d → ℝ) (i j : ℕ) :=
  mean (fun S ↦ mean (G S) (node m r j)) (node m r i)

def trial (i j : ℕ) : Input → ProbComp Bool :=
  if i = r ∧ j = r then fun _ ↦ pure false
  else if hi : node m r i ≤ d then
    if hj : node m r j ≤ d then
      uniformTest (fun S ↦ uniformTest (test a K m S) _ hj) _ hi
    else fun _ ↦ pure false
  else fun _ ↦ pure false

def reduction := runGrid r (trial a K m r)

theorem uniform_delta {α : Type} (T : Groups d → α → ProbComp Bool)
    (j : ℕ) (hj : j ≤ d) (A B : ProbComp α) :
    delta A B (uniformTest T j hj) = mean (fun S ↦ delta A B (T S)) j := by
  have hz : delta A B (fun _ ↦ pure false) = 0 := by simp [delta, score]
  simpa only [hz, sub_zero] using uniformTest_eq T j hj A B (fun _ ↦ pure false)

theorem trial_delta (hn : m*r^2 ≤ d) (i : ℕ) (hi : i ≤ 2*r) (j : ℕ) (hj : j ≤ 2*r) :
    let G := layers m r (gap a χ K)
    delta X Y (trial a K m r i j) = G i j - if i = r ∧ j = r then G r r else 0 := by
  dsimp only
  by_cases he : i = r ∧ j = r
  · obtain ⟨rfl,rfl⟩ := he
    simp [trial, delta, score]
  have ok (v : ℕ) (hv : v ≤ 2*r) : node m r v ≤ d := by
    by_cases h : v = r
    · simp [h, node_center]
    exact (node_range hv h).2.trans hn
  rw [trial, ite_eq_right he, dite_eq_left (ok i hi), dite_eq_left (ok j hj),
    ite_eq_right he, sub_zero, uniform_delta, layers]
  unfold mean
  refine congrArg (fun x : ℝ ↦ x / _) ?_
  refine Finset.sum_congr rfl fun S hs ↦ ?_
  dsimp only
  rw [uniform_delta, mean]
  refine congrArg (fun x : ℝ ↦ x / _) ?_
  refine Finset.sum_congr rfl fun T ht ↦ ?_
  apply test_delta
  rw [(Finset.mem_powersetCard.mp hs).2, (Finset.mem_powersetCard.mp ht).2]
  by_cases h : i = r
  · exact .inr (node_range hj (fun h' ↦ he ⟨h,h'⟩)).1
  exact .inl (node_range hi h).1

noncomputable def residual (G : Groups d → Groups d → ℝ) :=
  line r fun i ↦ line r (layers m r G i)

theorem identity (hn : m*r^2 ≤ d) :
    (factor r : ℝ)^2 * delta X Y (reduction a K m r) =
      residual m r (gap a χ K) - Color.value a χ K Finset.univ := by
  rw [reduction, grid_delta r X Y _ _ (trial_delta a χ K m r hn)]
  simp [residual, layers, mean, node_center, layer, gap, kept]

theorem comparison (hn : m*r^2 ≤ d) :
    |(Triangle.source a χ d >>= K).boolDistAdvantage
        (($ᵗ BatchTranscript (ZMod q) d N) >>= K) - abs (residual m r (gap a χ K))| ≤
      (factor r : ℝ)^2 *
        LearningWithErrors.realAdvantage (binary m N χ) (reduction a K m r) := by
  rw [← Color.clean, advantage_eq_boolDistAdvantage]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [abs_sub_comm, ← identity a χ K m r hn, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact le_rfl

end FormalProof4FHE.LWE.GSWOneCircular.Sides
