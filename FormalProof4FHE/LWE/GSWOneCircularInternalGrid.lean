import FormalProof4FHE.LWE.GSWOneCircularInternal

/-! # A single binary LWE reduction for two block families -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal
open Interaction Extrapolate Sides

variable {q d b m : ℕ} [NeZero q] (P Q : Blocks d b m)
  (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool) (r : ℕ)

local notation "X" => LearningWithErrors.distr (binary m (d.choose 2) χ)
local notation "Y" => LearningWithErrors.uniformDistr (binary m (d.choose 2) χ)
local notation "Input" => BatchTranscript (ZMod q) m (d.choose 2)

def trial (i j : ℕ) : Input → ProbComp Bool :=
  if i = r ∧ j = r then fun _ ↦ pure false
  else if hi : node 1 r i ≤ b then
    if hj : node 1 r j ≤ b then
      uniformTest (fun S ↦ uniformTest (test P Q a K S) _ hj) _ hi
    else fun _ ↦ pure false
  else fun _ ↦ pure false

def reduction := runGrid r (trial P Q a K r)

theorem trial_delta (hn : 1*r^2 ≤ b) (i : ℕ) (hi : i ≤ 2*r) (j : ℕ) (hj : j ≤ 2*r) :
    let G := layers 1 r (profile P Q a χ K)
    delta X Y (trial P Q a K r i j) = G i j - if i = r ∧ j = r then G r r else 0 := by
  dsimp only
  by_cases he : i = r ∧ j = r
  · obtain ⟨rfl,rfl⟩ := he
    simp [trial, delta, score]
  have ok (v : ℕ) (hv : v ≤ 2*r) : node 1 r v ≤ b := by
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
  apply Internal.test_delta
  simp only [← Finset.card_pos]
  rw [(Finset.mem_powersetCard.mp hs).2, (Finset.mem_powersetCard.mp ht).2]
  by_cases h : i = r
  · exact .inr (node_range hj (fun h' ↦ he ⟨h,h'⟩)).1
  exact .inl (node_range hi h).1

theorem identity (hn : 1*r^2 ≤ b) :
    (factor r : ℝ)^2 * delta X Y (reduction P Q a K r) =
      residual 1 r (profile P Q a χ K) - Color.value a χ K Finset.univ := by
  rw [reduction, grid_delta r X Y _ _ (trial_delta P Q a χ K r hn)]
  simp [Sides.residual, layers, mean, node_center, layer, profile, retain]

theorem comparison (hn : 1*r^2 ≤ b) :
    |(Triangle.source a χ d >>= K).boolDistAdvantage
        (($ᵗ BatchTranscript (ZMod q) d (d.choose 2)) >>= K) - abs (residual 1 r (profile P Q a χ K))| ≤
      (factor r : ℝ)^2 *
        LearningWithErrors.realAdvantage (binary m (d.choose 2) χ) (reduction P Q a K r) := by
  rw [← Color.clean, advantage_eq_boolDistAdvantage]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [abs_sub_comm, ← identity P Q a χ K r hn, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact le_rfl

theorem survivors (hn : 1*r^2 ≤ b) :
    residual 1 r (profile P Q a χ K) =
      ∑ A ∈ Finset.univ.filter (fun A : Groups (d.choose 2) ↦
        r ≤ (touches P A).card ∧ r ≤ (touches Q A).card),
        coeff (Color.value a χ K) A * Sides.multiplier 1 r (touches Q A) *
          Sides.multiplier 1 r (touches P A) := by
  refine general_survivors 1 r _ (coeff (Color.value a χ K)) (touches P) (touches Q) ?_ hn
  intro S T
  rw [profile, Interaction.expand (Color.value a χ K) (retain P Q S T)]
  simp only [Internal.separate, mul_assoc]

end FormalProof4FHE.LWE.GSWOneCircular.Internal
