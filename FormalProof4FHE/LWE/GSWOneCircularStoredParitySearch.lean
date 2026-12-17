import FormalProof4FHE.LWE.GSWOneCircularStoredParityKey

/-! # A sufficient one-wayness bound on a single original key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity
open GSWSelfKey Prediction BoundedMoment GSWStoredSecurityView GSWSampling GSWMixedStoredView

variable {q n : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
  (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "K" => liftObserver g n p D
local notation "Key" => keygen (n := n) (p := p) g χ

def solver (depth : ℕ) (X : StoredView g n p) :=
  Span.recover depth (predict a g p D X) Query.basis

noncomputable def chance (depth : ℕ) :=
  expectation Key (fun x ↦ (Pr[= x.2 | solver a g p D depth x.1]).toReal)

theorem search_bound (depth : ℕ) :
    |signedBias a χ g p D|^2 ≤ n / (2:ℝ)^depth + (4 * 2^depth : ℝ) * chance a χ g p D depth := by
  rw [signedBias, sq_abs]
  refine (Query.jensen _ _).trans ?_
  unfold chance
  rw [← expectation_const_mul, ← expectation_const Key ((n : ℝ) / 2^depth),
    ← expectation_add]
  exact Span.mono_E _ fun x ↦ Span.recovery_bound depth (predict a g p D x.1) (Query.form x.2)
    Query.basis x.2 (Query.form_basis x.2)

variable (R rounds : ℕ)
local notation "W" => UniformInterval.sample q R rounds

theorem comparison {r : ℕ} (hq : q = 2^r) (hd : n < 2^a) :
    |advantage g n p W D - (n+1:ℝ) * abs (signedBias a W g p D)| ≤
      Reduction.loss M R rounds (2^a) +
        LearningWithErrors.realAdvantage (binary n M W) K := by
  rw [← zero_advantage, ← abs_of_pos (show 0 < (n+1:ℝ) by positivity), ← abs_mul]
  unfold advantage ProbComp.boolDistAdvantage
  refine (abs_abs_sub_abs_le _ _).trans ?_
  have ht := identity a g p D R rounds hq hd
  rw [abs_sub_comm (Pr[= true | zero g n p W >>= D]).toReal]
  refine le_trans ?_ (add_le_add ht le_rfl)
  convert abs_add_le ((Pr[= true | real g n p W >>= D]).toReal -
    (Pr[= true | ideal g n p >>= D]).toReal - (n+1:ℝ) * signedBias a W g p D)
    ((Pr[= true | ideal g n p >>= D]).toReal - (Pr[= true | zero g n p W >>= D]).toReal)
    using 2
  ring

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity
