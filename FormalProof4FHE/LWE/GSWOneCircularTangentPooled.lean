import FormalProof4FHE.LWE.GSWOneCircularTangentBlockFamily
import FormalProof4FHE.LWE.GSWOneCircularProject

/-! # One binary LWE bound for adaptive truncation beyond the sampled prefix -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Path.Block.Pooled
open Recycle Restriction Prediction GSWSelfKey Extrapolate GSWQuadraticPreimage

variable {q d h m t : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (hh : h ≤ d)
  (A : BatchTranscript (ZMod q) d m → ProbComp Bool) (a : ℕ)
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)
local notation "N" => d.choose 2
local notation "Raw" j:arg => BatchTranscript (ZMod q) h j
local notation "S" j:arg => LearningWithErrors.distr (binary h j χ)
local notation "U" j:arg => LearningWithErrors.uniformDistr (binary h j χ)
local notation "Z" => Prefix.padWith (Prefix.splitAt hh) (fun _ ↦ A)

def pool := draw ![Joint.run (fun x (_ : Raw (N+N)) ↦ square (S m) (U m) Z x),
  Joint.run (fun (_ : Raw m) y ↦ Block.test hh a K y)]

theorem positive :
    delta (S (N+N)) (U (N+N)) (Block.test hh a K) = Block.cost χ hh a K := by
  rw [Block.cost, advantage_eq_boolDistAdvantage]
  symm
  apply abs_of_nonneg
  change 0 ≤ delta (S (N+N)) (U (N+N)) (Block.test hh a K)
  rw [Block.test, Color.mix_delta]
  refine Finset.expect_nonneg fun j _ ↦ ?_
  rw [stage_power χ hh a K j.val (by omega)]
  exact div_nonneg (Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
    sq_nonneg _) (by positivity)

theorem pooled :
    4 * LearningWithErrors.realAdvantage (binary h (m+(N+N)) χ) (pool χ hh A a K) =
      (LearningWithErrors.realAdvantage (binary d m χ) A)^2 + 2 * Block.cost χ hh a K := by
  rw [← padded (Prefix.splitAt hh) χ A]
  have hn : 0 ≤ Block.cost χ hh a K := by
    rw [Block.cost, advantage_eq_boolDistAdvantage]
    exact abs_nonneg _
  simp only [advantage_eq_boolDistAdvantage]
  change 4 * |delta (S (m+(N+N))) (U (m+(N+N))) (pool χ hh A a K)| =
    |delta (S m) (U m) Z|^2 + 2 * Block.cost χ hh a K
  rw [pool, delta_draw, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Joint.left, Joint.right,
    square_delta, sq_abs, positive]
  rw [abs_of_nonneg (by positivity)]
  ring

variable (ht : h ≤ t)

def challenge := Project.test (Prefix.splitAt ht) (pool χ hh A a K)

noncomputable def cost :=
  LearningWithErrors.realAdvantage (binary t (m+(N+N)) χ) (challenge χ hh A a K ht)

theorem identity :
    4 * (2^(t-h) * cost χ hh A a K ht) =
      (LearningWithErrors.realAdvantage (binary d m χ) A)^2 + 2 * Block.cost χ hh a K := by
  rw [cost, challenge, ← Project.cost, pooled]

theorem bound (J : Bits d → Vec q d → Fin (d-h+1)) :
    (selected χ a K J)^2 + ((d-h+1 : ℕ) : ℝ) * 2 *
      (LearningWithErrors.realAdvantage (binary d m χ) A)^2 ≤
      ((d-h+1 : ℕ) : ℝ) * 2 * (4 * (2^(t-h) * cost χ hh A a K ht)) := by
  rw [identity]
  linarith only [adaptive χ hh a K J]

section Family
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {u v : ℕ → ℕ} (fit : ∀ k, u k ≤ dimension k) (liftDim : ∀ k, u k ≤ v k)
  (D : ∀ k, ViewObserver k)
  (J : ∀ k, Bits (dimension k) → Vec (modulus k) (dimension k) → Fin (dimension k-u k+1))

noncomputable def expense (k : ℕ) :=
  cost (narrow k) (fit k) (zeroReduction D k) (cutoff k)
    (High.observer Slot.full D k) (liftDim k)

theorem family_identity (k : ℕ) :
    4 * (2^(v k-u k) * expense fit liftDim D k) =
      (zeroCost D k)^2 + 2 * Block.expense fit D k :=
  identity (narrow k) (fit k) (zeroReduction D k) (cutoff k)
    (High.observer Slot.full D k) (liftDim k)

theorem circular_iff (c : ℕ) (hlen : ∀ k, v k-u k ≤ c * Nat.log 2 (k+1))
    (hc : negligible (fun k ↦ ENNReal.ofReal (expense fit liftDim D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |Block.residual D J k|) := by
  have hs : negligible (fun k ↦ ENNReal.ofReal
      ((zeroCost D k)^2 + 2 * Block.expense fit D k)) := by
    let P : Polynomial ℕ := 4 * (Polynomial.X+1)^c
    refine negligible_of_le ?_ (negligible_polynomial_mul hc P)
    intro k
    rw [← family_identity fit liftDim D k, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    have he : P.eval k = 4 * (k+1)^c := by simp [P]
    have hp : 2^(v k-u k) ≤ (k+1)^c := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 2) (hlen k)).trans ?_
      rw [Nat.mul_comm c, pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)) c
    rw [he]
    exact_mod_cast Nat.mul_le_mul_left 4 hp
  have hn (k : ℕ) : 0 ≤ Block.expense fit D k := by
    rw [Block.expense, Block.cost, advantage_eq_boolDistAdvantage]
    exact abs_nonneg _
  apply Block.circular_iff fit D J
  · apply Joint.decay
    refine negligible_of_le ?_ hs
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [hn k])
  refine negligible_of_le ?_ hs
  intro k
  exact ENNReal.ofReal_le_ofReal (by linarith [hn k, sq_nonneg (zeroCost D k)])

end Family
end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Path.Block.Pooled
