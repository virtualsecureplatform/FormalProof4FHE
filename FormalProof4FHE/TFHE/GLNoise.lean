module

public import Std

@[expose] public section

/-!
# Signed primary digits in GL double decomposition

Both overloads of TFHEpp's gl_detail::activeDecompose in include/gl/gl.hpp
use ckks_detail::activeBaseDecomposePolynomialRows in include/ckks/ckks.hpp.
After offset and masking, the digit is the extracted field minus half the
base. We average over a uniform field. This assumption needs separate
justification for actual inputs, especially a partially filled top row.
-/

namespace FormalProof4FHE.TFHE.GLNoise

/-- Sum over the first n possible field values. -/
def total (f : Rat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => total f n + f n

theorem first (a : Rat) (n : Nat) :
    total (fun x => x - a) n = n * ((n : Rat) - 1 - 2*a) / 2 := by
  induction n with
  | zero => rw [total]; grind
  | succ n ih => rw [total, ih]; grind

theorem second (a : Rat) (n : Nat) :
    total (fun x => (x - a)^2) n =
      n * (((n : Rat) - 1) * (2*n - 1 - 6*a) + 6*a^2) / 6 := by
  induction n with
  | zero => rw [total]; grind
  | succ n ih => rw [total, ih]; grind

def average (b : Nat) (f : Rat → Rat) : Rat := total f b / b

theorem mean (b : Nat) (hb : 0 < b) :
    average b (fun x => x - (b : Rat)/2) = -1/2 := by
  rw [average, first]
  have hn : (b : Rat) ≠ 0 := by cases b <;> grind
  grind

theorem secondMoment (b : Nat) (hb : 0 < b) :
    average b (fun x => (x - (b : Rat)/2)^2) = ((b : Rat)^2 + 2)/12 := by
  rw [average, second]
  have hn : (b : Rat) ≠ 0 := by cases b <;> grind
  grind

theorem digitVariance (b : Nat) (hb : 0 < b) :
    average b (fun x => (x - (b : Rat)/2)^2) -
      (average b (fun x => x - (b : Rat)/2))^2 = ((b : Rat)^2 - 1)/12 := by
  rw [mean b hb, secondMoment b hb]
  grind

/-- Expand a square before taking expectations over a finite sample. -/
theorem squareSum (n : Nat) (x y : Rat → Rat) :
    average n (fun i => (x i + y i)^2) =
      average n (fun i => (x i)^2) + average n (fun i => (y i)^2) +
      2 * average n (fun i => x i * y i) := by
  have h : total (fun i => (x i + y i)^2) n =
      total (fun i => (x i)^2) n + total (fun i => (y i)^2) n +
      2 * total (fun i => x i * y i) n := by
    induction n with
    | zero => rw [total, total, total, total]; grind
    | succ n ih => simp only [total, ih]; grind
  unfold average
  rw [h]
  grind

def accumulate (initial : Rat → Rat) (term : Nat → Rat → Rat) : Nat → Rat → Rat
  | 0 => initial
  | k + 1 => fun i => accumulate initial term k i + term k i

/-- Linear units for python/noiseestimation/gl.py, dd_key_switch_noise.
The initial term is mod-down rounding. Each subsequent term is one signed
digit times key error divided by P. The hypotheses specify the rounding
moment, factorization of each product moment, and zero mixed moment with
the preceding sum. For centered errors this gives variance. Taking gain
as a maximum pair count models the padded count used by the estimator. -/
theorem ddKeySwitchNoise (samples b rows gain : Nat) (hb : 0 < b)
    (secretGain sigma p : Rat) (hp : p ≠ 0)
    (rounding : Rat → Rat) (term : Nat → Rat → Rat)
    (hr : average samples (fun i => (rounding i)^2) = (1 + secretGain)/12)
    (ht : ∀ k < rows * gain, average samples (fun i => (term k i)^2) =
      average b (fun x => (x - (b : Rat)/2)^2) * (sigma/p)^2)
    (hc : ∀ k < rows * gain,
      average samples (fun i => accumulate rounding term k i * term k i) = 0) :
    average samples (fun i => (accumulate rounding term (rows * gain) i)^2) =
      (1 + secretGain)/12 + (rows : Rat) * gain * (((b : Rat)^2 + 2)/12) *
        sigma^2 / p^2 := by
  have aux (m : Nat) (hm : m ≤ rows * gain) :
      average samples (fun i => (accumulate rounding term m i)^2) =
        (1 + secretGain)/12 + (m : Rat) * (((b : Rat)^2 + 2)/12) *
          (sigma/p)^2 := by
    induction m with
    | zero => simp only [accumulate, hr]; grind
    | succ k ih =>
      simp only [accumulate]
      rw [squareSum, ih (by omega), ht k hm, hc k hm, secondMoment b hb]
      grind
  rw [aux _ (by omega)]
  grind

end FormalProof4FHE.TFHE.GLNoise
