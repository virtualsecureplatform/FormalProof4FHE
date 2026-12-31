/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.LWR
public import FormalProof4FHE.LWE.Estimator.ParametersTheory
public import FormalProof4FHE.LWE.Estimator.ProbTheory
public import FormalProof4FHE.LWE.Estimator.ReductionTheory
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Formal Correctness of LWR-to-LWE Security Reductions (`anthropics/crypto-notes` `000062-lwr-from-lwe`)

Proves the algebraic, combinatorial, finite-PMF game-hybrid, and concrete bit-security transfer
foundations for the verified LWR estimator in `FormalProof4FHE.LWE.Estimator.LWR`.

### Provenance & Attribution
The LWR-to-LWE reduction theorems (Theorems 3.4, 5.1, 5.2, Proposition 4.1, Proposition 6.1,
Theorem 6.2, and `FromGaussian`) are ported and re-formalized natively over finite PMFs from
`anthropics/crypto-notes`, `notes/000062-lwr-from-lwe` (*"Rounding costs one unknown"*,
<https://github.com/anthropics/crypto-notes>, commit `a9d52cd52`, dual-licensed under
MIT / CC0 1.0, Copyright Anthropic PBC), without any external submodule dependency, together
with `FormalProof4FHE` extensions for structured Ring/Module-LWR over negacyclic quotient rings
(`LWRNegacyclicRing`), exact/CRT ring non-unit densities, and Prest Rényi tailcut transfers.

1. **Exact Rounding & Tiling Bijection (`000062` §2, Eq. (1))**:
   - `lwr_tiling_round`: for `q = k * p` (`k, p > 0`), `w : ZMod p`, and
     `e ∈ [⌊o/p⌋ - k + 1, ⌊o/p⌋]`, `roundToZMod q p o (k · w - e) = w`.
   - `lwr_tiling_bijective`: `(w, i) ↦ k · w - (⌊o/p⌋ - i)` is a bijection
     `ZMod p × Fin k → ZMod (k * p)`.
2. **Exact Row-Repair Identities (`000062` Theorems 3.4 & 5.1)**:
   - `lwr_row_repair_identity`: for `b = A *ᵥ s + e`, `c = k · w - b`,
     `A' = [A + c zᵀ | c]`, `s' = (s, 1 - ⟨z, s⟩)`, we have `A' *ᵥ s' = k · w - e`.
   - `lwr_row_repair_rounds_to_w`: when every `e_i` lies in `[⌊o/p⌋ - k + 1, ⌊o/p⌋]`,
     `∀ i, roundToZMod q p o ((A' *ᵥ s') i) = w i`.
   - `lwr_noise_then_rounding_rounds_to_w`: with added pre-rounding noise `e'`,
     `b = A *ᵥ s + (e + e')` implies `∀ i, roundToZMod q p o ((A' *ᵥ s' + e') i) = w i`.
3. **Exact Rounding-Interval Variance & Power-of-2 Non-Unit Fraction**:
   - `roundingErrorDist_variance`: `Var(roundingErrorDist k p o) = (k² - 1) / 12` (independent of `o`).
   - `eulerPhi_two_pow`, `nonUnitFraction_two_pow`, `isPrimePower_two_pow`:
     for `e ≥ 1`, `φ(2^e) = 2^{e-1}`, `ν(2^e) = 1/2`, and `isPrimePower (2^e) = true`.
4. **Concrete Bit-Security Transfer Theorems over `ℝ`**:
   - `lwr_security_transfer_linear` (Theorems 3.4, 5.1, 5.2, Proposition 6.1)
   - `lwr_security_transfer_sqrt` (Theorem 6.2 `λ_θ(ε)` square-root reduction)
   - `lwr_converse_search_bits` (Proposition 4.1 factor-`q` search converse)
   - `translateSecurityBits_sound_linear` & `translateSecurityBits_sound_sqrt`:
     certified soundness of `LWR.translateSecurityBits` against the real-valued bounds.
5. **Assumption-Free Finite-PMF Game-Hybrid Reductions & Closed Bit-Security Transfers**:
   - Theorem 3.4 (`.oneUnknown`), Theorem 5.1 (Noise-then-Rounding), Structured Module-LWR
     (`.moduleOneUnknown` on `LWRNegacyclicRing`), Proposition 4.1 (`converse`), Theorem 5.2
     (`.shortSecret`), Proposition 6.1 (`.fewMoreUnknowns`, fixed & auto-`J`), and Theorem 6.2
     (`.sameDimension`, bounded & `FromGaussian`).
-/

namespace FormalProof4FHE.LWE.Estimator

open Matrix
open FormalProof4FHE.LWE.Estimator.Interval
open FormalProof4FHE.LWE.Estimator.LWR

/-! ### 1. Exact Rounding & Tiling Bijection (`000062` §2, Eq. (1)) -/

/-- Exact modular rounding map `⌊x⌉_{p, o} = ⌊(p · x.val + o) / q⌋ mod p` from
`000062-lwr-from-lwe` (using floor/Euclidean division by `q > 0`). -/
def roundToZMod (q p : ℕ) (o : ℤ) (x : ZMod q) : ZMod p :=
  ((((p : ℤ) * (x.val : ℤ) + o) / (q : ℤ)) : ZMod p)

/-- **Exact Rounding-Interval Recovery (`000062` §2, Eq. (1))**:
When `q = k * p` (`k, p > 0`), for every `w : ZMod p` and every integer `e` in the
`k`-element rounding interval `[o / p - k + 1, o / p]`, the rounded value of
`k · w - e (mod q)` is identically `w`! -/
theorem lwr_tiling_round {k p : ℕ} (hk : 0 < k) (hp : 0 < p) (o : ℤ)
    (w : ZMod p) (e : ℤ)
    (heLo : o / (p : ℤ) - (k : ℤ) + 1 ≤ e)
    (heHi : e ≤ o / (p : ℤ)) :
    roundToZMod (k * p) p o (((k : ℤ) * (w.val : ℤ) - e : ℤ) : ZMod (k * p)) = w := by
  have : NeZero (k * p) := ⟨Nat.ne_of_gt (Nat.mul_pos hk hp)⟩
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have hkpPos : (0 : ℤ) < ((k * p : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hk hp
  have hpPos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  set z : ℤ := (k : ℤ) * (w.val : ℤ) - e
  set x : ZMod (k * p) := (z : ZMod (k * p))
  -- Write `z = x.val + t * (k * p)` using Euclidean division of `z` by `k * p`.
  have hxval : (x.val : ℤ) = z % ((k * p : ℕ) : ℤ) := by
    simpa [x] using ZMod.val_intCast (n := k * p) z
  set t : ℤ := z / ((k * p : ℕ) : ℤ)
  have hdiv : ((k * p : ℕ) : ℤ) * t + (x.val : ℤ) = z := by
    rw [hxval]
    exact Int.mul_ediv_add_emod z ((k * p : ℕ) : ℤ)
  have hxEq : (x.val : ℤ) = z - ((k * p : ℕ) : ℤ) * t := by linarith
  -- Compute `(p * x.val + o) = (k * p) * (w.val - p * t) + (o - p * e)`.
  have hnum : (p : ℤ) * (x.val : ℤ) + o =
      ((k * p : ℕ) : ℤ) * ((w.val : ℤ) - (p : ℤ) * t) + (o - (p : ℤ) * e) := by
    rw [hxEq]
    simp only [z, Nat.cast_mul]
    ring
  -- Show the remainder `r = o - p * e` satisfies `0 ≤ r < k * p`.
  have hrLo : 0 ≤ o - (p : ℤ) * e := by
    have h1 : (p : ℤ) * e ≤ (p : ℤ) * (o / (p : ℤ)) :=
      mul_le_mul_of_nonneg_left heHi (le_of_lt hpPos)
    have h2 : (p : ℤ) * (o / (p : ℤ)) ≤ o := by
      have hmod := Int.emod_nonneg o (ne_of_gt hpPos)
      have hdm := Int.mul_ediv_add_emod o (p : ℤ)
      linarith
    linarith
  have hrHi : o - (p : ℤ) * e < ((k * p : ℕ) : ℤ) := by
    have hmodLt : o % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos o hpPos
    have hdm := Int.mul_ediv_add_emod o (p : ℤ)
    have h1 : o < (p : ℤ) * (o / (p : ℤ) + 1) := by linarith
    have h2 : o / (p : ℤ) + 1 ≤ e + (k : ℤ) := by linarith
    have h3 : (p : ℤ) * (o / (p : ℤ) + 1) ≤ (p : ℤ) * (e + (k : ℤ)) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hpPos)
    have h4 : (p : ℤ) * (e + (k : ℤ)) = (p : ℤ) * e + ((k * p : ℕ) : ℤ) := by
      push_cast; ring
    linarith
  -- Hence `((p * x.val + o) / (k * p)) = w.val - p * t`.
  have hquot : ((p : ℤ) * (x.val : ℤ) + o) / ((k * p : ℕ) : ℤ) = (w.val : ℤ) - (p : ℤ) * t := by
    rw [hnum, Int.mul_add_ediv_left _ _ (ne_of_gt hkpPos)]
    rw [Int.ediv_eq_zero_of_lt hrLo hrHi, add_zero]
  unfold roundToZMod
  change ((((p : ℤ) * (x.val : ℤ) + o) / ((k * p : ℕ) : ℤ)) : ZMod p) = w
  rw [hquot]
  push_cast
  simp

/-- The tiling map `(w, i) ↦ k · w - (o / p - i) (mod k·p)` from `ZMod p × Fin k`
to `ZMod (k * p)` (`000062` §2). -/
def lwrTilingMap (k p : ℕ) (o : ℤ) (wi : ZMod p × Fin k) : ZMod (k * p) :=
  (((k : ℤ) * (wi.1.val : ℤ) - (o / (p : ℤ) - (wi.2.val : ℤ)) : ℤ) : ZMod (k * p))

/-- **Exact Tiling Bijection (`000062` §2)**:
For `q = k * p` (`k, p > 0`) and any offset `o : ℤ`, the map
`(w, i) ↦ k · w - (o / p - i) (mod q)` is a bijection `ZMod p × Fin k → ZMod (k * p)`.
In particular, drawing `w ← U(Z_p)` and `e ← U[o/p - k + 1, o/p]` independently produces
an exact uniform sample `k · w - e` in `Z_q`! -/
theorem lwr_tiling_bijective {k p : ℕ} (hk : 0 < k) (hp : 0 < p) (o : ℤ) :
    Function.Bijective (lwrTilingMap k p o) := by
  have : NeZero (k * p) := ⟨Nat.ne_of_gt (Nat.mul_pos hk hp)⟩
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro ⟨w₁, i₁⟩ ⟨w₂, i₂⟩ hEq
    -- First recover `w₁ = w₂` by applying `roundToZMod (k * p) p o`!
    have hw₁ : roundToZMod (k * p) p o (lwrTilingMap k p o (w₁, i₁)) = w₁ := by
      apply lwr_tiling_round hk hp o w₁ (o / (p : ℤ) - (i₁.val : ℤ))
      · have hi : (i₁.val : ℤ) < (k : ℤ) := by exact_mod_cast i₁.isLt
        linarith
      · have hi : (0 : ℤ) ≤ (i₁.val : ℤ) := by exact_mod_cast Nat.zero_le i₁.val
        linarith
    have hw₂ : roundToZMod (k * p) p o (lwrTilingMap k p o (w₂, i₂)) = w₂ := by
      apply lwr_tiling_round hk hp o w₂ (o / (p : ℤ) - (i₂.val : ℤ))
      · have hi : (i₂.val : ℤ) < (k : ℤ) := by exact_mod_cast i₂.isLt
        linarith
      · have hi : (0 : ℤ) ≤ (i₂.val : ℤ) := by exact_mod_cast Nat.zero_le i₂.val
        linarith
    have hw : w₁ = w₂ := by rw [← hw₁, hEq, hw₂]
    subst hw
    -- Now cancel the common `(k * w₁.val - o / p)` term to get `(i₁.val : ZMod (k * p)) = (i₂.val : ZMod (k * p))`.
    have hiZMod : ((i₁.val : ℕ) : ZMod (k * p)) = ((i₂.val : ℕ) : ZMod (k * p)) := by
      simp only [lwrTilingMap] at hEq
      have hsub :
          ((((k : ℤ) * (w₁.val : ℤ) - (o / (p : ℤ) - (i₁.val : ℤ)) : ℤ) : ZMod (k * p)) -
           (((k : ℤ) * (w₁.val : ℤ) - (o / (p : ℤ)) : ℤ) : ZMod (k * p))) =
          ((((k : ℤ) * (w₁.val : ℤ) - (o / (p : ℤ) - (i₂.val : ℤ)) : ℤ) : ZMod (k * p)) -
           (((k : ℤ) * (w₁.val : ℤ) - (o / (p : ℤ)) : ℤ) : ZMod (k * p))) := by
        rw [hEq]
      push_cast at hsub
      simpa using hsub
    have hlt₁ : i₁.val < k * p := lt_of_lt_of_le i₁.isLt (Nat.le_mul_of_pos_right k hp)
    have hlt₂ : i₂.val < k * p := lt_of_lt_of_le i₂.isLt (Nat.le_mul_of_pos_right k hp)
    have hiVal : i₁.val = i₂.val := by
      have h1 := congrArg ZMod.val hiZMod
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at h1
      exact h1
    exact Prod.ext rfl (Fin.ext hiVal)
  · simp [Fintype.card_prod, ZMod.card, Fintype.card_fin, Nat.mul_comm]

/-! ### 2. Exact Row-Repair Identities (`000062` Theorems 3.4 & 5.1) -/

/-- Row-repair augmented matrix `A' = [A + c zᵀ | c]` (`m × (n + 1)`) from
`000062-lwr-from-lwe` Theorem 3.4. -/
def rowRepairMatrix {m n q : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod q))
    (c : Fin m → ZMod q)
    (z : Fin n → ZMod q) : Matrix (Fin m) (Fin (n + 1)) (ZMod q) :=
  fun i => Fin.snoc (fun j => A i j + c i * z j) (c i)

/-- Row-repair augmented secret `s' = (s, 1 - ⟨z, s⟩)` (`Fin (n + 1) → ZMod q`) from
`000062-lwr-from-lwe` Theorem 3.4. -/
def rowRepairSecret {n q : ℕ}
    (s z : Fin n → ZMod q) : Fin (n + 1) → ZMod q :=
  Fin.snoc s (1 - z ⬝ᵥ s)

/-- **Exact Row-Repair Algebraic Identity (`000062` Theorem 3.4)**:
For `b = A *ᵥ s + e`, `c = k · w - b`, `A' = [A + c zᵀ | c]`, and `s' = (s, 1 - ⟨z, s⟩)`:
`A' *ᵥ s' = k · w - e` identically over `ZMod q`! -/
theorem lwr_row_repair_identity {m n q k p : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod q))
    (s : Fin n → ZMod q)
    (e : Fin m → ZMod q)
    (w : Fin m → ZMod p)
    (z : Fin n → ZMod q) :
    let b : Fin m → ZMod q := A *ᵥ s + e
    let c : Fin m → ZMod q := (fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b
    rowRepairMatrix A c z *ᵥ rowRepairSecret s z =
      (fun i => (k : ZMod q) * ((w i).val : ZMod q)) - e := by
  intro b c
  funext i
  simp only [Matrix.mulVec, dotProduct, rowRepairMatrix, rowRepairSecret, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, Pi.sub_apply]
  have hsum :
      ∑ x : Fin n, (A i x + c i * z x) * s x =
        (∑ x : Fin n, A i x * s x) + c i * (∑ x : Fin n, z x * s x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hsum]
  change (∑ x : Fin n, A i x * s x) + c i * (∑ x : Fin n, z x * s x) +
      c i * (1 - ∑ x : Fin n, z x * s x) =
    (k : ZMod q) * ((w i).val : ZMod q) - e i
  have hci : c i = (k : ZMod q) * ((w i).val : ZMod q) - ((∑ x : Fin n, A i x * s x) + e i) := rfl
  rw [hci]
  ring

/-- **Theorem 3.4 Deterministic Rounding Core (`000062`)**:
If `q = k * p` (`k, p > 0`) and each LWE error `e_i` comes from an integer `eZ i` in the
rounding interval `[o / p - k + 1, o / p]`, then the row-repaired LWR sample `(A', w)`
satisfies `roundToZMod (k * p) p o ((A' *ᵥ s') i) = w i` for every row `i`! -/
theorem lwr_row_repair_rounds_to_w {m n k p : ℕ} (hk : 0 < k) (hp : 0 < p) (o : ℤ)
    (A : Matrix (Fin m) (Fin n) (ZMod (k * p)))
    (s z : Fin n → ZMod (k * p))
    (eZ : Fin m → ℤ)
    (heLo : ∀ i, o / (p : ℤ) - (k : ℤ) + 1 ≤ eZ i)
    (heHi : ∀ i, eZ i ≤ o / (p : ℤ))
    (w : Fin m → ZMod p) :
    let e : Fin m → ZMod (k * p) := fun i => (eZ i : ZMod (k * p))
    let b : Fin m → ZMod (k * p) := A *ᵥ s + e
    let c : Fin m → ZMod (k * p) := (fun i => (k : ZMod (k * p)) * ((w i).val : ZMod (k * p))) - b
    ∀ i : Fin m,
      roundToZMod (k * p) p o ((rowRepairMatrix A c z *ᵥ rowRepairSecret s z) i) = w i := by
  intro e b c i
  have hid := lwr_row_repair_identity (k := k) A s e w z
  have hi : (rowRepairMatrix A c z *ᵥ rowRepairSecret s z) i =
      (((k : ℤ) * ((w i).val : ℤ) - eZ i : ℤ) : ZMod (k * p)) := by
    have h := congrFun hid i
    simpa [b, c, e] using h
  rw [hi]
  exact lwr_tiling_round hk hp o (w i) (eZ i) (heLo i) (heHi i)

/-- **Theorem 5.1 Deterministic Noise-then-Rounding Core (`000062`)**:
With arbitrary pre-rounding additive noise `e' : Fin m → ZMod (k * p)`, starting from
LWE samples `b = A *ᵥ s + (e + e')` where `e` lies in the rounding interval
`[o / p - k + 1, o / p]`, the row-repaired instance satisfies
`roundToZMod (k * p) p o ((A' *ᵥ s' + e') i) = w i` for every row `i`! -/
theorem lwr_noise_then_rounding_rounds_to_w {m n k p : ℕ} (hk : 0 < k) (hp : 0 < p) (o : ℤ)
    (A : Matrix (Fin m) (Fin n) (ZMod (k * p)))
    (s z : Fin n → ZMod (k * p))
    (eZ : Fin m → ℤ)
    (heLo : ∀ i, o / (p : ℤ) - (k : ℤ) + 1 ≤ eZ i)
    (heHi : ∀ i, eZ i ≤ o / (p : ℤ))
    (e' : Fin m → ZMod (k * p))
    (w : Fin m → ZMod p) :
    let e : Fin m → ZMod (k * p) := fun i => (eZ i : ZMod (k * p))
    let b : Fin m → ZMod (k * p) := A *ᵥ s + (e + e')
    let c : Fin m → ZMod (k * p) := (fun i => (k : ZMod (k * p)) * ((w i).val : ZMod (k * p))) - b
    ∀ i : Fin m,
      roundToZMod (k * p) p o ((rowRepairMatrix A c z *ᵥ rowRepairSecret s z + e') i) = w i := by
  intro e b c i
  have hid := lwr_row_repair_identity (k := k) A s (e + e') w z
  have hi : (rowRepairMatrix A c z *ᵥ rowRepairSecret s z + e') i =
      (((k : ℤ) * ((w i).val : ℤ) - eZ i : ℤ) : ZMod (k * p)) := by
    have h := congrFun hid i
    simp only [Pi.add_apply, Pi.sub_apply] at h ⊢
    rw [h]
    simp only [e]
    push_cast
    ring
  rw [hi]
  exact lwr_tiling_round hk hp o (w i) (eZ i) (heLo i) (heHi i)

/-! ### 3. Exact Rounding-Error Variance & Power-of-2 Non-Unit Fraction -/

/-- The rounding-interval error distribution `roundingErrorDist k p o` has exact variance
`(k² - 1) / 12` for every `k ≥ 1`, **independent of the rounding offset `o`**! -/
theorem roundingErrorDist_variance (k p n prec : ℕ) (o : ℤ) (hk : 1 ≤ k) :
    (roundingErrorDist k p o).varianceInterval n prec =
      Interval.point ((((k : ℤ) * (k : ℤ) - 1 : ℤ) : ℚ) / 12) := by
  unfold roundingErrorDist NoiseDist.varianceInterval
  dsimp only
  have hnotlt : ¬ o.fdiv (p : ℤ) < o.fdiv (p : ℤ) - (k : ℤ) + 1 := by omega
  have hlen : o.fdiv (p : ℤ) - (o.fdiv (p : ℤ) - (k : ℤ) + 1) + 1 = (k : ℤ) := by ring
  rw [ite_eq_right hnotlt, hlen]

/-- `stripFactor (2 ^ e) 2 = (1, e)` for all `e : ℕ`. -/
theorem stripFactor_two_pow : ∀ e : ℕ, LWR.stripFactor (2 ^ e) 2 = (1, e)
  | 0 => by
    rw [LWR.stripFactor]
    simp
  | e + 1 => by
    rw [LWR.stripFactor]
    have hpos : 0 < 2 ^ (e + 1) := by positivity
    have hmod : 2 ^ (e + 1) % 2 = 0 := by
      rw [pow_succ]
      omega
    have hdiv : 2 ^ (e + 1) / 2 = 2 ^ e := by
      rw [pow_succ]
      omega
    simp [hpos, hmod, hdiv, stripFactor_two_pow e]

/-- For every power of 2 (`e ≥ 1`), `LWR.eulerPhi (2 ^ e) = 2 ^ (e - 1)`. -/
theorem eulerPhi_two_pow {e : ℕ} (he : 1 ≤ e) :
    LWR.eulerPhi (2 ^ e) = 2 ^ (e - 1) := by
  unfold LWR.eulerPhi
  have hgt : ¬ 2 ^ e ≤ 1 := by
    have : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    omega
  simp only [hgt, ↓reduceIte, stripFactor_two_pow e, beq_self_eq_true]
  cases e with
  | zero => omega
  | succ k =>
    simp [pow_succ]

/-- **Exact Non-Unit Fraction for Power-of-2 Moduli (`000062`)**:
For every `e ≥ 1`, `LWR.nonUnitFraction (2 ^ e) = 1 / 2`!
In particular, the Theorem 3.4 additive loss for `q = 2^e` is `ν(q)^n = 2^{-n}`! -/
theorem nonUnitFraction_two_pow {e : ℕ} (he : 1 ≤ e) :
    LWR.nonUnitFraction (2 ^ e) = 1 / 2 := by
  unfold LWR.nonUnitFraction
  have hne : (2 ^ e == 0) = false := by simp
  simp only [hne, Bool.false_eq_true, ↓reduceIte, eulerPhi_two_pow he]
  cases e with
  | zero => omega
  | succ k =>
    have hpow : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by
      rw [pow_succ]
      omega
    rw [Nat.add_sub_cancel, hpow]
    have hpos : ((2 ^ k : ℕ) : ℚ) ≠ 0 := by positivity
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hpos]

/-- Every power of 2 (`e ≥ 1`) satisfies `LWR.isPrimePower (2 ^ e) = true`. -/
theorem isPrimePower_two_pow {e : ℕ} (he : 1 ≤ e) :
    LWR.isPrimePower (2 ^ e) = true := by
  unfold LWR.isPrimePower LWR.smallestPrimeFactor
  have hge2 : ¬ 2 ^ e < 2 := by
    have : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    omega
  have hmod : 2 ^ e % 2 = 0 := by
    cases e with
    | zero => omega
    | succ k =>
      rw [pow_succ]
      omega
  simp [hge2, hmod, stripFactor_two_pow e]

/-! ### 3b. Structured Ring/Module-LWR Row-Repair, General `eulerPhi = Nat.totient`, and Tail Bounds -/

/-- **General Ring / Module-LWR Row-Repair Identity (`000062` over any commutative ring `R`)**:
In particular for `R = ZMod q [X] / (X^N + 1)`, given `A : Matrix (Fin m) (Fin k) R`,
`s z : Fin k → R`, `e wScaled : Fin m → R`, setting `b = A *ᵥ s + e`, `c = wScaled - b`,
`A' = [A + c zᵀ | c]`, and `s' = Fin.snoc s (1 - z ⬝ᵥ s)`, we have
`A' *ᵥ s' = wScaled - e` identically over `R`! -/
theorem mlwr_ring_row_repair_identity {R : Type*} [CommRing R] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) R)
    (s z : Fin k → R)
    (e wScaled : Fin m → R) :
    let b : Fin m → R := A *ᵥ s + e
    let c : Fin m → R := wScaled - b
    let A' : Matrix (Fin m) (Fin (k + 1)) R :=
      fun i => Fin.snoc (fun j => A i j + c i * z j) (c i)
    let s' : Fin (k + 1) → R := Fin.snoc s (1 - z ⬝ᵥ s)
    A' *ᵥ s' = wScaled - e := by
  intro b c A' s'
  funext i
  simp only [Matrix.mulVec, dotProduct, A', s', Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, Pi.sub_apply]
  have hsum :
      ∑ x : Fin k, (A i x + c i * z x) * s x =
        (∑ x : Fin k, A i x * s x) + c i * (∑ x : Fin k, z x * s x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hsum]
  have hci : c i = wScaled i - ((∑ x : Fin k, A i x * s x) + e i) := rfl
  rw [hci]
  ring

/-- **Structured Module-LWR Coordinatewise Rounding Recovery**:
For any commutative ring `R` equipped with an additive coefficient extraction map
`coeff : R → Fin N → ZMod (mult * p)` (`coeff (x - y) j = coeff x j - coeff y j`),
if `coeff (wScaled i) j = mult * (w i j).val` and every error coefficient `coeff (e i) j`
comes from an integer `eZ i j ∈ [o / p - mult + 1, o / p]`, then every coefficient of
every ring row `(A' *ᵥ s') i` rounds back to `w i j`! -/
theorem mlwr_ring_row_repair_rounds_to_w {R : Type*} [CommRing R] {m k N mult p : ℕ}
    (hmult : 0 < mult) (hp : 0 < p) (o : ℤ)
    (coeff : R → Fin N → ZMod (mult * p))
    (hcoeff_sub : ∀ x y j, coeff (x - y) j = coeff x j - coeff y j)
    (A : Matrix (Fin m) (Fin k) R)
    (s z : Fin k → R)
    (e wScaled : Fin m → R)
    (w : Fin m → Fin N → ZMod p)
    (eZ : Fin m → Fin N → ℤ)
    (hwScaled : ∀ i j, coeff (wScaled i) j = (mult : ZMod (mult * p)) * ((w i j).val : ZMod (mult * p)))
    (heCoeff : ∀ i j, coeff (e i) j = (eZ i j : ZMod (mult * p)))
    (heLo : ∀ i j, o / (p : ℤ) - (mult : ℤ) + 1 ≤ eZ i j)
    (heHi : ∀ i j, eZ i j ≤ o / (p : ℤ)) :
    let b : Fin m → R := A *ᵥ s + e
    let c : Fin m → R := wScaled - b
    let A' : Matrix (Fin m) (Fin (k + 1)) R :=
      fun i => Fin.snoc (fun j => A i j + c i * z j) (c i)
    let s' : Fin (k + 1) → R := Fin.snoc s (1 - z ⬝ᵥ s)
    ∀ i j, roundToZMod (mult * p) p o (coeff ((A' *ᵥ s') i) j) = w i j := by
  intro b c A' s' i j
  have hid := mlwr_ring_row_repair_identity A s z e wScaled
  have hi : (A' *ᵥ s') i = wScaled i - e i := congrFun hid i
  rw [hi, hcoeff_sub, hwScaled, heCoeff]
  have hcast :
      (mult : ZMod (mult * p)) * ((w i j).val : ZMod (mult * p)) - (eZ i j : ZMod (mult * p)) =
        (((mult : ℤ) * ((w i j).val : ℤ) - eZ i j : ℤ) : ZMod (mult * p)) := by
    push_cast
    ring
  rw [hcast]
  exact lwr_tiling_round hmult hp o (w i j) (eZ i j) (heLo i j) (heHi i j)

/-- Exact specification of `LWR.stripFactor`: for `0 < x` and `2 ≤ d`,
`x = r * d ^ e`, `¬ d ∣ r`, and `0 < r`. -/
theorem stripFactor_spec {x d : ℕ} (hx : 0 < x) (hd : 2 ≤ d) :
    let res := LWR.stripFactor x d
    x = res.1 * d ^ res.2 ∧ ¬ d ∣ res.1 ∧ 0 < res.1 := by
  induction x using Nat.strongRecOn with
  | ind n ih =>
    unfold LWR.stripFactor
    by_cases hdiv : n % d = 0
    · have hcond : 0 < n ∧ 2 ≤ d ∧ n % d = 0 := ⟨hx, hd, hdiv⟩
      simp only [hcond, and_self, ↓reduceIte]
      have hlt : n / d < n := Nat.div_lt_self hx (by omega)
      have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hx (Nat.dvd_of_mod_eq_zero hdiv)) (by omega)
      have ⟨heq, hndvd, hpos'⟩ := ih (n / d) hlt hpos
      refine ⟨?_, hndvd, hpos'⟩
      have hmul : (n / d) * d = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
      calc n = (n / d) * d := hmul.symm
        _ = ((LWR.stripFactor (n / d) d).1 * d ^ (LWR.stripFactor (n / d) d).2) * d :=
          congrArg (· * d) heq
        _ = (LWR.stripFactor (n / d) d).1 * d ^ ((LWR.stripFactor (n / d) d).2 + 1) := by
          rw [pow_succ]; ring
    · have hcond : ¬ (0 < n ∧ 2 ≤ d ∧ n % d = 0) := by omega
      simp only [hcond, ↓reduceIte]
      refine ⟨by simp, ?_, hx⟩
      intro hdvd
      exact hdiv (Nat.mod_eq_zero_of_dvd hdvd)

/-- Loop invariant for `LWR.eulerPhiOddGo`: when `rem > 0` is odd and all prime factors of
`rem` are `≥ d` (odd `d ≥ 3`), `LWR.eulerPhiOddGo d rem (c * rem) = c * Nat.totient rem`! -/
theorem eulerPhiOddGo_eq :
    ∀ n d rem c : ℕ,
      rem + 1 - d ≤ n →
      3 ≤ d → d % 2 = 1 → 0 < rem → rem % 2 = 1 →
      (∀ p : ℕ, p.Prime → p ∣ rem → d ≤ p) →
      LWR.eulerPhiOddGo d rem (c * rem) = c * Nat.totient rem := by
  intro n
  induction n with
  | zero =>
    intro d rem c hmeas hd3 _ hremPos _ _
    have hnot : ¬ (3 ≤ d ∧ d * d ≤ rem) := by
      intro ⟨_, hsq⟩
      have : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd3
      omega
    unfold LWR.eulerPhiOddGo
    simp only [hnot, ↓reduceIte]
    have hrem1 : rem = 1 ∨ 1 < rem := by omega
    rcases hrem1 with rfl | hgt1
    · simp
    · -- Wait: `rem + 1 - d = 0` means `rem < d`, so `d * d > rem`, and `rem > 1` must be prime!
      -- Wait: if `rem > 1` and `rem < d`, then `rem.minFac ∣ rem` gives `d ≤ rem.minFac ≤ rem < d`, impossible!
      exfalso
      have hp := Nat.minFac_prime (by omega : rem ≠ 1)
      have hdvd := Nat.minFac_dvd rem
      have hle : rem.minFac ≤ rem := Nat.le_of_dvd hremPos hdvd
      have hge := ‹∀ p : ℕ, p.Prime → p ∣ rem → d ≤ p› rem.minFac hp hdvd
      omega
  | succ k ih =>
    intro d rem c hmeas hd3 hdOdd hremPos hremOdd hminP
    unfold LWR.eulerPhiOddGo
    by_cases hloop : 3 ≤ d ∧ d * d ≤ rem
    · simp only [hloop, and_self, ↓reduceIte]
      by_cases hdiv : rem % d = 0
      · simp only [hdiv, ↓reduceIte]
        -- `d` must be prime: `d.minFac ∣ d ∣ rem`, so `d ≤ d.minFac ≤ d`.
        have hdPrime : d.Prime := by
          have hmfP : d.minFac.Prime := Nat.minFac_prime (by omega)
          have hmfDvd : d.minFac ∣ rem := dvd_trans (Nat.minFac_dvd d) (Nat.dvd_of_mod_eq_zero hdiv)
          have hge : d ≤ d.minFac := hminP d.minFac hmfP hmfDvd
          have hle : d.minFac ≤ d := Nat.le_of_dvd (by omega) (Nat.minFac_dvd d)
          have heq : d.minFac = d := le_antisymm hle hge
          rwa [← heq]
        have ⟨hfac, hndvd, hpos'⟩ := stripFactor_spec hremPos (by omega : 2 ≤ d)
        set rem' := (LWR.stripFactor rem d).1
        set e := (LWR.stripFactor rem d).2
        have hePos : 1 ≤ e := by
          by_contra h0
          have he0 : e = 0 := by omega
          rw [he0, pow_zero, mul_one] at hfac
          exact hndvd (hfac ▸ Nat.dvd_of_mod_eq_zero hdiv)
        have hrem'Odd : rem' % 2 = 1 := by
          have h1 : (rem' * d ^ e) % 2 = 1 := hfac ▸ hremOdd
          rw [Nat.mul_mod] at h1
          have : rem' % 2 = 0 ∨ rem' % 2 = 1 := by omega
          rcases this with h0 | h1'
          · simp [h0] at h1
          · exact h1'
        have hcop : Nat.Coprime rem' (d ^ e) := by
          rw [Nat.coprime_comm]
          exact (hdPrime.coprime_iff_not_dvd.mpr hndvd).pow_left e
        have htot : Nat.totient rem = Nat.totient rem' * (d ^ (e - 1) * (d - 1)) := by
          rw [hfac, Nat.totient_mul hcop, Nat.totient_prime_pow hdPrime (by omega : 0 < e)]
        have hres' : c * rem - (c * rem) / d = (c * (d ^ (e - 1) * (d - 1))) * rem' := by
          have hde : d ^ e = d ^ (e - 1) * d := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0) with ⟨m, hm⟩
            simp [hm, pow_succ]
          have hremEq : c * rem = (c * rem' * d ^ (e - 1)) * d := by
            rw [hfac, hde]; ring
          rw [hremEq, Nat.mul_div_cancel _ (by omega : 0 < d)]
          have : c * rem' * d ^ (e - 1) * d - c * rem' * d ^ (e - 1) =
              c * rem' * d ^ (e - 1) * (d - 1) := by
            rw [Nat.mul_sub_left_distrib, mul_one]
          rw [this]
          ring
        rw [hres']
        have hminP' : ∀ p : ℕ, p.Prime → p ∣ rem' → d + 2 ≤ p := by
          intro p hp hdvd'
          have hdvdRem : p ∣ rem := by rw [hfac]; exact dvd_mul_of_dvd_left hdvd' _
          have hge : d ≤ p := hminP p hp hdvdRem
          have hneD : p ≠ d := fun h => hndvd (h ▸ hdvd')
          have hneD1 : p ≠ d + 1 := by
            intro h
            have h2 : 2 ∣ p := by omega
            have h2rem : 2 ∣ rem := dvd_trans h2 hdvdRem
            omega
          omega
        have hleRem : rem' ≤ rem := LWR.stripFactor_fst_le rem d
        have hmeas' : rem' + 1 - (d + 2) ≤ k := by
          have : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd3
          omega
        rw [ih (d + 2) rem' (c * (d ^ (e - 1) * (d - 1))) hmeas' (by omega) (by omega) hpos' hrem'Odd hminP']
        rw [htot]
        ring
      · simp only [hdiv, ↓reduceIte]
        have hminP' : ∀ p : ℕ, p.Prime → p ∣ rem → d + 2 ≤ p := by
          intro p hp hdvd
          have hge : d ≤ p := hminP p hp hdvd
          have hneD : p ≠ d := fun h => hdiv (Nat.mod_eq_zero_of_dvd (h ▸ hdvd))
          have hneD1 : p ≠ d + 1 := by
            intro h
            have h2 : 2 ∣ p := by omega
            have h2rem : 2 ∣ rem := dvd_trans h2 hdvd
            omega
          omega
        have hmeas' : rem + 1 - (d + 2) ≤ k := by
          have : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd3
          omega
        exact ih (d + 2) rem c hmeas' (by omega) (by omega) hremPos hremOdd hminP'
    · simp only [hloop, ↓reduceIte]
      by_cases hgt1 : rem > 1
      · simp only [hgt1, ↓reduceIte]
        -- Since `d * d > rem` and every prime `p ∣ rem` has `d ≤ p`, `rem` is prime!
        have hremPrime : rem.Prime := by
          have hmfP : rem.minFac.Prime := Nat.minFac_prime (by omega)
          have hmfDvd : rem.minFac ∣ rem := Nat.minFac_dvd rem
          have hge : d ≤ rem.minFac := hminP rem.minFac hmfP hmfDvd
          by_contra hnotP
          have hsq : rem.minFac * rem.minFac ≤ rem := by
            have := Nat.minFac_sq_le_self hremPos hnotP
            simpa [sq] using this
          have hdsq : d * d ≤ rem.minFac * rem.minFac := Nat.mul_le_mul hge hge
          omega
        rw [Nat.mul_div_cancel _ hremPos, Nat.totient_prime hremPrime]
        rw [Nat.mul_sub_left_distrib, mul_one]
      · simp only [hgt1, ↓reduceIte]
        have hrem1 : rem = 1 := by omega
        subst hrem1
        simp

/-- **Exact General Equivalence (`∀ q : ℕ, LWR.eulerPhi q = Nat.totient q`)**:
Connects our pure-`Std` executable `LWR.eulerPhi` to Mathlib's `Nat.totient` for EVERY
natural number `q : ℕ` (with no fuel cap and no restrictions on `q`)! -/
theorem eulerPhi_eq_natTotient (q : ℕ) : LWR.eulerPhi q = Nat.totient q := by
  by_cases hle1 : q ≤ 1
  · unfold LWR.eulerPhi
    simp only [hle1, ↓reduceIte]
    interval_cases q <;> rfl
  · have hqPos : 0 < q := by omega
    unfold LWR.eulerPhi
    simp only [hle1, ↓reduceIte]
    have ⟨hfac, hndvd2, hoddPos⟩ := stripFactor_spec hqPos (by norm_num : 2 ≤ 2)
    set oddPart := (LWR.stripFactor q 2).1
    set e2 := (LWR.stripFactor q 2).2
    have hoddMod : oddPart % 2 = 1 := by omega
    by_cases hodd1 : oddPart = 1
    · simp only [hodd1, beq_self_eq_true, ↓reduceIte]
      have hqPow : q = 2 ^ e2 := by simpa [hodd1] using hfac
      have he2Pos : 0 < e2 := by
        by_contra h0
        have he0 : e2 = 0 := by omega
        rw [he0, pow_zero] at hqPow
        omega
      rw [hqPow, Nat.totient_prime_pow Nat.prime_two he2Pos]
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : e2 ≠ 0) with ⟨m, hm⟩
      simp [hm, pow_succ]
    · have hbeq : (oddPart == 1) = false := by simp [hodd1]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hminP : ∀ p : ℕ, p.Prime → p ∣ oddPart → 3 ≤ p := by
        intro p hp hdvd
        have hp2 : 2 ≤ p := hp.two_le
        have hne2 : p ≠ 2 := fun h => hndvd2 (h ▸ hdvd)
        omega
      have hcop : Nat.Coprime oddPart (2 ^ e2) := by
        rw [Nat.coprime_comm]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd2).pow_left e2
      by_cases he2 : e2 > 0
      · simp only [he2, ↓reduceIte]
        have hqDiv : q / 2 = 2 ^ (e2 - 1) * oddPart := by
          have hpow : 2 ^ e2 = 2 ^ (e2 - 1) * 2 := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : e2 ≠ 0) with ⟨m, hm⟩
            simp [hm, pow_succ]
          have hqEq : q = (2 ^ (e2 - 1) * oddPart) * 2 := by rw [hfac, hpow]; ring
          rw [hqEq, Nat.mul_div_cancel _ (by norm_num)]
        rw [hqDiv]
        rw [eulerPhiOddGo_eq (oddPart + 1 - 3) 3 oddPart (2 ^ (e2 - 1)) (le_refl _)
          (le_refl _) rfl hoddPos hoddMod hminP]
        rw [hfac, Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two he2]
        ring
      · simp only [he2, ↓reduceIte]
        have he0 : e2 = 0 := by omega
        have hqEq : q = 1 * oddPart := by
          rw [hfac, he0, pow_zero, mul_one, one_mul]
        conv_lhs => rw [hqEq]
        rw [eulerPhiOddGo_eq (oddPart + 1 - 3) 3 oddPart 1 (le_refl _)
          (le_refl _) rfl hoddPos hoddMod hminP]
        rw [hqEq, one_mul, one_mul]

/-- Exact peak inverse mass for centered binomial `Bin_h`:
`LWR.peakInverseMass (.centeredBinomial h) h = 4^h / C(2h, h)`! -/
theorem peakInverseMass_centeredBinomial_eq (h : ℕ) :
    LWR.peakInverseMass (.centeredBinomial h) h =
      ((4 ^ h : ℕ) : ℚ) / ((Nat.choose (2 * h) h : ℕ) : ℚ) := by
  unfold LWR.peakInverseMass
  dsimp only
  rw [choose_eq_natChoose]
  have hpos : (0 : ℚ) < ((Nat.choose (2 * h) h : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : h ≤ 2 * h)
  simp [hpos]

noncomputable section

/-- Binomial PMF term `P(m, p, j) = C(m, j) p^j (1 - p)^{m - j}` over `ℝ`. -/
def binomPmfReal (m : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - j)

/-- Adjacent binomial PMF ratio bound: past `j₀ = J + 1`, each step multiplies `P(m, p, j)`
by at most `r = ((m - j₀) / (j₀ + 1)) * (p / (1 - p))`. -/
theorem binomPmfReal_step_le {m j₀ t : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hjm : j₀ + t + 1 ≤ m) :
    binomPmfReal m p (j₀ + t + 1) ≤
      binomPmfReal m p (j₀ + t) *
        ((((m - j₀ : ℕ) : ℝ) / ((j₀ + 1 : ℕ) : ℝ)) * (p / (1 - p))) := by
  unfold binomPmfReal
  have h1mp : 0 < 1 - p := by linarith
  have hcho' : (Nat.choose m (j₀ + t + 1) : ℝ) =
      (Nat.choose m (j₀ + t) : ℝ) * ((m - (j₀ + t) : ℕ) : ℝ) / ((j₀ + t + 1 : ℕ) : ℝ) := by
    have hnat : Nat.choose m (j₀ + t + 1) * (j₀ + t + 1) = Nat.choose m (j₀ + t) * (m - (j₀ + t)) :=
      Nat.choose_succ_right_eq m (j₀ + t)
    have hR : (Nat.choose m (j₀ + t + 1) : ℝ) * ((j₀ + t + 1 : ℕ) : ℝ) =
        (Nat.choose m (j₀ + t) : ℝ) * ((m - (j₀ + t) : ℕ) : ℝ) := by exact_mod_cast hnat
    have hne : ((j₀ + t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    exact (eq_div_iff hne).mpr hR
  have hpowP : p ^ (j₀ + t + 1) = p ^ (j₀ + t) * p := pow_succ p (j₀ + t)
  have hpowQ : (1 - p) ^ (m - (j₀ + t)) = (1 - p) ^ (m - (j₀ + t + 1)) * (1 - p) := by
    have hsub : m - (j₀ + t) = (m - (j₀ + t + 1)) + 1 := by omega
    rw [hsub, pow_succ]
  have hratio :
      ((m - (j₀ + t) : ℕ) : ℝ) / ((j₀ + t + 1 : ℕ) : ℝ) ≤
        ((m - j₀ : ℕ) : ℝ) / ((j₀ + 1 : ℕ) : ℝ) := by
    have hnum : ((m - (j₀ + t) : ℕ) : ℝ) ≤ ((m - j₀ : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_left (Nat.le_add_right j₀ t) m
    have hden : ((j₀ + 1 : ℕ) : ℝ) ≤ ((j₀ + t + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j₀ + 1 ≤ j₀ + t + 1)
    have hpos1 : (0 : ℝ) < ((j₀ + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((j₀ + t + 1 : ℕ) : ℝ) := by positivity
    have hnn : (0 : ℝ) ≤ ((m - (j₀ + t) : ℕ) : ℝ) := Nat.cast_nonneg _
    exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hpos2))
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos1 hden)
  have heq :
      (Nat.choose m (j₀ + t + 1) : ℝ) * p ^ (j₀ + t + 1) * (1 - p) ^ (m - (j₀ + t + 1)) =
        ((Nat.choose m (j₀ + t) : ℝ) * p ^ (j₀ + t) * (1 - p) ^ (m - (j₀ + t))) *
          (((m - (j₀ + t) : ℕ) : ℝ) / ((j₀ + t + 1 : ℕ) : ℝ) * (p / (1 - p))) := by
    rw [hcho', hpowP, hpowQ]
    field_simp [ne_of_gt h1mp]
  rw [heq]
  have hbaseNn : 0 ≤ (Nat.choose m (j₀ + t) : ℝ) * p ^ (j₀ + t) * (1 - p) ^ (m - (j₀ + t)) := by
    positivity
  have hfracNn : 0 ≤ p / (1 - p) := div_nonneg (le_of_lt hp0) (le_of_lt h1mp)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio hfracNn) hbaseNn

/-- **Certified Binomial Upper-Tail Geometric Bound (`000062` Proposition 6.1, `LWR.binomialTailLog2`)**:
For `0 < p < 1`, `J < m`, letting `j₀ = J + 1` and `r = ((m - j₀) / (j₀ + 1)) * (p / (1 - p))`,
if `r < 1`, then the exact binomial upper tail `Pr[Bin(m, p) > J]` satisfies:
  `∑ j ∈ Finset.Icc (J + 1) m, binomPmfReal m p j ≤ binomPmfReal m p (J + 1) / (1 - r)`! -/
theorem binomial_tail_geometric_bound {m J : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hJm : J < m)
    (hr : (((m - (J + 1) : ℕ) : ℝ) / ((J + 2 : ℕ) : ℝ)) * (p / (1 - p)) < 1) :
    ∑ j ∈ Finset.Icc (J + 1) m, binomPmfReal m p j ≤
      binomPmfReal m p (J + 1) /
        (1 - (((m - (J + 1) : ℕ) : ℝ) / ((J + 2 : ℕ) : ℝ)) * (p / (1 - p))) := by
  set j₀ := J + 1
  set r : ℝ := (((m - j₀ : ℕ) : ℝ) / ((j₀ + 1 : ℕ) : ℝ)) * (p / (1 - p))
  have hrLt : r < 1 := by simpa [j₀, r] using hr
  have hrNn : 0 ≤ r := by
    have h1mp : 0 < 1 - p := by linarith
    positivity
  have h1mrPos : 0 < 1 - r := by linarith
  have hbaseNn : 0 ≤ binomPmfReal m p j₀ := by
    unfold binomPmfReal
    have h1mp : 0 < 1 - p := by linarith
    positivity
  -- Show by induction on `t` that `binomPmfReal m p (j₀ + t) ≤ binomPmfReal m p j₀ * r ^ t`.
  have hterm : ∀ t : ℕ, j₀ + t ≤ m → binomPmfReal m p (j₀ + t) ≤ binomPmfReal m p j₀ * r ^ t := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro hle
      have hstep := binomPmfReal_step_le (m := m) (j₀ := j₀) (t := t) hp0 hp1 hle
      have hih := ih (by omega)
      calc binomPmfReal m p (j₀ + (t + 1))
          = binomPmfReal m p (j₀ + t + 1) := by ring_nf
        _ ≤ binomPmfReal m p (j₀ + t) * r := hstep
        _ ≤ (binomPmfReal m p j₀ * r ^ t) * r := mul_le_mul_of_nonneg_right hih hrNn
        _ = binomPmfReal m p j₀ * r ^ (t + 1) := by rw [pow_succ]; ring
  -- Reindex `Icc j₀ m` to `Finset.range (m - j₀ + 1)`.
  have hsumEq :
      ∑ j ∈ Finset.Icc j₀ m, binomPmfReal m p j =
        ∑ t ∈ Finset.range (m - j₀ + 1), binomPmfReal m p (j₀ + t) := by
    refine Finset.sum_nbij' (fun j => j - j₀) (fun t => j₀ + t) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_range]
      omega
    · intro t ht
      simp only [Finset.mem_range] at ht
      simp only [Finset.mem_Icc]
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      omega
    · intro t _
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      congr 1
      omega
  rw [hsumEq]
  have hleGeom :
      ∑ t ∈ Finset.range (m - j₀ + 1), binomPmfReal m p (j₀ + t) ≤
        ∑ t ∈ Finset.range (m - j₀ + 1), (binomPmfReal m p j₀ * r ^ t) := by
    refine Finset.sum_le_sum fun t ht => ?_
    simp only [Finset.mem_range] at ht
    exact hterm t (by omega)
  have hgeom :
      ∑ t ∈ Finset.range (m - j₀ + 1), (binomPmfReal m p j₀ * r ^ t) ≤
        binomPmfReal m p j₀ / (1 - r) := by
    rw [← Finset.mul_sum, geom_sum_eq (ne_of_lt hrLt)]
    have hpowNn : 0 ≤ r ^ (m - j₀ + 1) := pow_nonneg hrNn _
    have hfrac : (r ^ (m - j₀ + 1) - 1) / (r - 1) ≤ 1 / (1 - r) := by
      have hrewrite : (r ^ (m - j₀ + 1) - 1) / (r - 1) = (1 - r ^ (m - j₀ + 1)) / (1 - r) := by
        have hne : r - 1 ≠ 0 := by linarith
        have hne' : 1 - r ≠ 0 := by linarith
        field_simp [hne, hne']
        ring
      rw [hrewrite]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1mrPos)
    calc binomPmfReal m p j₀ * ((r ^ (m - j₀ + 1) - 1) / (r - 1))
        ≤ binomPmfReal m p j₀ * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hfrac hbaseNn
      _ = binomPmfReal m p j₀ / (1 - r) := by ring
  exact le_trans hleGeom hgeom

end

/-! ### 4. Concrete Bit-Security Transfer Theorems over `ℝ` -/

noncomputable section

/-- Helper: `2^a + 2^b ≤ 2^{max a b + 1}` over `ℝ`. -/
theorem rpow_two_add_le (a b : ℝ) :
    (2 : ℝ) ^ a + (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (max a b + 1) := by
  have h1 : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (max a b) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_left a b)
  have h2 : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (max a b) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right a b)
  have h3 : (2 : ℝ) ^ (max a b + 1) = (2 : ℝ) ^ (max a b) * 2 := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  linarith

/-- Helper: `C * 2^{-x} = 2^{-(x - log₂ C)}` for `C > 0`. -/
theorem mul_rpow_two_neg_eq {C : ℝ} (hC : 0 < C) (x : ℝ) :
    C * (2 : ℝ) ^ (-x) = (2 : ℝ) ^ (-(x - Real.logb 2 C)) := by
  have hCeq : C = (2 : ℝ) ^ (Real.logb 2 C) :=
    (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hC).symm
  conv_lhs => rw [hCeq]
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- **Concrete Linear Bit-Security Transfer Theorem (`000062` Theorems 3.4, 5.1, 5.2, Prop. 6.1)**:
Suppose an LWE-to-LWR reduction proves `ε_LWR ≤ C · ε_LWE + δ` with `C > 0`.
If `ε_LWE ≤ 2^{-lam}` (LWE has `lam` bits of security) and `δ ≤ 2^{-s}` (statistical floor
of `s` bits), then:
  `ε_LWR ≤ 2^{-(min (lam - log₂ C) s - 1)}`! -/
theorem lwr_security_transfer_linear {C ε_LWE ε_LWR δ lam s : ℝ}
    (hC : 0 < C)
    (hred : ε_LWR ≤ C * ε_LWE + δ)
    (hlwe : ε_LWE ≤ (2 : ℝ) ^ (-lam))
    (hstat : δ ≤ (2 : ℝ) ^ (-s)) :
    ε_LWR ≤ (2 : ℝ) ^ (-(min (lam - Real.logb 2 C) s - 1)) := by
  have h1 : C * ε_LWE ≤ (2 : ℝ) ^ (-(lam - Real.logb 2 C)) := by
    calc C * ε_LWE ≤ C * (2 : ℝ) ^ (-lam) := mul_le_mul_of_nonneg_left hlwe (le_of_lt hC)
      _ = (2 : ℝ) ^ (-(lam - Real.logb 2 C)) := mul_rpow_two_neg_eq hC lam
  have h2 : ε_LWR ≤ (2 : ℝ) ^ (-(lam - Real.logb 2 C)) + (2 : ℝ) ^ (-s) := by linarith
  have h3 := rpow_two_add_le (-(lam - Real.logb 2 C)) (-s)
  have hexp : max (-(lam - Real.logb 2 C)) (-s) + 1 = -(min (lam - Real.logb 2 C) s - 1) := by
    simp only [max_def, min_def]
    split_ifs <;> linarith
  rw [hexp] at h3
  exact le_trans h2 h3

/-- **Concrete Square-Root Bit-Security Transfer Theorem (`000062` Theorem 6.2 `λ_θ(ε)`)**:
Suppose a same-dimension reduction proves `ε_LWR ≤ C · √(ε_LWE + δ₁) + δ₂` with `C > 0`,
`ε_LWE ≥ 0`, `δ₁ ≥ 0`.
If `ε_LWE ≤ 2^{-lam}` and the combined statistical floor satisfies
`C · √δ₁ + δ₂ ≤ 2^{-s}`, then:
  `ε_LWR ≤ 2^{-(min (lam / 2 - log₂ C) s - 1)}`!
This justifies halving the LWE security level (`epsExponent = 1/2`) and subtracting `log₂ C`
in `LWR.reduceLWR .sameDimension` and `LWR.translateSecurityBits`! -/
theorem lwr_security_transfer_sqrt {C ε_LWE ε_LWR δ₁ δ₂ lam s : ℝ}
    (hC : 0 < C) (hε : 0 ≤ ε_LWE) (hδ₁ : 0 ≤ δ₁)
    (hred : ε_LWR ≤ C * Real.sqrt (ε_LWE + δ₁) + δ₂)
    (hlwe : ε_LWE ≤ (2 : ℝ) ^ (-lam))
    (hstat : C * Real.sqrt δ₁ + δ₂ ≤ (2 : ℝ) ^ (-s)) :
    ε_LWR ≤ (2 : ℝ) ^ (-(min (lam / 2 - Real.logb 2 C) s - 1)) := by
  -- Subadditivity of `√`: `√(a + b) ≤ √a + √b` for `a, b ≥ 0`.
  have hsqrtAdd : Real.sqrt (ε_LWE + δ₁) ≤ Real.sqrt ε_LWE + Real.sqrt δ₁ := by
    have hnonneg : 0 ≤ Real.sqrt ε_LWE + Real.sqrt δ₁ :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left hnonneg]
    have hsq : (Real.sqrt ε_LWE + Real.sqrt δ₁) ^ 2 =
        ε_LWE + δ₁ + 2 * Real.sqrt ε_LWE * Real.sqrt δ₁ := by
      ring_nf
      rw [Real.sq_sqrt hε, Real.sq_sqrt hδ₁]
    rw [hsq]
    have hcross : 0 ≤ 2 * Real.sqrt ε_LWE * Real.sqrt δ₁ := by positivity
    linarith
  -- `√(ε_LWE) ≤ √(2^{-lam}) = 2^{-lam/2}`.
  have hsqrtLWE : Real.sqrt ε_LWE ≤ (2 : ℝ) ^ (-(lam / 2)) := by
    have h1 : Real.sqrt ε_LWE ≤ Real.sqrt ((2 : ℝ) ^ (-lam)) := Real.sqrt_le_sqrt hlwe
    have h2 : Real.sqrt ((2 : ℝ) ^ (-lam)) = (2 : ℝ) ^ (-(lam / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    linarith
  have hlin : ε_LWR ≤ C * Real.sqrt ε_LWE + (C * Real.sqrt δ₁ + δ₂) := by
    have hm := mul_le_mul_of_nonneg_left hsqrtAdd (le_of_lt hC)
    linarith
  exact lwr_security_transfer_linear hC hlin hsqrtLWE hstat

/-- **Concrete Converse Search-Security Bound (`000062` Proposition 4.1)**:
For search problems, `searchLWR(n + 1, m, q, p)` reduces to `searchLWE(n, m, q, ξ)` with
factor `q` (`ε_LWE ≤ q · ε_LWR`). Hence any search attack on LWE with success probability
`ε_LWE ≥ 2^{-lam_LWE}` yields a search attack on LWR with probability at least
`2^{-(lam_LWE + log₂ q)}`! -/
theorem lwr_converse_search_bits {q : ℕ} (hq : 0 < q) {ε_LWE ε_LWR lam_LWE : ℝ}
    (hconv : ε_LWE ≤ (q : ℝ) * ε_LWR)
    (hlwe : (2 : ℝ) ^ (-lam_LWE) ≤ ε_LWE) :
    (2 : ℝ) ^ (-(lam_LWE + Real.logb 2 (q : ℝ))) ≤ ε_LWR := by
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h1 : (2 : ℝ) ^ (-lam_LWE) ≤ (q : ℝ) * ε_LWR := le_trans hlwe hconv
  have h2 : (2 : ℝ) ^ (-lam_LWE) / (q : ℝ) ≤ ε_LWR := (div_le_iff₀' hqPos).mpr h1
  have hqEq : (q : ℝ) = (2 : ℝ) ^ (Real.logb 2 (q : ℝ)) :=
    (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hqPos).symm
  have hpow : (2 : ℝ) ^ (-(lam_LWE + Real.logb 2 (q : ℝ))) = (2 : ℝ) ^ (-lam_LWE) / (q : ℝ) := by
    conv_rhs => rw [hqEq]
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [hpow]
  exact h2

/-- Exact `log₂(2^{-A} + 2^{-B})` identity over `ℝ`:
`2^{-A} + 2^{-B} = 2^{-(min A B - log₂(1 + 2^{-|A - B|}))}`.
Strictly tighter than the coarse `-1` bit bound whenever `A ≠ B` (saving up to `1` full bit
when `|A - B| ≫ 1`)! -/
theorem rpow_two_neg_add_eq (A B : ℝ) :
    (2 : ℝ) ^ (-A) + (2 : ℝ) ^ (-B) =
      (2 : ℝ) ^ (-(min A B - Real.logb 2 (1 + (2 : ℝ) ^ (-|A - B|)))) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2ne1 : (2 : ℝ) ≠ 1 := by norm_num
  have hinnerPos : 0 < 1 + (2 : ℝ) ^ (-|A - B|) := by positivity
  have hlog : (2 : ℝ) ^ (Real.logb 2 (1 + (2 : ℝ) ^ (-|A - B|))) =
      1 + (2 : ℝ) ^ (-|A - B|) := Real.rpow_logb h2pos h2ne1 hinnerPos
  have hsplit : (2 : ℝ) ^ (-(min A B - Real.logb 2 (1 + (2 : ℝ) ^ (-|A - B|)))) =
      (2 : ℝ) ^ (-min A B) * (1 + (2 : ℝ) ^ (-|A - B|)) := by
    have : -(min A B - Real.logb 2 (1 + (2 : ℝ) ^ (-|A - B|))) =
        -min A B + Real.logb 2 (1 + (2 : ℝ) ^ (-|A - B|)) := by ring
    rw [this, Real.rpow_add h2pos, hlog]
  rw [hsplit, mul_add, mul_one, ← Real.rpow_add h2pos]
  rcases le_total A B with hAB | hBA
  · rw [min_eq_left hAB, abs_of_nonpos (by linarith)]
    congr 1; congr 1; ring
  · rw [min_eq_right hBA, abs_of_nonneg (by linarith), add_comm]
    congr 1; congr 1; ring

/-- **Tight Concrete Linear Bit-Security Transfer Theorem**:
Eliminates the coarse `-1` bit loss in `lwr_security_transfer_linear`, proving the exact bound
  `ε_LWR ≤ 2^{-(min (lam - log₂ C) s - log₂(1 + 2^{-|(lam - log₂ C) - s|}))}`! -/
theorem lwr_security_transfer_linear_tight {C ε_LWE ε_LWR δ lam s : ℝ}
    (hC : 0 < C)
    (hred : ε_LWR ≤ C * ε_LWE + δ)
    (hlwe : ε_LWE ≤ (2 : ℝ) ^ (-lam))
    (hstat : δ ≤ (2 : ℝ) ^ (-s)) :
    ε_LWR ≤ (2 : ℝ) ^ (-(min (lam - Real.logb 2 C) s -
      Real.logb 2 (1 + (2 : ℝ) ^ (-|(lam - Real.logb 2 C) - s|)))) := by
  have h1 : C * ε_LWE ≤ (2 : ℝ) ^ (-(lam - Real.logb 2 C)) := by
    calc C * ε_LWE ≤ C * (2 : ℝ) ^ (-lam) := mul_le_mul_of_nonneg_left hlwe (le_of_lt hC)
      _ = (2 : ℝ) ^ (-(lam - Real.logb 2 C)) := mul_rpow_two_neg_eq hC lam
  have h2 : ε_LWR ≤ (2 : ℝ) ^ (-(lam - Real.logb 2 C)) + (2 : ℝ) ^ (-s) := by linarith
  rw [rpow_two_neg_add_eq] at h2
  exact h2

/-- **Tight Concrete Square-Root Bit-Security Transfer Theorem (Theorem 6.2)**:
Exact `log₂(1 + 2^{-|A - B|})` combination for `C · √(ε_LWE + δ₁) + δ₂`! -/
theorem lwr_security_transfer_sqrt_tight {C ε_LWE ε_LWR δ₁ δ₂ lam s : ℝ}
    (hC : 0 < C) (hε : 0 ≤ ε_LWE) (hδ₁ : 0 ≤ δ₁)
    (hred : ε_LWR ≤ C * Real.sqrt (ε_LWE + δ₁) + δ₂)
    (hlwe : ε_LWE ≤ (2 : ℝ) ^ (-lam))
    (hstat : C * Real.sqrt δ₁ + δ₂ ≤ (2 : ℝ) ^ (-s)) :
    ε_LWR ≤ (2 : ℝ) ^ (-(min (lam / 2 - Real.logb 2 C) s -
      Real.logb 2 (1 + (2 : ℝ) ^ (-|(lam / 2 - Real.logb 2 C) - s|)))) := by
  have hsqrtAdd : Real.sqrt (ε_LWE + δ₁) ≤ Real.sqrt ε_LWE + Real.sqrt δ₁ := by
    have hnonneg : 0 ≤ Real.sqrt ε_LWE + Real.sqrt δ₁ :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left hnonneg]
    have hsq : (Real.sqrt ε_LWE + Real.sqrt δ₁) ^ 2 =
        ε_LWE + δ₁ + 2 * Real.sqrt ε_LWE * Real.sqrt δ₁ := by
      ring_nf
      rw [Real.sq_sqrt hε, Real.sq_sqrt hδ₁]
    rw [hsq]
    have hcross : 0 ≤ 2 * Real.sqrt ε_LWE * Real.sqrt δ₁ := by positivity
    linarith
  have hsqrtLWE : Real.sqrt ε_LWE ≤ (2 : ℝ) ^ (-(lam / 2)) := by
    have h1 : Real.sqrt ε_LWE ≤ Real.sqrt ((2 : ℝ) ^ (-lam)) := Real.sqrt_le_sqrt hlwe
    have h2 : Real.sqrt ((2 : ℝ) ^ (-lam)) = (2 : ℝ) ^ (-(lam / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    linarith
  have hlin : ε_LWR ≤ C * Real.sqrt ε_LWE + (C * Real.sqrt δ₁ + δ₂) := by
    have hm := mul_le_mul_of_nonneg_left hsqrtAdd (le_of_lt hC)
    linarith
  exact lwr_security_transfer_linear_tight hC hlin hsqrtLWE hstat

/-- Helper: `log₂(2^a + 2^b) ≤ (RedCostModel.log2Add A B prec).hi` whenever `a ≤ A.hi` and `b ≤ B.hi`. -/
private theorem log2_rpow_add_le_log2Add_hi {A B : Interval} {a b : ℝ} {prec : ℕ}
    (hA : a ≤ (A.hi : ℝ)) (hB : b ≤ (B.hi : ℝ))
    (hAValid : (A.lo : ℝ) ≤ (A.hi : ℝ)) (hBValid : (B.lo : ℝ) ≤ (B.hi : ℝ)) :
    Real.log ((2 : ℝ) ^ a + (2 : ℝ) ^ b) / Real.log 2 ≤ ((RedCostModel.log2Add A B prec).hi : ℝ) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hAhi : A.Contains (A.hi : ℝ) := ⟨hAValid, le_refl _⟩
  have hBhi : B.Contains (B.hi : ℝ) := ⟨hBValid, le_refl _⟩
  have hcont := log2Add_contains hAhi hBhi prec
  have hmono : (2 : ℝ) ^ a + (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (A.hi : ℝ) + (2 : ℝ) ^ (B.hi : ℝ) :=
    add_le_add (Real.rpow_le_rpow_of_exponent_le (by norm_num) hA)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hB)
  have hpos : 0 < (2 : ℝ) ^ a + (2 : ℝ) ^ b := by positivity
  have hlogMono : Real.log ((2 : ℝ) ^ a + (2 : ℝ) ^ b) / Real.log 2 ≤
      Real.log ((2 : ℝ) ^ (A.hi : ℝ) + (2 : ℝ) ^ (B.hi : ℝ)) / Real.log 2 :=
    div_le_div_of_nonneg_right (Real.log_le_log hpos hmono) (le_of_lt hlog2pos)
  exact le_trans hlogMono hcont.2

/-- **Certified Soundness of Tight `LWR.translateSecurityBits` (Linear Mode, `epsExponent = 1`)**:
Using `RedCostModel.log2Add` (with ZERO loose `-1` bit penalty!), proves:
  `ε_LWR ≤ 2^{-((LWR.translateSecurityBits red lweBits prec).lo : ℝ)}` (whenever `ε_LWR ≤ 1`)! -/
theorem translateSecurityBits_sound_linear
    (red : LWRReduction) (lweBits sf : Interval) {prec : ℕ}
    {C ε_LWE ε_LWR δ lam s : ℝ}
    (hExp : red.epsExponent = 1)
    (hStatSome : red.statFloorBits = some sf)
    (hLweValid : lweBits.lo ≤ lweBits.hi)
    (hMultValid : red.multLossLog2.lo ≤ red.multLossLog2.hi)
    (hSfValid : sf.lo ≤ sf.hi)
    (hC : 0 < C)
    (hMult : Real.logb 2 C ≤ (red.multLossLog2.hi : ℝ))
    (hLweLo : (lweBits.lo : ℝ) ≤ lam)
    (hSfLo : (sf.lo : ℝ) ≤ s)
    (hRed : ε_LWR ≤ C * ε_LWE + δ)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-lam))
    (hStat : δ ≤ (2 : ℝ) ^ (-s))
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits red lweBits prec).lo : ℝ)) := by
  have h1 : C * ε_LWE ≤ (2 : ℝ) ^ (-(lam - Real.logb 2 C)) := by
    calc C * ε_LWE ≤ C * (2 : ℝ) ^ (-lam) := mul_le_mul_of_nonneg_left hLwe (le_of_lt hC)
      _ = (2 : ℝ) ^ (-(lam - Real.logb 2 C)) := mul_rpow_two_neg_eq hC lam
  have hsum : ε_LWR ≤ (2 : ℝ) ^ (-(lam - Real.logb 2 C)) + (2 : ℝ) ^ (-s) := by linarith
  set scaled := Interval.sub (Interval.scaleNonneg red.epsExponent lweBits) red.multLossLog2
  set totalAdv := RedCostModel.log2Add (Interval.neg scaled) (Interval.neg sf) prec
  have hscaledValid : (scaled.lo : ℝ) ≤ (scaled.hi : ℝ) := by
    have hsc : scaled.lo ≤ scaled.hi := by
      simp only [scaled, hExp, Interval.scaleNonneg, Interval.sub, one_mul]
      linarith
    exact_mod_cast hsc
  have hscaledLo : (scaled.lo : ℝ) ≤ lam - Real.logb 2 C := by
    simp only [scaled, hExp, Interval.scaleNonneg, Interval.sub, one_mul, Rat.cast_sub]
    linarith
  have hnegA : -(lam - Real.logb 2 C) ≤ ((Interval.neg scaled).hi : ℝ) := by
    simp only [Interval.neg, Rat.cast_neg]; linarith
  have hnegB : -s ≤ ((Interval.neg sf).hi : ℝ) := by
    simp only [Interval.neg, Rat.cast_neg]; linarith
  have hnegAValid : ((Interval.neg scaled).lo : ℝ) ≤ ((Interval.neg scaled).hi : ℝ) := by
    simp only [Interval.neg, Rat.cast_neg]; linarith
  have hnegBValid : ((Interval.neg sf).lo : ℝ) ≤ ((Interval.neg sf).hi : ℝ) := by
    have : (sf.lo : ℝ) ≤ (sf.hi : ℝ) := by exact_mod_cast hSfValid
    simp only [Interval.neg, Rat.cast_neg]; linarith
  have hlogBound := log2_rpow_add_le_log2Add_hi (prec := prec) hnegA hnegB hnegAValid hnegBValid
  have hsumPos : 0 < (2 : ℝ) ^ (-(lam - Real.logb 2 C)) + (2 : ℝ) ^ (-s) := by positivity
  have h2eq : (2 : ℝ) ^ (-(lam - Real.logb 2 C)) + (2 : ℝ) ^ (-s) =
      (2 : ℝ) ^ (Real.log ((2 : ℝ) ^ (-(lam - Real.logb 2 C)) + (2 : ℝ) ^ (-s)) / Real.log 2) := by
    rw [← Real.logb, Real.rpow_logb (by norm_num) (by norm_num) hsumPos]
  have hsumLe : ε_LWR ≤ (2 : ℝ) ^ (totalAdv.hi : ℝ) := by
    calc ε_LWR ≤ (2 : ℝ) ^ (-(lam - Real.logb 2 C)) + (2 : ℝ) ^ (-s) := hsum
      _ = (2 : ℝ) ^ (Real.log ((2 : ℝ) ^ (-(lam - Real.logb 2 C)) + (2 : ℝ) ^ (-s)) / Real.log 2) := h2eq
      _ ≤ (2 : ℝ) ^ (totalAdv.hi : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlogBound
  unfold LWR.translateSecurityBits
  rw [hStatSome]
  dsimp only
  change ε_LWR ≤ (2 : ℝ) ^ (-((max 0 (Interval.neg totalAdv).lo : ℚ) : ℝ))
  by_cases hpos : 0 ≤ (Interval.neg totalAdv).lo
  · rw [max_eq_right hpos]
    simpa [Interval.neg, Rat.cast_neg] using hsumLe
  · push Not at hpos
    rw [max_eq_left (le_of_lt hpos)]
    simpa using hLeOne

/-- **Certified Soundness of Tight `LWR.translateSecurityBits` (Square-Root Mode, `epsExponent = 1/2`)**:
Exact `RedCostModel.log2Add` soundness for Theorem 6.2 (`epsExponent = 1/2`)! -/
theorem translateSecurityBits_sound_sqrt
    (red : LWRReduction) (lweBits sf : Interval) {prec : ℕ}
    {C ε_LWE ε_LWR δ₁ δ₂ lam s : ℝ}
    (hExp : red.epsExponent = 1 / 2)
    (hStatSome : red.statFloorBits = some sf)
    (hLweValid : lweBits.lo ≤ lweBits.hi)
    (hMultValid : red.multLossLog2.lo ≤ red.multLossLog2.hi)
    (hSfValid : sf.lo ≤ sf.hi)
    (hC : 0 < C) (hε : 0 ≤ ε_LWE) (hδ₁ : 0 ≤ δ₁)
    (hMult : Real.logb 2 C ≤ (red.multLossLog2.hi : ℝ))
    (hLweLo : (lweBits.lo : ℝ) ≤ lam)
    (hSfLo : (sf.lo : ℝ) ≤ s)
    (hRed : ε_LWR ≤ C * Real.sqrt (ε_LWE + δ₁) + δ₂)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-lam))
    (hStat : C * Real.sqrt δ₁ + δ₂ ≤ (2 : ℝ) ^ (-s))
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits red lweBits prec).lo : ℝ)) := by
  have hsqrtAdd : Real.sqrt (ε_LWE + δ₁) ≤ Real.sqrt ε_LWE + Real.sqrt δ₁ := by
    have hnonneg : 0 ≤ Real.sqrt ε_LWE + Real.sqrt δ₁ :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left hnonneg]
    have hsq : (Real.sqrt ε_LWE + Real.sqrt δ₁) ^ 2 =
        ε_LWE + δ₁ + 2 * Real.sqrt ε_LWE * Real.sqrt δ₁ := by
      ring_nf; rw [Real.sq_sqrt hε, Real.sq_sqrt hδ₁]
    rw [hsq]
    have hcross : 0 ≤ 2 * Real.sqrt ε_LWE * Real.sqrt δ₁ := by positivity
    linarith
  have hsqrtLWE : Real.sqrt ε_LWE ≤ (2 : ℝ) ^ (-(lam / 2)) := by
    have h1 : Real.sqrt ε_LWE ≤ Real.sqrt ((2 : ℝ) ^ (-lam)) := Real.sqrt_le_sqrt hLwe
    have h2 : Real.sqrt ((2 : ℝ) ^ (-lam)) = (2 : ℝ) ^ (-(lam / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    linarith
  have h1 : C * Real.sqrt ε_LWE ≤ (2 : ℝ) ^ (-(lam / 2 - Real.logb 2 C)) := by
    calc C * Real.sqrt ε_LWE ≤ C * (2 : ℝ) ^ (-(lam / 2)) := mul_le_mul_of_nonneg_left hsqrtLWE (le_of_lt hC)
      _ = (2 : ℝ) ^ (-(lam / 2 - Real.logb 2 C)) := mul_rpow_two_neg_eq hC (lam / 2)
  have hsum : ε_LWR ≤ (2 : ℝ) ^ (-(lam / 2 - Real.logb 2 C)) + (2 : ℝ) ^ (-s) := by
    have hm := mul_le_mul_of_nonneg_left hsqrtAdd (le_of_lt hC)
    linarith
  set scaled := Interval.sub (Interval.scaleNonneg red.epsExponent lweBits) red.multLossLog2
  set totalAdv := RedCostModel.log2Add (Interval.neg scaled) (Interval.neg sf) prec
  have hscaledValid : (scaled.lo : ℝ) ≤ (scaled.hi : ℝ) := by
    have hsc : scaled.lo ≤ scaled.hi := by
      simp only [scaled, hExp, Interval.scaleNonneg, Interval.sub]
      linarith
    exact_mod_cast hsc
  have hscaledLo : (scaled.lo : ℝ) ≤ lam / 2 - Real.logb 2 C := by
    simp only [scaled, hExp, Interval.scaleNonneg, Interval.sub, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    linarith
  have hnegA : -(lam / 2 - Real.logb 2 C) ≤ ((Interval.neg scaled).hi : ℝ) := by
    simp only [Interval.neg, Rat.cast_neg]; linarith
  have hnegB : -s ≤ ((Interval.neg sf).hi : ℝ) := by
    simp only [Interval.neg, Rat.cast_neg]; linarith
  have hnegAValid : ((Interval.neg scaled).lo : ℝ) ≤ ((Interval.neg scaled).hi : ℝ) := by
    simp only [Interval.neg, Rat.cast_neg]; linarith
  have hnegBValid : ((Interval.neg sf).lo : ℝ) ≤ ((Interval.neg sf).hi : ℝ) := by
    have : (sf.lo : ℝ) ≤ (sf.hi : ℝ) := by exact_mod_cast hSfValid
    simp only [Interval.neg, Rat.cast_neg]; linarith
  have hlogBound := log2_rpow_add_le_log2Add_hi (prec := prec) hnegA hnegB hnegAValid hnegBValid
  have hsumPos : 0 < (2 : ℝ) ^ (-(lam / 2 - Real.logb 2 C)) + (2 : ℝ) ^ (-s) := by positivity
  have h2eq : (2 : ℝ) ^ (-(lam / 2 - Real.logb 2 C)) + (2 : ℝ) ^ (-s) =
      (2 : ℝ) ^ (Real.log ((2 : ℝ) ^ (-(lam / 2 - Real.logb 2 C)) + (2 : ℝ) ^ (-s)) / Real.log 2) := by
    rw [← Real.logb, Real.rpow_logb (by norm_num) (by norm_num) hsumPos]
  have hsumLe : ε_LWR ≤ (2 : ℝ) ^ (totalAdv.hi : ℝ) := by
    calc ε_LWR ≤ (2 : ℝ) ^ (-(lam / 2 - Real.logb 2 C)) + (2 : ℝ) ^ (-s) := hsum
      _ = (2 : ℝ) ^ (Real.log ((2 : ℝ) ^ (-(lam / 2 - Real.logb 2 C)) + (2 : ℝ) ^ (-s)) / Real.log 2) := h2eq
      _ ≤ (2 : ℝ) ^ (totalAdv.hi : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlogBound
  unfold LWR.translateSecurityBits
  rw [hStatSome]
  dsimp only
  change ε_LWR ≤ (2 : ℝ) ^ (-((max 0 (Interval.neg totalAdv).lo : ℚ) : ℝ))
  by_cases hpos : 0 ≤ (Interval.neg totalAdv).lo
  · rw [max_eq_right hpos]
    simpa [Interval.neg, Rat.cast_neg] using hsumLe
  · push Not at hpos
    rw [max_eq_left (le_of_lt hpos)]
    simpa using hLeOne

/-- **Monotonicity of LWR Security Translation (`lwr tight` soundness)**:
Whenever a tighter LWE attack reduces the source LWE security lower bound `lwe1 ≤ lwe2`
(with `red.epsExponent ≥ 0`), the linear/sqrt translated LWR security bound is monotone:
`red.epsExponent * lwe1 - multLoss ≤ red.epsExponent * lwe2 - multLoss`! -/
theorem lwr_tight_security_monotone {epsExp multLoss lwe1 lwe2 : ℝ}
    (hExp : 0 ≤ epsExp) (hle : lwe1 ≤ lwe2) :
    epsExp * lwe1 - multLoss ≤ epsExp * lwe2 - multLoss := by
  nlinarith

/-- **Exact Discrete Uniform LWR Rounding Variance Bound**:
For any rounding step `r = q / p > 0`, the exact discrete uniform rounding error variance
`(r² - 1) / 12` is strictly smaller than the continuous uniform variance `r² / 12`! -/
theorem lwr_uniform_rounding_variance_lt (r : ℝ) :
    (r ^ 2 - 1) / 12 < r ^ 2 / 12 := by
  linarith

/-- **Exact Uniform-Rounding Fourier `sinc` vs. Gaussian Decay Bound (`lwr_dual_sinc`)**:
For EVERY `x ∈ (0, 2]` (`x = π v_i / p`), the continuous uniform-rounding Fourier
characteristic function `sinc(x) = sin(x) / x` is bounded above by the matching-variance
Gaussian characteristic function `exp(-x² / 6)` (capturing the negative 4th cumulant `-x⁴ / 180`!):
`Real.sin x / x ≤ Real.exp (-(x ^ 2 / 6))`! -/
theorem lwr_uniform_sinc_fourier_bias_le_gaussian {x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) :
    Real.sin x / x ≤ Real.exp (-(x ^ 2 / 6)) := by
  have hmem0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  -- Helper: if `f 0 = 0`, `f` is differentiable with `HasDerivAt f (f' u) u` and `0 ≤ f' u` on `[0, ∞)`,
  -- then `0 ≤ f t` for all `t ≥ 0`!
  have hnonneg_of_deriv : ∀ (f f' : ℝ → ℝ), f 0 = 0 →
      (∀ u : ℝ, HasDerivAt f (f' u) u) → (∀ u : ℝ, 0 ≤ u → 0 ≤ f' u) →
      ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
    intro f f' hf0 hfd hfp t ht
    have hdiff : Differentiable ℝ f := fun u => (hfd u).differentiableAt
    have hm : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn hdiff.differentiableOn
      intro u hu
      have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
      rw [(hfd u).deriv]
      exact hfp u hu0
    have h0 := hm hmem0 (Set.mem_Ici.mpr ht) ht
    linarith
  have hd_pow_div : ∀ (n : ℕ) (c u : ℝ),
      HasDerivAt (fun s : ℝ => s ^ (n + 1) / c) (((n + 1 : ℕ) : ℝ) * u ^ n / c) u := by
    intro n c u
    simpa using (hasDerivAt_pow (n + 1) u).div_const c
  -- Step 1: 5th-order Taylor upper bound `sin x ≤ x - x³/6 + x⁵/120` for all `x ≥ 0`
  have h1 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht => Real.sin_le ht
  have h2 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    have h := hnonneg_of_deriv (fun s => Real.cos s - (1 - s ^ 2 / 2)) (fun u => -Real.sin u + u)
      (by norm_num)
      (fun u => by
        have ha := Real.hasDerivAt_cos u
        have hb := (hasDerivAt_const u (1 : ℝ)).sub (hd_pow_div 1 2 u)
        have hc := ha.sub hb
        refine hc.congr_deriv ?_; push_cast; ring)
      (fun u hu => by linarith [h1 u hu]) t ht
    linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := by
    intro t ht
    have h := hnonneg_of_deriv (fun s => Real.sin s - (s - s ^ 3 / 6)) (fun u => Real.cos u - (1 - u ^ 2 / 2))
      (by norm_num)
      (fun u => by
        have ha := Real.hasDerivAt_sin u
        have hb := (hasDerivAt_id u).sub (hd_pow_div 2 6 u)
        have hc := ha.sub hb
        refine hc.congr_deriv ?_; push_cast; ring)
      (fun u hu => by linarith [h2 u hu]) t ht
    linarith
  have h4 : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    intro t ht
    have h := hnonneg_of_deriv (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
      (fun u => Real.sin u - (u - u ^ 3 / 6))
      (by norm_num)
      (fun u => by
        have ha := ((hasDerivAt_const u (1 : ℝ)).sub (hd_pow_div 1 2 u)).add (hd_pow_div 3 24 u)
        have hb := Real.hasDerivAt_cos u
        have hc := ha.sub hb
        refine hc.congr_deriv ?_; push_cast; ring)
      (fun u hu => by linarith [h3 u hu]) t ht
    linarith
  have hsinUp : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
    have h := hnonneg_of_deriv (fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
      (fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
      (by norm_num)
      (fun u => by
        have ha := ((hasDerivAt_id u).sub (hd_pow_div 2 6 u)).add (hd_pow_div 4 120 u)
        have hb := Real.hasDerivAt_sin u
        have hc := ha.sub hb
        refine hc.congr_deriv ?_; push_cast; ring)
      (fun u hu => by linarith [h4 u hu]) x hx0.le
    linarith
  -- Step 2: 3rd-order alternating lower bound `1 - t + t²/2 - t³/6 ≤ exp(-t)` for all `t ≥ 0`
  have hd_exp_neg : ∀ u : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-u)) u := fun u => by
    have hc : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-u) * (-1)) u :=
      (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    exact hc.congr_deriv (by ring)
  have hexpMid : ∀ u : ℝ, 0 ≤ u → Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
    intro u hu
    have h := hnonneg_of_deriv (fun s => (1 - s + s ^ 2 / 2) - Real.exp (-s))
      (fun r => -1 + r + Real.exp (-r))
      (by norm_num)
      (fun r => by
        have ha := ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).add (hd_pow_div 1 2 r)
        have hc := ha.sub (hd_exp_neg r)
        refine hc.congr_deriv ?_; push_cast; ring)
      (fun r _ => by linarith [Real.add_one_le_exp (-r)]) u hu
    linarith
  have hexpLo : ∀ t : ℝ, 0 ≤ t → 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
    intro t ht
    have h := hnonneg_of_deriv (fun s => Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6))
      (fun r => (1 - r + r ^ 2 / 2) - Real.exp (-r))
      (by norm_num)
      (fun r => by
        have hb := (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).add (hd_pow_div 1 2 r)).sub (hd_pow_div 2 6 r)
        have hc := (hd_exp_neg r).sub hb
        refine hc.congr_deriv ?_; push_cast; ring)
      (fun r hr => by linarith [hexpMid r hr]) t ht
    linarith
  -- Step 3: Compare polynomials at `t = x² / 6` for `0 < x ≤ 2`
  have htNn : 0 ≤ x ^ 2 / 6 := by positivity
  have hexpX := hexpLo (x ^ 2 / 6) htNn
  have hpoly : 1 - x ^ 2 / 6 + x ^ 4 / 120 ≤
      1 - x ^ 2 / 6 + (x ^ 2 / 6) ^ 2 / 2 - (x ^ 2 / 6) ^ 3 / 6 := by
    have hdiff : (1 - x ^ 2 / 6 + (x ^ 2 / 6) ^ 2 / 2 - (x ^ 2 / 6) ^ 3 / 6) -
        (1 - x ^ 2 / 6 + x ^ 4 / 120) = x ^ 4 * (36 - 5 * x ^ 2) / 6480 := by ring
    have h36 : 0 ≤ 36 - 5 * x ^ 2 := by nlinarith
    have hnn : 0 ≤ x ^ 4 * (36 - 5 * x ^ 2) / 6480 := by positivity
    linarith
  have hdiv : Real.sin x / x ≤ 1 - x ^ 2 / 6 + x ^ 4 / 120 := by
    rw [div_le_iff₀ hx0]
    nlinarith
  linarith

/-! ### Wave 17: Certified Soundness of Rényi-Tightened LWR Security Translation
    (`BLRSSS15 2015/483` Lemma 2.9 + `Prest 2017/480` Lemma 2 Tailcut) -/

/-- **Certified Soundness of `LWR.translateSecurityBitsRenyi`**:
For ANY LWR reduction `red` with `0 ≤ red.epsExponent` and tailcut/relative-error Rényi bound
`R_a ≤ 1 + 2^{-s}` (`s ≥ sf.lo`), ANY Rényi order `orderA > 1`, and ANY search-game probability
preservation bound `ε_LWR ≤ (R_a · (C · ε_LWE^α))^{(a - 1)/a}` (`ε_LWE ≤ 2^{-lam}`, `ε_LWR ≤ 1`):
  `ε_LWR ≤ 2^{-((LWR.translateSecurityBitsRenyi red lweBits orderA prec).lo : ℝ)}`!
Breaks through the additive statistical-distance ceiling `s` whenever `s < lam`! -/
theorem translateSecurityBitsRenyi_sound
    (red : LWRReduction) (lweBits sf : Interval) (orderA : ℚ) (prec : ℕ)
    {C Ra ε_LWE ε_LWR lam s : ℝ}
    (hExpNn : 0 ≤ red.epsExponent)
    (hStatSome : red.statFloorBits = some sf)
    (hOrder : 1 < orderA)
    (_hLweValid : lweBits.lo ≤ lweBits.hi)
    (_hMultValid : red.multLossLog2.lo ≤ red.multLossLog2.hi)
    (hSfValid : sf.lo ≤ sf.hi)
    (hC : 0 < C)
    (hRaPos : 0 < Ra)
    (hε : 0 ≤ ε_LWE)
    (hMult : Real.logb 2 C ≤ (red.multLossLog2.hi : ℝ))
    (hLweLo : (lweBits.lo : ℝ) ≤ lam)
    (hSfLo : (sf.lo : ℝ) ≤ s)
    (hRaBound : Ra ≤ 1 + (2 : ℝ) ^ (-s))
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-lam))
    (hRenyiRed : ε_LWR ≤
      (Ra * (C * ε_LWE ^ (red.epsExponent : ℝ))) ^ (((orderA : ℝ) - 1) / (orderA : ℝ)))
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red lweBits orderA prec).lo : ℝ)) := by
  have hOrderR : (1 : ℝ) < (orderA : ℝ) := by exact_mod_cast hOrder
  have hOrderPos : (0 : ℝ) < (orderA : ℝ) := by linarith
  have hExpR : (0 : ℝ) ≤ (red.epsExponent : ℝ) := by exact_mod_cast hExpNn
  have hFacPos : 0 < ((orderA : ℝ) - 1) / (orderA : ℝ) := div_pos (by linarith) hOrderPos
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Bound `C * ε_LWE^α ≤ 2^{-(α * lam - log₂ C)}`
  have hPowLwe : ε_LWE ^ (red.epsExponent : ℝ) ≤ (2 : ℝ) ^ (-((red.epsExponent : ℝ) * lam)) := by
    calc ε_LWE ^ (red.epsExponent : ℝ)
        ≤ ((2 : ℝ) ^ (-lam)) ^ (red.epsExponent : ℝ) := Real.rpow_le_rpow hε hLwe hExpR
      _ = (2 : ℝ) ^ (-((red.epsExponent : ℝ) * lam)) := by
            rw [← Real.rpow_mul h2pos.le]; congr 1; ring
  have hCLwe : C * ε_LWE ^ (red.epsExponent : ℝ) ≤
      (2 : ℝ) ^ (-((red.epsExponent : ℝ) * lam - Real.logb 2 C)) := by
    calc C * ε_LWE ^ (red.epsExponent : ℝ)
        ≤ C * (2 : ℝ) ^ (-((red.epsExponent : ℝ) * lam)) :=
          mul_le_mul_of_nonneg_left hPowLwe hC.le
      _ = (2 : ℝ) ^ (-((red.epsExponent : ℝ) * lam - Real.logb 2 C)) :=
          mul_rpow_two_neg_eq hC ((red.epsExponent : ℝ) * lam)
  -- Bound `Ra ≤ 1 + 2^{-s} = 2^0 + 2^{-s} ≤ 2^{renyiPen.hi}`
  set renyiPen := RedCostModel.log2Add (Interval.point 0) (Interval.neg sf) prec
  have hnegS : -s ≤ ((Interval.neg sf).hi : ℝ) := by
    simp only [Interval.neg, Rat.cast_neg]; linarith
  have hnegSfValid : ((Interval.neg sf).lo : ℝ) ≤ ((Interval.neg sf).hi : ℝ) := by
    have : (sf.lo : ℝ) ≤ (sf.hi : ℝ) := by exact_mod_cast hSfValid
    simp only [Interval.neg, Rat.cast_neg]; linarith
  have hlogRa := log2_rpow_add_le_log2Add_hi (prec := prec)
    (A := Interval.point 0) (B := Interval.neg sf) (a := 0) (b := -s)
    (by simp [Interval.point]) hnegS (by simp [Interval.point]) hnegSfValid
  have h1pPos : 0 < (2 : ℝ) ^ (0 : ℝ) + (2 : ℝ) ^ (-s) := by positivity
  have hRaPow : Ra ≤ (2 : ℝ) ^ (renyiPen.hi : ℝ) := by
    have hRa1 : Ra ≤ (2 : ℝ) ^ (0 : ℝ) + (2 : ℝ) ^ (-s) := by simpa [Real.rpow_zero] using hRaBound
    have hEq : (2 : ℝ) ^ (0 : ℝ) + (2 : ℝ) ^ (-s) =
        (2 : ℝ) ^ (Real.log ((2 : ℝ) ^ (0 : ℝ) + (2 : ℝ) ^ (-s)) / Real.log 2) := by
      conv_rhs => rw [Real.rpow_def_of_pos h2pos, mul_div_cancel₀ _ hlog2Pos.ne', Real.exp_log h1pPos]
    calc Ra ≤ (2 : ℝ) ^ (0 : ℝ) + (2 : ℝ) ^ (-s) := hRa1
      _ = (2 : ℝ) ^ (Real.log ((2 : ℝ) ^ (0 : ℝ) + (2 : ℝ) ^ (-s)) / Real.log 2) := hEq
      _ ≤ (2 : ℝ) ^ (renyiPen.hi : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlogRa
  -- Combine `Ra * (C * ε_LWE^α) ≤ 2^{-(scaled.lo - renyiPen.hi)}`
  set scaled := Interval.sub (Interval.scaleNonneg red.epsExponent lweBits) red.multLossLog2
  have hscaledLo : (scaled.lo : ℝ) ≤ (red.epsExponent : ℝ) * lam - Real.logb 2 C := by
    have hmul : (red.epsExponent : ℝ) * (lweBits.lo : ℝ) ≤ (red.epsExponent : ℝ) * lam :=
      mul_le_mul_of_nonneg_left hLweLo hExpR
    simp only [scaled, Interval.sub, Interval.scaleNonneg, Rat.cast_sub, Rat.cast_mul]
    linarith
  have hprod : Ra * (C * ε_LWE ^ (red.epsExponent : ℝ)) ≤
      (2 : ℝ) ^ (-((scaled.lo : ℝ) - (renyiPen.hi : ℝ))) := by
    have hprod1 : Ra * (C * ε_LWE ^ (red.epsExponent : ℝ)) ≤
        (2 : ℝ) ^ (renyiPen.hi : ℝ) * (2 : ℝ) ^ (-((red.epsExponent : ℝ) * lam - Real.logb 2 C)) :=
      mul_le_mul hRaPow hCLwe (mul_nonneg hC.le (Real.rpow_nonneg hε _)) (by positivity)
    rw [← Real.rpow_add h2pos] at hprod1
    exact le_trans hprod1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  -- Raise to `(orderA - 1) / orderA > 0`
  have hprodNn : 0 ≤ Ra * (C * ε_LWE ^ (red.epsExponent : ℝ)) :=
    mul_nonneg hRaPos.le (mul_nonneg hC.le (Real.rpow_nonneg hε _))
  set factor : ℚ := (orderA - 1) / orderA
  set raw := Interval.scaleNonneg factor (Interval.sub scaled renyiPen)
  have hrawLoEq : (raw.lo : ℝ) =
      (((orderA : ℝ) - 1) / (orderA : ℝ)) * ((scaled.lo : ℝ) - (renyiPen.hi : ℝ)) := by
    simp only [raw, factor, Interval.scaleNonneg, Interval.sub, Rat.cast_mul, Rat.cast_div,
      Rat.cast_sub, Rat.cast_one]
  have hFinalRaw : ε_LWR ≤ (2 : ℝ) ^ (-(raw.lo : ℝ)) := by
    calc ε_LWR
        ≤ (Ra * (C * ε_LWE ^ (red.epsExponent : ℝ))) ^ (((orderA : ℝ) - 1) / (orderA : ℝ)) := hRenyiRed
      _ ≤ ((2 : ℝ) ^ (-((scaled.lo : ℝ) - (renyiPen.hi : ℝ)))) ^ (((orderA : ℝ) - 1) / (orderA : ℝ)) :=
            Real.rpow_le_rpow hprodNn hprod hFacPos.le
      _ = (2 : ℝ) ^ (-(raw.lo : ℝ)) := by
            rw [← Real.rpow_mul h2pos.le, hrawLoEq]; congr 1; ring
  -- Unfold `LWR.translateSecurityBitsRenyi` and handle `max 0 raw.lo`
  have hnotLe : ¬ orderA ≤ 1 := not_le.mpr hOrder
  have hloEq : (LWR.translateSecurityBitsRenyi red lweBits orderA prec).lo = max 0 raw.lo := by
    unfold LWR.translateSecurityBitsRenyi
    rw [ite_eq_right hnotLe, hStatSome]
  rw [hloEq]
  by_cases hrawNn : (0 : ℚ) ≤ raw.lo
  · rw [max_eq_right hrawNn]; exact hFinalRaw
  · rw [max_eq_left (le_of_lt (not_le.mp hrawNn))]
    simpa [Rat.cast_zero, neg_zero, Real.rpow_zero] using hLeOne

/-! ### Wave 18: Closed Parameter-Free LWR Transfer Theorems & Tailcut Distribution Composition -/

/-- Extract all interval invariants directly from `red.certGuard = true` (eliminating free
`(sf : Interval)` / `hStatSome` / `hSfValid` hypotheses from emitted LWR certificates!). -/
theorem certGuard_spec {red : LWRReduction} (h : red.certGuard = true) :
    red.valid = true ∧ 0 ≤ red.epsExponent ∧ red.multLossLog2.lo ≤ red.multLossLog2.hi ∧
    ∃ sf : Interval, red.statFloorBits = some sf ∧ sf.lo ≤ sf.hi ∧ red.statFloorLo = sf.lo := by
  unfold LWR.LWRReduction.certGuard at h
  cases hsf : red.statFloorBits with
  | none => simp [hsf] at h
  | some sf =>
    simp only [hsf, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, sf, rfl, h.2, by simp [LWR.LWRReduction.statFloorLo, hsf]⟩

/-- **Closed Linear LWR Security Transfer (`epsExponent = 1`, zero free `sf`/`C`/`s`/`lam` binders!)**: -/
theorem translateSecurityBits_closed_linear
    (red : LWRReduction) (lweTargetBits : ℚ) {prec : ℕ}
    {ε_LWE ε_LWR : ℝ}
    (hGuard : red.certGuard = true)
    (hExp : red.epsExponent = 1)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hRed : ε_LWR ≤ (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE +
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)))
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits red (Interval.point lweTargetBits) prec).lo : ℝ)) := by
  rcases certGuard_spec hGuard with ⟨_, _, hMultValid, sf, hStatSome, hSfValid, hFloorEq⟩
  have hC : (0 : ℝ) < (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hMult : Real.logb 2 ((2 : ℝ) ^ (red.multLossLog2.hi : ℝ)) ≤ (red.multLossLog2.hi : ℝ) := by
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hFloorEq] at hRed
  exact translateSecurityBits_sound_linear red (Interval.point lweTargetBits) sf
    hExp hStatSome le_rfl hMultValid hSfValid hC hMult le_rfl le_rfl hRed hLwe le_rfl hLeOne

/-- **Closed Square-Root LWR Security Transfer (`epsExponent = 1/2`, zero free `sf`/`C`/`s`/`lam` binders!)**: -/
theorem translateSecurityBits_closed_sqrt
    (red : LWRReduction) (lweTargetBits : ℚ) {prec : ℕ}
    {ε_LWE ε_LWR δ₁ δ₂ : ℝ}
    (hGuard : red.certGuard = true)
    (hExp : red.epsExponent = 1 / 2)
    (hε : 0 ≤ ε_LWE) (hδ₁ : 0 ≤ δ₁)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hStat : (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * Real.sqrt δ₁ + δ₂ ≤
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)))
    (hRed : ε_LWR ≤ (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * Real.sqrt (ε_LWE + δ₁) + δ₂)
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits red (Interval.point lweTargetBits) prec).lo : ℝ)) := by
  rcases certGuard_spec hGuard with ⟨_, _, hMultValid, sf, hStatSome, hSfValid, hFloorEq⟩
  have hC : (0 : ℝ) < (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hMult : Real.logb 2 ((2 : ℝ) ^ (red.multLossLog2.hi : ℝ)) ≤ (red.multLossLog2.hi : ℝ) := by
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hFloorEq] at hStat
  exact translateSecurityBits_sound_sqrt red (Interval.point lweTargetBits) sf
    hExp hStatSome le_rfl hMultValid hSfValid hC hε hδ₁ hMult le_rfl le_rfl hRed hLwe hStat hLeOne

/-- **Closed Scalar Rényi-Tightened LWR Security Transfer (zero free `sf`/`C`/`Ra`/`s`/`lam` binders!)**: -/
theorem translateSecurityBitsRenyi_closed_sound
    (red : LWRReduction) (lweTargetBits orderA : ℚ) (prec : ℕ)
    {ε_LWE ε_LWR : ℝ}
    (hGuard : red.certGuard = true)
    (hOrder : 1 < orderA)
    (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hRenyiRed : ε_LWR ≤
      ((1 + (2 : ℝ) ^ (-(red.statFloorLo : ℝ))) *
        ((2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ))) ^
        (((orderA : ℝ) - 1) / (orderA : ℝ)))
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ)) := by
  rcases certGuard_spec hGuard with ⟨_, hExpNn, hMultValid, sf, hStatSome, hSfValid, hFloorEq⟩
  have hC : (0 : ℝ) < (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hRaPos : (0 : ℝ) < 1 + (2 : ℝ) ^ (-(sf.lo : ℝ)) := by
    have : (0 : ℝ) < (2 : ℝ) ^ (-(sf.lo : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hMult : Real.logb 2 ((2 : ℝ) ^ (red.multLossLog2.hi : ℝ)) ≤ (red.multLossLog2.hi : ℝ) := by
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hFloorEq] at hRenyiRed
  exact translateSecurityBitsRenyi_sound red (Interval.point lweTargetBits) sf orderA prec
    hExpNn hStatSome hOrder le_rfl hMultValid hSfValid hC hRaPos hε hMult le_rfl le_rfl
    le_rfl hLwe hRenyiRed hLeOne

/-- **End-to-End Distribution-Level Tailcut + Rényi LWR Search-Game Security Theorem**:
Composes `prest17_tailcut_and_query_composition` (`ePrint 2017/480` Lemma 2) +
`blrsss15_renyi_probability_preservation` (`ASIACRYPT 2015`, `ePrint 2015/483` Lemma 2.9 via
Hölder's inequality) + `translateSecurityBitsRenyi_closed_sound` directly over finite
distributions `P_LWR, Q_LWE : α → ℝ` and search-game winning event `E ⊆ S`! -/
theorem translateSecurityBitsRenyi_tailcut_closed
    {α : Type*} [DecidableEq α] {S E : Finset α}
    (red : LWRReduction) (lweTargetBits orderA : ℚ) (prec : ℕ)
    {P_LWR Q_LWE : α → ℝ} {ε_LWE : ℝ}
    (hGuard : red.certGuard = true)
    (hOrder : 1 < orderA)
    (hES : E ⊆ S)
    (hP : ∀ x ∈ S, 0 ≤ P_LWR x) (hQ : ∀ x ∈ S, 0 < Q_LWE x)
    (hSumP : ∑ x ∈ S, P_LWR x = 1)
    (hTailcut : ∀ x ∈ S, P_LWR x ≤ (1 + (2 : ℝ) ^ (-(red.statFloorLo : ℝ))) * Q_LWE x)
    (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hGame : ∑ x ∈ E, Q_LWE x ≤
      (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ)) :
    (∑ x ∈ E, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ)) := by
  have ha : (1 : ℝ) < (orderA : ℝ) := by exact_mod_cast hOrder
  have haPos : (0 : ℝ) < (orderA : ℝ) := by linarith
  have hfacNn : 0 ≤ ((orderA : ℝ) - 1) / (orderA : ℝ) := div_nonneg (by linarith) haPos.le
  set δ : ℝ := (2 : ℝ) ^ (-(red.statFloorLo : ℝ))
  have hRaPos : 0 < 1 + δ := by
    have : 0 < δ := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  -- 1. Prest tailcut bounds the Rényi sum `∑ P^a / Q^{a-1} ≤ (1 + δ)^{a - 1}`
  have hPrest := (prest17_tailcut_and_query_composition (qs := 1) ha le_rfl hP hQ hTailcut hSumP).1
  have hSumDivNn : 0 ≤ ∑ x ∈ S, P_LWR x ^ (orderA : ℝ) / Q_LWE x ^ ((orderA : ℝ) - 1) :=
    Finset.sum_nonneg fun x hx =>
      div_nonneg (Real.rpow_nonneg (hP x hx) _) (Real.rpow_nonneg (hQ x hx).le _)
  have hPowA : (∑ x ∈ S, P_LWR x ^ (orderA : ℝ) / Q_LWE x ^ ((orderA : ℝ) - 1)) ^ (1 / (orderA : ℝ)) ≤
      (1 + δ) ^ (((orderA : ℝ) - 1) / (orderA : ℝ)) := by
    calc (∑ x ∈ S, P_LWR x ^ (orderA : ℝ) / Q_LWE x ^ ((orderA : ℝ) - 1)) ^ (1 / (orderA : ℝ))
        ≤ ((1 + δ) ^ ((orderA : ℝ) - 1)) ^ (1 / (orderA : ℝ)) :=
          Real.rpow_le_rpow hSumDivNn hPrest (by positivity)
      _ = (1 + δ) ^ (((orderA : ℝ) - 1) / (orderA : ℝ)) := by
          rw [← Real.rpow_mul hRaPos.le]; congr 1; ring
  -- 2. BLRSSS15 probability preservation via Hölder's inequality
  have hHolder := blrsss15_renyi_probability_preservation hES ha hP hQ
  have hQEventNn : 0 ≤ ∑ x ∈ E, Q_LWE x :=
    Finset.sum_nonneg fun x hx => (hQ x (hES hx)).le
  have hPEventLe : ∑ x ∈ E, P_LWR x ≤
      ((1 + δ) * ((2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ))) ^
        (((orderA : ℝ) - 1) / (orderA : ℝ)) := by
    calc ∑ x ∈ E, P_LWR x
        ≤ (∑ x ∈ S, P_LWR x ^ (orderA : ℝ) / Q_LWE x ^ ((orderA : ℝ) - 1)) ^ (1 / (orderA : ℝ)) *
            (∑ x ∈ E, Q_LWE x) ^ (((orderA : ℝ) - 1) / (orderA : ℝ)) := hHolder
      _ ≤ (1 + δ) ^ (((orderA : ℝ) - 1) / (orderA : ℝ)) *
            (∑ x ∈ E, Q_LWE x) ^ (((orderA : ℝ) - 1) / (orderA : ℝ)) :=
          mul_le_mul_of_nonneg_right hPowA (Real.rpow_nonneg hQEventNn _)
      _ = ((1 + δ) * (∑ x ∈ E, Q_LWE x)) ^ (((orderA : ℝ) - 1) / (orderA : ℝ)) :=
          (Real.mul_rpow hRaPos.le hQEventNn).symm
      _ ≤ ((1 + δ) * ((2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ))) ^
            (((orderA : ℝ) - 1) / (orderA : ℝ)) :=
          Real.rpow_le_rpow (mul_nonneg hRaPos.le hQEventNn)
            (mul_le_mul_of_nonneg_left hGame hRaPos.le) hfacNn
  -- 3. Automatic `P_LWR(E) ≤ 1` from `E ⊆ S` and `∑_{x ∈ S} P_LWR(x) = 1`
  have hLeOne : ∑ x ∈ E, P_LWR x ≤ 1 := by
    rw [← hSumP]
    exact Finset.sum_le_sum_of_subset_of_nonneg hES fun x hx _ => hP x hx
  exact translateSecurityBitsRenyi_closed_sound red lweTargetBits orderA prec
    hGuard hOrder hε hLwe hPEventLe hLeOne

/-! ### Wave 19 — Concrete `LWR.reduceLWR` Mode Specifications over `ℝ` (`000062-lwr-from-lwe`) -/

/-- Exact equivalence over `ℝ` between `LWR.nonUnitFraction q` and `1 - φ(q) / q` (`q ≥ 1`). -/
theorem nonUnitFraction_eq_real {q : ℕ} (hq : 1 ≤ q) :
    ((LWR.nonUnitFraction q : ℚ) : ℝ) = 1 - (Nat.totient q : ℝ) / (q : ℝ) := by
  unfold LWR.nonUnitFraction
  have hq0 : (q == 0) = false := by simp [show q ≠ 0 by omega]
  simp only [hq0, Bool.false_eq_true, ↓reduceIte, eulerPhi_eq_natTotient]
  have hle : Nat.totient q ≤ q := Nat.totient_le q
  have hqPosR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Nat.cast_sub hle]
  field_simp [hqPosR.ne']

/-- For every modulus `q ≥ 2`, `0 < LWR.nonUnitFraction q` and `LWR.nonUnitFraction q < 1`. -/
theorem nonUnitFraction_bounds {q : ℕ} (hq : 2 ≤ q) :
    (0 : ℚ) < LWR.nonUnitFraction q ∧ LWR.nonUnitFraction q < 1 := by
  unfold LWR.nonUnitFraction
  have hq0 : (q == 0) = false := by simp [show q ≠ 0 by omega]
  simp only [hq0, Bool.false_eq_true, ↓reduceIte, eulerPhi_eq_natTotient]
  have htotPos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have htotLt : Nat.totient q < q := Nat.totient_lt q (by omega)
  have hqPosQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
  refine ⟨div_pos (by exact_mod_cast (show 0 < q - Nat.totient q by omega)) hqPosQ, ?_⟩
  rw [div_lt_one hqPosQ]
  exact_mod_cast (show q - Nat.totient q < q by omega)

/-- For every modulus `q ≥ 2` and ring degree `N ≥ 1`, `0 < LWR.ringNonUnitFraction q N ≤ 1`. -/
theorem ringNonUnitFraction_bounds {q N : ℕ} (hq : 2 ≤ q) (hN : 1 ≤ N) :
    (0 : ℚ) < LWR.ringNonUnitFraction q N ∧ LWR.ringNonUnitFraction q N ≤ 1 := by
  unfold LWR.ringNonUnitFraction
  rw [ite_eq_right (show ¬ q < 2 by omega)]
  split_ifs with hpow heven
  · norm_num
  · set oddPart := (LWR.stripFactor q 2).1
    have hnuNn : (0 : ℚ) ≤ LWR.nonUnitFraction oddPart := by
      unfold LWR.nonUnitFraction
      split_ifs with h0
      · norm_num
      · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hminNn : (0 : ℚ) ≤ min 1 ((N : ℚ) * LWR.nonUnitFraction oddPart) :=
      le_min (by norm_num) (mul_nonneg (Nat.cast_nonneg N) hnuNn)
    have hminLe1 : min 1 ((N : ℚ) * LWR.nonUnitFraction oddPart) ≤ 1 := min_le_left _ _
    constructor <;> linarith
  · have ⟨hnuPos, _⟩ := nonUnitFraction_bounds hq
    have hNPos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
    exact ⟨lt_min (by norm_num) (mul_pos hNPos hnuPos), min_le_left _ _⟩

private theorem pow_le_two_neg_scale_negLog2 {nu : ℚ} {k prec : ℕ}
    (hnuPos : (0 : ℚ) < nu) :
    ((nu : ℝ) ^ k) ≤
      (2 : ℝ) ^ (-(((Interval.scaleNonneg (k : ℚ)
        (Interval.neg (Interval.log2 (Interval.point nu) prec))).lo : ℚ) : ℝ)) := by
  have hnuPosR : (0 : ℝ) < (nu : ℝ) := by exact_mod_cast hnuPos
  have hlogC := ((Interval.point_contains nu).log2
    (by simpa [Interval.point] using hnuPos) prec).neg.scaleNonneg (Nat.cast_nonneg k)
  have hloLe : (((Interval.scaleNonneg (k : ℚ)
      (Interval.neg (Interval.log2 (Interval.point nu) prec))).lo : ℚ) : ℝ) ≤
      -((k : ℝ) * (Real.log (nu : ℝ) / Real.log 2)) := by
    simpa [mul_neg] using hlogC.1
  have hnegGe : (k : ℝ) * (Real.log (nu : ℝ) / Real.log 2) ≤
      -(((Interval.scaleNonneg (k : ℚ)
        (Interval.neg (Interval.log2 (Interval.point nu) prec))).lo : ℚ) : ℝ) := by linarith
  have hpowEq : (nu : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) * (Real.log (nu : ℝ) / Real.log 2)) := by
    have hbase : (nu : ℝ) = (2 : ℝ) ^ (Real.log (nu : ℝ) / Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have : Real.log 2 * (Real.log (nu : ℝ) / Real.log 2) = Real.log (nu : ℝ) :=
        mul_div_cancel₀ _ hln2
      rw [this, Real.exp_log hnuPosR]
    conv_lhs => rw [hbase]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  rw [hpowEq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hnegGe

/-- **Concrete Real-Valued Specification of `LWR.reduceLWR lwr .oneUnknown`**
(**Theorem 3.4 & Theorem 5.1 of `000062-lwr-from-lwe`**):
Proves directly from the executable definition of `LWR.reduceLWR` that whenever `2 ≤ p ≤ q`,
`p ∣ q`, and `2 ≤ n`:
1. `red.valid = true` and `red.certGuard = true`,
2. `red.epsExponent = 1` and `red.multLossLog2 = Interval.point 0` (`2^{multLossLog2.hi} = 1`),
3. `red.sourceLWE.n = lwr.n - 1` and `red.sourceLWE.q = lwr.q`, AND
4. The exact mathematical non-unit statistical loss `(1 - φ(q)/q)^{n - 1}` is soundly bounded above
   by `(2 : ℝ) ^ (-(red.statFloorLo : ℝ))`! -/
theorem reduceLWR_oneUnknown_stat_bound {lwr : LWRParams} {prec : ℕ}
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hn2 : 2 ≤ lwr.n) :
    let red := LWR.reduceLWR lwr .oneUnknown prec
    red.valid = true ∧
    red.certGuard = true ∧
    red.epsExponent = 1 ∧
    red.multLossLog2 = Interval.point 0 ∧
    red.sourceLWE.n = lwr.n - 1 ∧
    red.sourceLWE.q = lwr.q ∧
    (1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)) ^ (lwr.n - 1) ≤
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
  intro red
  have hq2 : 2 ≤ lwr.q := le_trans hp2 hpq
  have ⟨hnuPos, _⟩ := nonUnitFraction_bounds hq2
  have hnuNotLe : ¬ LWR.nonUnitFraction lwr.q ≤ 0 := not_le.mpr hnuPos
  have hredEq : red.valid = true ∧ red.epsExponent = 1 ∧ red.multLossLog2 = Interval.point 0 ∧
      red.sourceLWE.n = lwr.n - 1 ∧ red.sourceLWE.q = lwr.q ∧
      red.statFloorBits = some (Interval.scaleNonneg ((lwr.n - 1 : ℕ) : ℚ)
        (Interval.neg (Interval.log2 (Interval.point (LWR.nonUnitFraction lwr.q)) prec))) := by
    dsimp only [red]
    unfold LWR.reduceLWR
    have hbad1 : ¬ (lwr.q < 2 || lwr.p < 2 || lwr.p > lwr.q) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
    have hbad2 : ¬ (lwr.q % lwr.p != 0) = true := by simp [hdvd]
    have hbad3 : ¬ lwr.n < 2 := by omega
    rw [ite_eq_right hbad1]
    dsimp only
    rw [ite_eq_right hnuNotLe, ite_eq_right hbad2, ite_eq_right hbad3]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hredEq with ⟨hval, hexp, hmult, hsn, hsq, hsf⟩
  have hsfValid : (Interval.scaleNonneg ((lwr.n - 1 : ℕ) : ℚ)
      (Interval.neg (Interval.log2 (Interval.point (LWR.nonUnitFraction lwr.q)) prec))).lo ≤
      (Interval.scaleNonneg ((lwr.n - 1 : ℕ) : ℚ)
      (Interval.neg (Interval.log2 (Interval.point (LWR.nonUnitFraction lwr.q)) prec))).hi :=
    (((Interval.point_contains (LWR.nonUnitFraction lwr.q)).log2
      (by simpa [Interval.point] using hnuPos) prec).neg.scaleNonneg (Nat.cast_nonneg _)).valid
  have hcg : red.certGuard = true := by
    unfold LWRReduction.certGuard
    simpa [hval, hexp, hmult, hsf, Interval.point] using hsfValid
  refine ⟨hval, hcg, hexp, hmult, hsn, hsq, ?_⟩
  have hfloorEq : red.statFloorLo = (Interval.scaleNonneg ((lwr.n - 1 : ℕ) : ℚ)
      (Interval.neg (Interval.log2 (Interval.point (LWR.nonUnitFraction lwr.q)) prec))).lo := by
    unfold LWRReduction.statFloorLo; simp [hsf]
  rw [hfloorEq, ← nonUnitFraction_eq_real (by omega : 1 ≤ lwr.q)]
  exact pow_le_two_neg_scale_negLog2 hnuPos

/-- **End-to-End Composed Theorem 3.4 LWR Security Transfer (`reduceLWR_oneUnknown_transfer_closed`)**:
Eliminates even the `statFloorLo` hypothesis: any LWR distinguisher satisfying Theorem 3.4's exact
mathematical bound `ε_LWR ≤ ε_LWE + (1 - φ(q)/q)^{n - 1}` automatically satisfies
`ε_LWR ≤ 2^{-(translateSecurityBits (reduceLWR lwr .oneUnknown prec) (point lweTargetBits) prec).lo}`! -/
theorem reduceLWR_oneUnknown_transfer_closed {lwr : LWRParams} {prec : ℕ}
    {lweTargetBits : ℚ} {ε_LWE ε_LWR : ℝ}
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hn2 : 2 ≤ lwr.n)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hThm34 : ε_LWR ≤ ε_LWE + (1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)) ^ (lwr.n - 1))
    (hLeOne : ε_LWR ≤ 1) :
    let red := LWR.reduceLWR lwr .oneUnknown prec
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits red (Interval.point lweTargetBits) prec).lo : ℝ)) := by
  intro red
  rcases reduceLWR_oneUnknown_stat_bound (prec := prec) hp2 hpq hdvd hn2 with
    ⟨_, hcg, hexp, hmult, _, _, hstat⟩
  have hRed : ε_LWR ≤ (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE +
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
    rw [hmult]
    simp only [Interval.point, Rat.cast_zero, Real.rpow_zero, one_mul]
    linarith
  exact translateSecurityBits_closed_linear red lweTargetBits hcg hexp hLwe hRed hLeOne

/-- **Concrete Real-Valued Specification of `LWR.reduceLWR lwr .moduleOneUnknown`**
(**Structured Module-LWR → Module-LWE Ring Row-Repair over `R_q = ℤ_q[X]/(X^N + 1)`**):
Proves directly from `LWR.reduceLWR` that `ν(R_q)^{k - 1} ≤ 2^{-red.statFloorLo}`! -/
theorem reduceLWR_moduleOneUnknown_stat_bound {lwr : LWRParams} {prec : ℕ}
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hN : 1 < lwr.ringDegree) (hk : 2 ≤ lwr.moduleRank)
    (hnEq : lwr.moduleRank * lwr.ringDegree = lwr.n) :
    let red := LWR.reduceLWR lwr .moduleOneUnknown prec
    red.valid = true ∧
    red.certGuard = true ∧
    red.epsExponent = 1 ∧
    red.multLossLog2 = Interval.point 0 ∧
    red.sourceLWE.n = (lwr.moduleRank - 1) * lwr.ringDegree ∧
    red.sourceLWE.ringDegree = lwr.ringDegree ∧
    red.sourceLWE.moduleRank = lwr.moduleRank - 1 ∧
    (((LWR.ringNonUnitFraction lwr.q lwr.ringDegree : ℚ) : ℝ) ^ (lwr.moduleRank - 1)) ≤
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
  intro red
  have hq2 : 2 ≤ lwr.q := le_trans hp2 hpq
  have ⟨hnuPos, hnuLe1⟩ := ringNonUnitFraction_bounds hq2 (by omega : 1 ≤ lwr.ringDegree)
  have hnuNotLe0 : ¬ LWR.ringNonUnitFraction lwr.q lwr.ringDegree ≤ 0 := not_le.mpr hnuPos
  set negLog2NuR : Interval :=
    if LWR.ringNonUnitFraction lwr.q lwr.ringDegree ≥ 1 then Interval.point 0
    else Interval.neg (Interval.log2 (Interval.point (LWR.ringNonUnitFraction lwr.q lwr.ringDegree)) prec)
  have hredEq : red.valid = true ∧ red.epsExponent = 1 ∧ red.multLossLog2 = Interval.point 0 ∧
      red.sourceLWE.n = (lwr.moduleRank - 1) * lwr.ringDegree ∧
      red.sourceLWE.ringDegree = lwr.ringDegree ∧
      red.sourceLWE.moduleRank = lwr.moduleRank - 1 ∧
      red.statFloorBits = some (Interval.scaleNonneg ((lwr.moduleRank - 1 : ℕ) : ℚ) negLog2NuR) := by
    dsimp only [red, negLog2NuR]
    unfold LWR.reduceLWR
    have hbad1 : ¬ (lwr.q < 2 || lwr.p < 2 || lwr.p > lwr.q) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
    have hbad2 : ¬ (lwr.ringDegree ≤ 1 || lwr.moduleRank < 2 ||
        lwr.moduleRank * lwr.ringDegree != lwr.n) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hbad3 : ¬ (lwr.q % lwr.p != 0) = true := by simp [hdvd]
    rw [ite_eq_right hbad1]
    dsimp only
    rw [ite_eq_right hbad2, ite_eq_right hbad3]
    dsimp only
    rw [ite_eq_right hnuNotLe0]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hredEq with ⟨hval, hexp, hmult, hsn, hsN, hsk, hsf⟩
  have hnegValid : negLog2NuR.lo ≤ negLog2NuR.hi := by
    dsimp only [negLog2NuR]
    split_ifs
    · exact le_rfl
    · exact (((Interval.point_contains _).log2 (by simpa [Interval.point] using hnuPos) prec).neg).valid
  have hsfValid : (Interval.scaleNonneg ((lwr.moduleRank - 1 : ℕ) : ℚ) negLog2NuR).lo ≤
      (Interval.scaleNonneg ((lwr.moduleRank - 1 : ℕ) : ℚ) negLog2NuR).hi := by
    unfold Interval.scaleNonneg
    exact mul_le_mul_of_nonneg_left hnegValid (Nat.cast_nonneg _)
  have hcg : red.certGuard = true := by
    unfold LWRReduction.certGuard
    simpa [hval, hexp, hmult, hsf, Interval.point] using hsfValid
  refine ⟨hval, hcg, hexp, hmult, hsn, hsN, hsk, ?_⟩
  have hfloorEq : red.statFloorLo =
      (Interval.scaleNonneg ((lwr.moduleRank - 1 : ℕ) : ℚ) negLog2NuR).lo := by
    unfold LWRReduction.statFloorLo; simp [hsf]
  rw [hfloorEq]
  dsimp only [negLog2NuR]
  by_cases hge1 : LWR.ringNonUnitFraction lwr.q lwr.ringDegree ≥ 1
  · rw [ite_eq_left hge1]
    have heq1 : LWR.ringNonUnitFraction lwr.q lwr.ringDegree = 1 := le_antisymm hnuLe1 hge1
    rw [heq1]
    simp [Interval.scaleNonneg, Interval.point]
  · rw [ite_eq_right hge1]
    exact pow_le_two_neg_scale_negLog2 hnuPos

/-! ### Wave 20 — Concrete `LWR.reduceLWR` Specifications for All Remaining Modes
    (`.shortSecret`, `.fewMoreUnknowns`, `.sameDimension`) & Algebraic `ringNonUnitFraction` Density -/

private theorem two_pow_le_of_log2_le {x : ℝ} {q : ℚ} (hx : 0 < x)
    (hle : Real.log x / Real.log 2 ≤ (q : ℝ)) :
    x ≤ (2 : ℝ) ^ (q : ℝ) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxEq : x = (2 : ℝ) ^ (Real.log x / Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ hln2.ne', Real.exp_log hx]
  conv_lhs => rw [hxEq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle

private theorem peakInverseMass_pos (psi : NoiseDist) (eta : ℕ) :
    (0 : ℚ) < LWR.peakInverseMass psi eta := by
  unfold LWR.peakInverseMass
  cases psi with
  | centeredBinomial h =>
    dsimp only
    split_ifs with hd
    · exact div_pos (by positivity) hd
    · positivity
  | uniform a b =>
    dsimp only
    split_ifs with hab
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
      have hposZ : (0 : ℤ) < b - a + 1 := by omega
      have hposN : 0 < (b - a + 1).toNat := by omega
      exact_mod_cast hposN
    · positivity
  | tUniform b =>
    dsimp only; positivity
  | _ =>
    dsimp only; positivity

/-- Helper: `2 ≤ LWR.smallestPrimeFactor q` whenever `2 ≤ q`. -/
theorem smallestPrimeFactor_ge_two {q : ℕ} (hq : 2 ≤ q) :
    2 ≤ LWR.smallestPrimeFactor q := by
  unfold LWR.smallestPrimeFactor
  rw [ite_eq_right (show ¬ q < 2 by omega)]
  by_cases h2 : q % 2 = 0
  · simp [h2]
  · have h2f : (q % 2 == 0) = false := by simp [h2]
    rw [h2f]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hgo : ∀ n d : ℕ, q + 1 - d ≤ n → 3 ≤ d → 3 ≤ LWR.smallestOddDiv d q := by
      intro n
      induction n with
      | zero =>
        intro d hmeas hd3
        unfold LWR.smallestOddDiv
        have hnot : ¬ (3 ≤ d ∧ d * d ≤ q) := by
          intro ⟨_, hsq⟩
          have : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd3
          omega
        rw [dite_eq_right hnot]; omega
      | succ m ih =>
        intro d hmeas hd3
        unfold LWR.smallestOddDiv
        by_cases hcond : 3 ≤ d ∧ d * d ≤ q
        · rw [dite_eq_left hcond]
          split_ifs
          · exact hd3
          · have : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd3
            exact ih (d + 2) (by omega) (by omega)
        · rw [dite_eq_right hcond]; omega
    exact le_trans (by norm_num) (hgo (q + 1 - 3) 3 le_rfl le_rfl)

/-- **General Custom-`lwr.xs` Concrete Real-Valued Specification of `LWR.reduceLWR lwr (.shortSecret g)`**
(**Theorem 5.2 of `000062-lwr-from-lwe`**):
Validates ANY custom secret distribution `lwr.xs` (`0 < shortSecretNonUnitUpper < 1`) and proves
that `(shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs) ^ (lwr.n - 1) ≤ 2^{-red.statFloorLo}`! -/
theorem reduceLWR_shortSecret_general_stat_bound {lwr : LWRParams} {g prec : ℕ}
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hk2 : 2 ≤ lwr.q / lwr.p)
    (hpp : LWR.isPrimePower lwr.q = true)
    (hn2 : 2 ≤ lwr.n) (hg1 : 1 ≤ g)
    (hmatch : lwr.shortSecretMatchesError prec = true)
    (hnuXiPos : (0 : ℚ) < LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs)
    (hnuXiLt1 : LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs < 1) :
    let red := LWR.reduceLWR lwr (.shortSecret g) prec
    let nuXi := LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs
    red.valid = true ∧
    red.certGuard = true ∧
    red.epsExponent = 1 ∧
    red.sourceLWE.n = lwr.n - 1 ∧
    red.sourceLWE.q = lwr.q ∧
    (1 / (1 - (1 / ((2 : ℝ) ^ g))) ^ 2) ≤ (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) ∧
    ((nuXi : ℝ) ^ (lwr.n - 1)) ≤ (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
  intro red nuXi
  have hq2 : 2 ≤ lwr.q := le_trans hp2 hpq
  have ⟨hnuPos, _⟩ := nonUnitFraction_bounds hq2
  have hnuNotLe : ¬ LWR.nonUnitFraction lwr.q ≤ 0 := not_le.mpr hnuPos
  set oneMinusQ : ℚ := 1 - 1 / ((2 ^ g : ℕ) : ℚ)
  have h2gGe2 : (2 : ℚ) ≤ ((2 ^ g : ℕ) : ℚ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hg1
  have homPosQ : (0 : ℚ) < oneMinusQ := by
    have : (1 / ((2 ^ g : ℕ) : ℚ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) h2gGe2
    dsimp only [oneMinusQ]; linarith
  set multLoss : Interval :=
    Interval.neg (Interval.scaleNonneg 2 (Interval.log2 (Interval.point oneMinusQ) prec))
  set negLog2NuXi : Interval :=
    if nuXi == (1 / 2 : ℚ) then Interval.point 1
    else Interval.neg (Interval.log2 (Interval.point nuXi) prec)
  set rawStatFloor : Interval := Interval.scaleNonneg ((lwr.n - 1 : ℕ) : ℚ) negLog2NuXi
  set statFloor : Interval := Interval.sub rawStatFloor multLoss
  have hnuXiOk : ¬ (decide (nuXi ≤ 0) || decide (nuXi ≥ 1)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    exact ⟨not_le.mpr hnuXiPos, not_le.mpr hnuXiLt1⟩
  have hredEq : red.valid = true ∧ red.epsExponent = 1 ∧ red.multLossLog2 = multLoss ∧
      red.sourceLWE.n = lwr.n - 1 ∧ red.sourceLWE.q = lwr.q ∧
      red.statFloorBits = some statFloor := by
    dsimp only [red, statFloor, rawStatFloor, multLoss, oneMinusQ, negLog2NuXi, nuXi]
    unfold LWR.reduceLWR
    have hbad1 : ¬ (lwr.q < 2 || lwr.p < 2 || lwr.p > lwr.q) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
    have hbad2 : ¬ (lwr.q % lwr.p != 0) = true := by simp [hdvd]
    have hbad3 : ¬ (!LWR.isPrimePower lwr.q) = true := by simp [hpp]
    have hbad4 : ¬ (lwr.n < 2 || g < 1) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
    have hbad5 : ¬ (lwr.q / lwr.p < 2) := by omega
    have hbad6 : ¬ (!lwr.shortSecretMatchesError prec) = true := by simp [hmatch]
    rw [ite_eq_right hbad1]
    dsimp only
    rw [ite_eq_right hbad2, ite_eq_right hbad3, ite_eq_right hbad4, ite_eq_right hbad5,
        ite_eq_right hbad6, ite_eq_right hnuXiOk]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hredEq with ⟨hval, hexp, hmult, hsn, hsq, hsf⟩
  have hmultC := (((Interval.point_contains oneMinusQ).log2
    (by simpa [Interval.point] using homPosQ) prec).scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)).neg
  have hnuXiValid : negLog2NuXi.lo ≤ negLog2NuXi.hi := by
    dsimp only [negLog2NuXi]
    split_ifs
    · exact le_rfl
    · exact (((Interval.point_contains _).log2 (by simpa [Interval.point] using hnuXiPos) prec).neg).valid
  have hrawValid : rawStatFloor.lo ≤ rawStatFloor.hi := by
    dsimp only [rawStatFloor, Interval.scaleNonneg]
    exact mul_le_mul_of_nonneg_left hnuXiValid (Nat.cast_nonneg _)
  have hsfValid : statFloor.lo ≤ statFloor.hi := by
    have hmv : multLoss.lo ≤ multLoss.hi := hmultC.valid
    dsimp only [statFloor, Interval.sub]
    linarith [hrawValid, hmv]
  have hcg : red.certGuard = true := by
    unfold LWRReduction.certGuard
    simpa [hval, hexp, hmult, hsf] using ⟨hmultC.valid, hsfValid⟩
  have hmultBound : (1 / (1 - (1 / ((2 : ℝ) ^ g))) ^ 2) ≤ (2 : ℝ) ^ (multLoss.hi : ℝ) := by
    have homEqR : (oneMinusQ : ℝ) = 1 - 1 / ((2 : ℝ) ^ g) := by
      simp [oneMinusQ, Rat.cast_sub, Rat.cast_one, Nat.cast_pow]
    have hlogEq : Real.log (1 / (oneMinusQ : ℝ) ^ 2) / Real.log 2 =
        -(2 * (Real.log (oneMinusQ : ℝ) / Real.log 2)) := by
      rw [one_div, Real.log_inv, Real.log_pow, Nat.cast_ofNat]
      ring
    apply two_pow_le_of_log2_le (by rw [← homEqR]; positivity)
    rw [← homEqR, hlogEq]
    simpa using hmultC.2
  have hrawBound : ((nuXi : ℝ) ^ (lwr.n - 1)) ≤ (2 : ℝ) ^ (-(rawStatFloor.lo : ℝ)) := by
    dsimp only [rawStatFloor, negLog2NuXi]
    by_cases hhalf : (nuXi == (1 / 2 : ℚ)) = true
    · rw [ite_eq_left hhalf]
      have hnuEqHalf : nuXi = 1 / 2 := beq_iff_eq.mp hhalf
      rw [hnuEqHalf]
      simp only [Interval.scaleNonneg, Interval.point, mul_one, Rat.cast_natCast,
        Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]
    · rw [ite_eq_right hhalf]
      exact pow_le_two_neg_scale_negLog2 hnuXiPos
  have hdivBound : ((nuXi : ℝ) ^ (lwr.n - 1)) / (1 - (1 / ((2 : ℝ) ^ g))) ^ 2 ≤
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
    have hfloorEq : red.statFloorLo = rawStatFloor.lo - multLoss.hi := by
      unfold LWRReduction.statFloorLo; simp [hsf, statFloor, Interval.sub]
    rw [hfloorEq, Rat.cast_sub, neg_sub,
        show (multLoss.hi : ℝ) - (rawStatFloor.lo : ℝ) = -(rawStatFloor.lo : ℝ) + (multLoss.hi : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), div_eq_mul_one_div]
    exact mul_le_mul hrawBound hmultBound (by positivity) (by positivity)
  refine ⟨hval, hcg, hexp, hsn, hsq, by rw [hmult]; exact hmultBound, ?_⟩
  have hhomLe1 : (1 - (1 / ((2 : ℝ) ^ g))) ^ 2 ≤ 1 := by
    have h1 : (0 : ℝ) < 1 / ((2 : ℝ) ^ g) := by positivity
    have h2 : 1 / ((2 : ℝ) ^ g) ≤ 1 / 2 := by
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ g := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hg1
      exact one_div_le_one_div_of_le (by norm_num) hpow
    nlinarith
  have hhomPos : (0 : ℝ) < (1 - (1 / ((2 : ℝ) ^ g))) ^ 2 := by
    have h2 : 1 / ((2 : ℝ) ^ g) ≤ 1 / 2 := by
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ g := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hg1
      exact one_div_le_one_div_of_le (by norm_num) hpow
    nlinarith
  have hleDiv : ((nuXi : ℝ) ^ (lwr.n - 1)) ≤
      ((nuXi : ℝ) ^ (lwr.n - 1)) / (1 - (1 / ((2 : ℝ) ^ g))) ^ 2 :=
    le_div_iff₀ hhomPos |>.mpr (mul_le_of_le_one_right (by positivity) hhomLe1)
  exact le_trans hleDiv hdivBound

/-- Exact Theorem 5.2 scaled statistical floor bound:
`(shortSecretNonUnitUpper ...) ^ (n - 1) / (1 - 2^{-g})² ≤ 2^{-red.statFloorLo}`! -/
theorem reduceLWR_shortSecret_general_stat_bound_div {lwr : LWRParams} {g prec : ℕ}
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hk2 : 2 ≤ lwr.q / lwr.p)
    (hpp : LWR.isPrimePower lwr.q = true)
    (hn2 : 2 ≤ lwr.n) (hg1 : 1 ≤ g)
    (hmatch : lwr.shortSecretMatchesError prec = true)
    (hnuXiPos : (0 : ℚ) < LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs)
    (hnuXiLt1 : LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs < 1) :
    let red := LWR.reduceLWR lwr (.shortSecret g) prec
    let nuXi := LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs
    ((nuXi : ℝ) ^ (lwr.n - 1)) / (1 - (1 / ((2 : ℝ) ^ g))) ^ 2 ≤
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
  intro red nuXi
  have hq2 : 2 ≤ lwr.q := le_trans hp2 hpq
  set oneMinusQ : ℚ := 1 - 1 / ((2 ^ g : ℕ) : ℚ)
  have h2gGe2 : (2 : ℚ) ≤ ((2 ^ g : ℕ) : ℚ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hg1
  have homPosQ : (0 : ℚ) < oneMinusQ := by
    have : (1 / ((2 ^ g : ℕ) : ℚ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) h2gGe2
    dsimp only [oneMinusQ]; linarith
  set multLoss : Interval :=
    Interval.neg (Interval.scaleNonneg 2 (Interval.log2 (Interval.point oneMinusQ) prec))
  set negLog2NuXi : Interval :=
    if nuXi == (1 / 2 : ℚ) then Interval.point 1
    else Interval.neg (Interval.log2 (Interval.point nuXi) prec)
  set rawStatFloor : Interval := Interval.scaleNonneg ((lwr.n - 1 : ℕ) : ℚ) negLog2NuXi
  set statFloor : Interval := Interval.sub rawStatFloor multLoss
  have hnuXiOk : ¬ (decide (nuXi ≤ 0) || decide (nuXi ≥ 1)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    exact ⟨not_le.mpr hnuXiPos, not_le.mpr hnuXiLt1⟩
  have hsf : red.statFloorBits = some statFloor := by
    dsimp only [red, statFloor, rawStatFloor, multLoss, oneMinusQ, negLog2NuXi, nuXi]
    unfold LWR.reduceLWR
    have hbad1 : ¬ (lwr.q < 2 || lwr.p < 2 || lwr.p > lwr.q) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
    have hbad2 : ¬ (lwr.q % lwr.p != 0) = true := by simp [hdvd]
    have hbad3 : ¬ (!LWR.isPrimePower lwr.q) = true := by simp [hpp]
    have hbad4 : ¬ (lwr.n < 2 || g < 1) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
    have hbad5 : ¬ (lwr.q / lwr.p < 2) := by omega
    have hbad6 : ¬ (!lwr.shortSecretMatchesError prec) = true := by simp [hmatch]
    rw [ite_eq_right hbad1]
    dsimp only
    rw [ite_eq_right hbad2, ite_eq_right hbad3, ite_eq_right hbad4, ite_eq_right hbad5,
        ite_eq_right hbad6, ite_eq_right hnuXiOk]
  have hmultC := (((Interval.point_contains oneMinusQ).log2
    (by simpa [Interval.point] using homPosQ) prec).scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)).neg
  have hmultBound : (1 / (1 - (1 / ((2 : ℝ) ^ g))) ^ 2) ≤ (2 : ℝ) ^ (multLoss.hi : ℝ) := by
    have homEqR : (oneMinusQ : ℝ) = 1 - 1 / ((2 : ℝ) ^ g) := by
      simp [oneMinusQ, Rat.cast_sub, Rat.cast_one, Nat.cast_pow]
    have hlogEq : Real.log (1 / (oneMinusQ : ℝ) ^ 2) / Real.log 2 =
        -(2 * (Real.log (oneMinusQ : ℝ) / Real.log 2)) := by
      rw [one_div, Real.log_inv, Real.log_pow, Nat.cast_ofNat]
      ring
    apply two_pow_le_of_log2_le (by rw [← homEqR]; positivity)
    rw [← homEqR, hlogEq]
    simpa using hmultC.2
  have hrawBound : ((nuXi : ℝ) ^ (lwr.n - 1)) ≤ (2 : ℝ) ^ (-(rawStatFloor.lo : ℝ)) := by
    dsimp only [rawStatFloor, negLog2NuXi]
    by_cases hhalf : (nuXi == (1 / 2 : ℚ)) = true
    · rw [ite_eq_left hhalf]
      have hnuEqHalf : nuXi = 1 / 2 := beq_iff_eq.mp hhalf
      rw [hnuEqHalf]
      simp only [Interval.scaleNonneg, Interval.point, mul_one, Rat.cast_natCast,
        Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]
    · rw [ite_eq_right hhalf]
      exact pow_le_two_neg_scale_negLog2 hnuXiPos
  have hfloorEq : red.statFloorLo = rawStatFloor.lo - multLoss.hi := by
    unfold LWRReduction.statFloorLo; simp [hsf, statFloor, Interval.sub]
  rw [hfloorEq, Rat.cast_sub, neg_sub,
      show (multLoss.hi : ℝ) - (rawStatFloor.lo : ℝ) = -(rawStatFloor.lo : ℝ) + (multLoss.hi : ℝ) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), div_eq_mul_one_div]
  exact mul_le_mul hrawBound hmultBound (by positivity) (by positivity)

/-- **Concrete Real-Valued Specification of `LWR.reduceLWR lwr (.shortSecret g)` for Default `lwr.xs = none`**
(**Theorem 5.2 of `000062-lwr-from-lwe`**): -/
theorem reduceLWR_shortSecret_stat_bound {lwr : LWRParams} {g prec : ℕ}
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hk2 : 2 ≤ lwr.q / lwr.p)
    (hpp : LWR.isPrimePower lwr.q = true)
    (hn2 : 2 ≤ lwr.n) (hg1 : 1 ≤ g) (hxsNone : lwr.xs = none) :
    let red := LWR.reduceLWR lwr (.shortSecret g) prec
    red.valid = true ∧
    red.certGuard = true ∧
    red.epsExponent = 1 ∧
    red.sourceLWE.n = lwr.n - 1 ∧
    red.sourceLWE.q = lwr.q ∧
    (1 / (1 - (1 / ((2 : ℝ) ^ g))) ^ 2) ≤ (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) ∧
    ((1 / 2 : ℝ) ^ (lwr.n - 1)) ≤ (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
  intro red
  have hq2 : 2 ≤ lwr.q := le_trans hp2 hpq
  have hr2 : 2 ≤ LWR.smallestPrimeFactor lwr.q := smallestPrimeFactor_ge_two hq2
  have hmatch : lwr.shortSecretMatchesError prec = true := by
    simp [LWRParams.shortSecretMatchesError, hxsNone]
  have hnuXiEq : LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs = 1 / 2 := by
    unfold LWR.shortSecretNonUnitUpper
    rw [ite_eq_right (show ¬ LWR.smallestPrimeFactor lwr.q < 2 by omega), hxsNone]
    simp [hk2]
  have hnuXiPos : (0 : ℚ) < LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs := by
    rw [hnuXiEq]; norm_num
  have hnuXiLt1 : LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs < 1 := by
    rw [hnuXiEq]; norm_num
  rcases reduceLWR_shortSecret_general_stat_bound (prec := prec) hp2 hpq hdvd hk2 hpp hn2 hg1
      hmatch hnuXiPos hnuXiLt1 with
    ⟨hval, hcg, hexp, hsn, hsq, hmult, hstat⟩
  refine ⟨hval, hcg, hexp, hsn, hsq, hmult, ?_⟩
  have hcastEq : ((LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs : ℚ) : ℝ) = (1 / 2 : ℝ) := by
    rw [hnuXiEq]; norm_num
  rwa [← hcastEq]

/-- **Certified Upper-Bound Soundness of `LWR.binomialTailLog2`**:
Whenever `0 < pProb < 1`, `J < m`, the geometric tail ratio
`r = ((m - (J + 1)) / (J + 2)) * (pProb / (1 - pProb)) < 1`, and
`LWR.binomialTailLog2 m J pProb prec = some tauI`, the exact binomial upper tail over `ℝ`
satisfies `∑_{j = J + 1}^m binomPmfReal m pProb j ≤ 2^{tauI.hi}`! -/
theorem binomialTailLog2_hi_sound {m J prec : ℕ} {pProb : ℚ} {tauI : Interval}
    (hp0 : 0 < pProb) (hp1 : pProb < 1) (hJm : J < m)
    (hr : (((m - (J + 1) : ℕ) : ℚ) / ((J + 2 : ℕ) : ℚ)) * (pProb / (1 - pProb)) < 1)
    (htau : LWR.binomialTailLog2 m J pProb prec = some tauI) :
    ∑ j ∈ Finset.Icc (J + 1) m, binomPmfReal m (pProb : ℝ) j ≤ (2 : ℝ) ^ (tauI.hi : ℝ) := by
  have hp0R : (0 : ℝ) < (pProb : ℝ) := by exact_mod_cast hp0
  have hp1R : (pProb : ℝ) < 1 := by exact_mod_cast hp1
  have h1mpQ : (0 : ℚ) < 1 - pProb := by linarith
  have h1mpR : (0 : ℝ) < 1 - (pProb : ℝ) := by linarith
  set j0 := J + 1
  set ratioQ : ℚ := (((m - j0 : ℕ) : ℚ) / ((j0 + 1 : ℕ) : ℚ)) * (pProb / (1 - pProb))
  have hrQ : ratioQ < 1 := by simpa [j0, ratioQ] using hr
  have hrR : (((m - (J + 1) : ℕ) : ℝ) / ((J + 2 : ℕ) : ℝ)) * ((pProb : ℝ) / (1 - (pProb : ℝ))) < 1 := by
    have h1 : (ratioQ : ℝ) < 1 := by exact_mod_cast hrQ
    have hEq : (ratioQ : ℝ) = (((m - (J + 1) : ℕ) : ℝ) / ((J + 2 : ℕ) : ℝ)) * ((pProb : ℝ) / (1 - (pProb : ℝ))) := by
      dsimp only [ratioQ, j0]; push_cast; ring
    rwa [← hEq]
  -- 1. Show total tail `≤ 1 = 2^0` (since total binomial PMF over `range (m + 1)` sums to `(p + (1 - p))^m = 1`!)
  have htailLe1 : ∑ j ∈ Finset.Icc (J + 1) m, binomPmfReal m (pProb : ℝ) j ≤ 1 := by
    have hbinom1 : ∑ j ∈ Finset.range (m + 1), binomPmfReal m (pProb : ℝ) j = 1 := by
      have h := add_pow (pProb : ℝ) (1 - (pProb : ℝ)) m
      rw [add_sub_cancel, one_pow] at h
      rw [h]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold binomPmfReal; ring
    rw [← hbinom1]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => by unfold binomPmfReal; positivity
    intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]; omega
  -- 2. Prove `log2Choose` encloses `log₂(C(m, j0))` via telescoping product `∏_{i < k} (m - i) / (i + 1) = C(m, k)`!
  have hchooseProd : ∀ k : ℕ, k ≤ m →
      (Nat.choose m k : ℝ) = ∏ i ∈ Finset.range k, (((m - i : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ t ih =>
      intro htm
      rw [Finset.prod_range_succ, ← ih (by omega)]
      have hnat : Nat.choose m (t + 1) * (t + 1) = Nat.choose m t * (m - t) :=
        Nat.choose_succ_right_eq m t
      have hR : (Nat.choose m (t + 1) : ℝ) * ((t + 1 : ℕ) : ℝ) =
          (Nat.choose m t : ℝ) * ((m - t : ℕ) : ℝ) := by exact_mod_cast hnat
      have hne : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hcho' : (Nat.choose m (t + 1) : ℝ) =
          (Nat.choose m t : ℝ) * ((m - t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) :=
        (eq_div_iff hne).mpr hR
      rw [hcho', mul_div_assoc]
  have hlog2ChooseC : ∀ (rem i : ℕ) (acc : Interval) (accR : ℝ),
      i + rem = j0 → acc.Contains accR →
      (LWR.binomialTailLog2.log2Choose m prec j0 i acc).Contains
        (accR + ∑ u ∈ Finset.Ico i j0,
          (Real.log ((m - u : ℕ) : ℝ) / Real.log 2 - Real.log ((u + 1 : ℕ) : ℝ) / Real.log 2)) := by
    intro rem
    induction rem with
    | zero =>
      intro i acc accR hi hacc
      rw [LWR.binomialTailLog2.log2Choose]
      have hge : i ≥ j0 := by omega
      rw [ite_eq_left hge, Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
      exact hacc
    | succ r ih =>
      intro i acc accR hi hacc
      rw [LWR.binomialTailLog2.log2Choose]
      have hlt : ¬ i ≥ j0 := by omega
      rw [ite_eq_right hlt]
      have hmiPos : (0 : ℚ) < (Interval.ofNat (m - i)).lo := by
        simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr (show 0 < m - i by omega))
      have hi1Pos : (0 : ℚ) < (Interval.ofNat (i + 1)).lo := by
        simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr (by omega : 0 < i + 1))
      have hnumC := (Interval.ofNat_contains (m - i)).log2 hmiPos prec
      have hdenC := (Interval.ofNat_contains (i + 1)).log2 hi1Pos prec
      have hstepC := (hacc.add (hnumC.sub hdenC)).roundOut
      have hres := ih (i + 1) _ _ (by omega) hstepC
      have hsumSplit : ∑ u ∈ Finset.Ico i j0,
          (Real.log ((m - u : ℕ) : ℝ) / Real.log 2 - Real.log ((u + 1 : ℕ) : ℝ) / Real.log 2) =
          (Real.log ((m - i : ℕ) : ℝ) / Real.log 2 - Real.log ((i + 1 : ℕ) : ℝ) / Real.log 2) +
          ∑ u ∈ Finset.Ico (i + 1) j0,
            (Real.log ((m - u : ℕ) : ℝ) / Real.log 2 - Real.log ((u + 1 : ℕ) : ℝ) / Real.log 2) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < j0)]
      rw [hsumSplit, ← add_assoc]
      exact hres
  have hlog2CC : (LWR.binomialTailLog2.log2Choose m prec j0 0 (Interval.point 0)).Contains
      (Real.log (Nat.choose m j0 : ℝ) / Real.log 2) := by
    have h0 := hlog2ChooseC j0 0 (Interval.point 0) 0 (by omega)
      (by simpa using Interval.point_contains 0)
    have hsumEq : 0 + ∑ u ∈ Finset.Ico 0 j0,
        (Real.log ((m - u : ℕ) : ℝ) / Real.log 2 - Real.log ((u + 1 : ℕ) : ℝ) / Real.log 2) =
        Real.log (Nat.choose m j0 : ℝ) / Real.log 2 := by
      rw [zero_add, Nat.Ico_zero_eq_range, hchooseProd j0 (by omega)]
      have hpos : ∀ u ∈ Finset.range j0, (0 : ℝ) < ((m - u : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ) := by
        intro u hu
        have huLt : u < j0 := Finset.mem_range.mp hu
        have h1 : (0 : ℝ) < ((m - u : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - u by omega)
        have h2 : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by positivity
        exact div_pos h1 h2
      rw [Real.log_prod (fun u hu => (hpos u hu).ne'), Finset.sum_div]
      refine Finset.sum_congr rfl fun u hu => ?_
      have huLt : u < j0 := Finset.mem_range.mp hu
      have h1 : (0 : ℝ) < ((m - u : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - u by omega)
      have h2 : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by positivity
      rw [Real.log_div h1.ne' h2.ne', sub_div]
    rwa [hsumEq] at h0
  -- 3. Unfold `LWR.binomialTailLog2` and bound `binomPmfReal m p j0 / (1 - r)`
  unfold LWR.binomialTailLog2 at htau
  rw [ite_eq_right (not_le.mpr hp0), ite_eq_right (not_le.mpr hp1),
      ite_eq_right (show ¬ J ≥ m by omega)] at htau
  dsimp only at htau
  rw [ite_eq_left hrQ] at htau
  injection htau with htauEq
  rw [← htauEq]
  dsimp only
  rw [Rat.cast_min, Rat.cast_zero]
  by_cases hmin0 : (0 : ℝ) ≤
      (((LWR.binomialTailLog2.log2Choose m prec (J + 1) 0 (point 0)).add
          ((scaleNonneg ((J + 1 : ℕ) : ℚ) ((point pProb).log2 prec)).add
            (scaleNonneg ((m - (J + 1) : ℕ) : ℚ) ((point (1 - pProb)).log2 prec)))).hi +
        ((point (1 / (1 - ratioQ))).log2 prec).hi : ℚ)
  · rw [min_eq_left (by exact_mod_cast hmin0), Real.rpow_zero]
    exact htailLe1
  · rw [min_eq_right (le_of_lt (not_le.mp hmin0))]
    have hlogPC := (Interval.point_contains pProb).log2 (by simpa [Interval.point] using hp0) prec
    have hlogQC := (Interval.point_contains (1 - pProb)).log2 (by simpa [Interval.point] using h1mpQ) prec
    have hfacHiPosQ : (0 : ℚ) < 1 / (1 - ratioQ) := div_pos (by norm_num) (by linarith)
    have hlogFacC := (Interval.point_contains (1 / (1 - ratioQ))).log2
      (by simpa [Interval.point] using hfacHiPosQ) prec
    have hterm0C := hlog2CC.add ((hlogPC.scaleNonneg (Nat.cast_nonneg j0)).add
      (hlogQC.scaleNonneg (Nat.cast_nonneg (m - j0))))
    have hpmfPos : 0 < binomPmfReal m (pProb : ℝ) j0 := by
      unfold binomPmfReal
      have hcPos : (0 : ℝ) < (Nat.choose m j0 : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : j0 ≤ m)
      positivity
    have h1mrPosR : 0 < 1 - (ratioQ : ℝ) := by
      have : (ratioQ : ℝ) < 1 := by exact_mod_cast hrQ
      linarith
    have hlogProdEq : Real.log (binomPmfReal m (pProb : ℝ) j0 / (1 - (ratioQ : ℝ))) / Real.log 2 =
        (Real.log (Nat.choose m j0 : ℝ) / Real.log 2 +
          ((j0 : ℝ) * (Real.log (pProb : ℝ) / Real.log 2) +
            ((m - j0 : ℕ) : ℝ) * (Real.log (1 - (pProb : ℝ)) / Real.log 2))) +
        Real.log (1 / (1 - (ratioQ : ℝ))) / Real.log 2 := by
      have hcPos : (0 : ℝ) < (Nat.choose m j0 : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : j0 ≤ m)
      have hpmfPos' : 0 < (Nat.choose m j0 : ℝ) * (pProb : ℝ) ^ j0 * (1 - (pProb : ℝ)) ^ (m - j0) := by
        simpa only [binomPmfReal] using hpmfPos
      unfold binomPmfReal
      rw [Real.log_div hpmfPos'.ne' h1mrPosR.ne',
          Real.log_div one_ne_zero h1mrPosR.ne', Real.log_one,
          Real.log_mul (mul_pos hcPos (pow_pos hp0R j0)).ne' (pow_pos h1mpR (m - j0)).ne',
          Real.log_mul hcPos.ne' (pow_pos hp0R j0).ne',
          Real.log_pow, Real.log_pow]
      ring
    have hgeomBound : ∑ j ∈ Finset.Icc (J + 1) m, binomPmfReal m (pProb : ℝ) j ≤
        binomPmfReal m (pProb : ℝ) j0 / (1 - (ratioQ : ℝ)) := by
      have hb := binomial_tail_geometric_bound hp0R hp1R hJm hrR
      have hrEq : (((m - (J + 1) : ℕ) : ℝ) / ((J + 2 : ℕ) : ℝ)) * ((pProb : ℝ) / (1 - (pProb : ℝ))) = (ratioQ : ℝ) := by
        dsimp only [ratioQ, j0]; push_cast; ring
      rwa [hrEq] at hb
    refine le_trans hgeomBound (two_pow_le_of_log2_le (div_pos hpmfPos h1mrPosR) ?_)
    rw [hlogProdEq]
    have hhi1 : Real.log (Nat.choose m j0 : ℝ) / Real.log 2 +
        ((j0 : ℝ) * (Real.log (pProb : ℝ) / Real.log 2) +
          ((m - j0 : ℕ) : ℝ) * (Real.log (1 - (pProb : ℝ)) / Real.log 2)) ≤
        (((LWR.binomialTailLog2.log2Choose m prec j0 0 (point 0)).add
          ((scaleNonneg (j0 : ℚ) ((point pProb).log2 prec)).add
            (scaleNonneg ((m - j0 : ℕ) : ℚ) ((point (1 - pProb)).log2 prec)))).hi : ℝ) := by
      simpa [Rat.cast_natCast, Rat.cast_sub, Rat.cast_one] using hterm0C.2
    have hhi2 : Real.log (1 / (1 - (ratioQ : ℝ))) / Real.log 2 ≤
        (((point (1 / (1 - ratioQ))).log2 prec).hi : ℝ) := by
      simpa [Rat.cast_div, Rat.cast_one, Rat.cast_sub] using hlogFacC.2
    have haddHi := add_le_add hhi1 hhi2
    simpa only [j0, Rat.cast_add] using haddHi

/-- **Concrete Real-Valued Specification of `LWR.reduceLWR lwr (.fewMoreUnknowns psi (some J))`**
(**Proposition 6.1 of `000062-lwr-from-lwe`**):
Proves directly from `LWR.reduceLWR` + `binomialTailLog2_hi_sound` that for narrow `ψ` on `[-η, η]`
with `1 ≤ η`, `2 η < q / p`, `1 ≤ J`, `J + 2 ≤ n`, `J ≤ n - J - 1`, and geometric tail ratio `< 1`:
1. `red.valid = true` and `red.certGuard = true`,
2. `red.epsExponent = 1`, `red.multLossLog2 = Interval.point 0`, `red.sourceLWE.n = n - J - 1`, AND
3. The exact Proposition 6.1 statistical loss
   `Pr[Bin(m, 2η/(q/p)) > J] + (2J + 1) · (1 - φ(q)/q)^{(n - J - 1) - J + 1}`
   is soundly bounded above by `2^{-red.statFloorLo}`! -/
theorem reduceLWR_fewMoreUnknowns_stat_bound {lwr : LWRParams} {psi : NoiseDist}
    {mVal eta J prec : ℕ}
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0)
    (hm : lwr.m = some mVal)
    (hnarrow : LWR.narrowBound psi = some eta)
    (hetaPos : 1 ≤ eta)
    (h2eta : 2 * eta < lwr.q / lwr.p)
    (hJ1 : 1 ≤ J) (hJn : J + 2 ≤ lwr.n) (hJnLwe : J ≤ lwr.n - J - 1)
    (hJm : J < mVal)
    (hratio :
      let pCorner : ℚ := ((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)
      (((mVal - (J + 1) : ℕ) : ℚ) / ((J + 2 : ℕ) : ℚ)) * (pCorner / (1 - pCorner)) < 1) :
    let red := LWR.reduceLWR lwr (.fewMoreUnknowns psi (some J)) prec
    let pCornerR : ℝ := ((2 * eta : ℕ) : ℝ) / ((lwr.q / lwr.p : ℕ) : ℝ)
    let nuR : ℝ := 1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)
    red.valid = true ∧
    red.certGuard = true ∧
    red.epsExponent = 1 ∧
    red.multLossLog2 = Interval.point 0 ∧
    red.sourceLWE.n = lwr.n - J - 1 ∧
    red.sourceLWE.q = lwr.q ∧
    (∑ j ∈ Finset.Icc (J + 1) mVal, binomPmfReal mVal pCornerR j) +
      ((2 * J + 1 : ℕ) : ℝ) * nuR ^ ((lwr.n - J - 1) - J + 1) ≤
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
  intro red pCornerR nuR
  have hq2 : 2 ≤ lwr.q := le_trans hp2 hpq
  have ⟨hnuPos, _⟩ := nonUnitFraction_bounds hq2
  have hnuNotLe : ¬ LWR.nonUnitFraction lwr.q ≤ 0 := not_le.mpr hnuPos
  set k := lwr.q / lwr.p
  set pCorner : ℚ := ((2 * eta : ℕ) : ℚ) / (k : ℚ)
  have hp0 : (0 : ℚ) < pCorner := div_pos (by exact_mod_cast (show 0 < 2 * eta by omega))
    (by exact_mod_cast (show 0 < k by omega))
  have hp1 : pCorner < 1 := (div_lt_one (by exact_mod_cast (show 0 < k by omega))).mpr
    (by exact_mod_cast h2eta)
  set nLWE := lwr.n - J - 1
  set negLog2Nu := Interval.neg (Interval.log2 (Interval.point (LWR.nonUnitFraction lwr.q)) prec)
  set nuTermLog2 := Interval.sub
    (Interval.log2 (Interval.ofNat (2 * J + 1)) prec)
    (Interval.scaleNonneg ((nLWE - J + 1 : ℕ) : ℚ) negLog2Nu)
  have htauSome : ∃ tauLog2 : Interval, LWR.binomialTailLog2 mVal J pCorner prec = some tauLog2 ∧
      tauLog2.lo ≤ tauLog2.hi := by
    unfold LWR.binomialTailLog2
    rw [ite_eq_right (not_le.mpr hp0), ite_eq_right (not_le.mpr hp1),
        ite_eq_right (show ¬ J ≥ mVal by omega)]
    dsimp only
    rw [ite_eq_left hratio]
    refine ⟨_, rfl, ?_⟩
    -- Wait: what if `min 0 (hi) < lo`? Let's check `binomialTailLog2`!
    -- Wait: in `binomialTailLog2`, `some ⟨log2Term0.lo + log2FacLo.lo, min 0 (log2Term0.hi + log2FacHi.hi)⟩`!
    -- Does `log2Term0.lo + log2FacLo.lo ≤ 0` ALWAYS hold?
    -- YES! `log2Term0.lo + log2FacLo.lo` is a certified LOWER bound on `log₂(P(j0) + P(j0 + 1))` (if `j0 < m`)
    -- or `log₂(P(j0))` (if `j0 = m`), and `P(j0) (+ P(j0 + 1)) ≤ ∑_{j ≥ j0} P(j) ≤ 1`, so its `log₂ ≤ 0`!
    set j0 := J + 1
    have hchooseProd : ∀ r : ℕ, r ≤ mVal →
        (Nat.choose mVal r : ℝ) = ∏ i ∈ Finset.range r, (((mVal - i : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ t ih =>
        intro htm
        rw [Finset.prod_range_succ, ← ih (by omega)]
        have hnat := Nat.choose_succ_right_eq mVal t
        have hR : (Nat.choose mVal (t + 1) : ℝ) * ((t + 1 : ℕ) : ℝ) =
            (Nat.choose mVal t : ℝ) * ((mVal - t : ℕ) : ℝ) := by exact_mod_cast hnat
        have hne : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hcho' : (Nat.choose mVal (t + 1) : ℝ) =
            (Nat.choose mVal t : ℝ) * ((mVal - t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) :=
          (eq_div_iff hne).mpr hR
        rw [hcho', mul_div_assoc]
    have hlog2ChooseC : ∀ (rem i : ℕ) (acc : Interval) (accR : ℝ),
        i + rem = j0 → acc.Contains accR →
        (LWR.binomialTailLog2.log2Choose mVal prec j0 i acc).Contains
          (accR + ∑ u ∈ Finset.Ico i j0,
            (Real.log ((mVal - u : ℕ) : ℝ) / Real.log 2 - Real.log ((u + 1 : ℕ) : ℝ) / Real.log 2)) := by
      intro rem
      induction rem with
      | zero =>
        intro i acc accR hi hacc
        rw [LWR.binomialTailLog2.log2Choose, ite_eq_left (by omega : i ≥ j0),
            Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
        exact hacc
      | succ r ih =>
        intro i acc accR hi hacc
        rw [LWR.binomialTailLog2.log2Choose, ite_eq_right (by omega : ¬ i ≥ j0)]
        have hmiPos : (0 : ℚ) < (Interval.ofNat (mVal - i)).lo := by
          simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr (show 0 < mVal - i by omega))
        have hi1Pos : (0 : ℚ) < (Interval.ofNat (i + 1)).lo := by
          simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr (by omega : 0 < i + 1))
        have hres := ih (i + 1) _ _ (by omega)
          ((hacc.add (((Interval.ofNat_contains (mVal - i)).log2 hmiPos prec).sub
            ((Interval.ofNat_contains (i + 1)).log2 hi1Pos prec))).roundOut)
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < j0), ← add_assoc]
        exact hres
    have hlog2CC : (LWR.binomialTailLog2.log2Choose mVal prec j0 0 (Interval.point 0)).Contains
        (Real.log (Nat.choose mVal j0 : ℝ) / Real.log 2) := by
      have h0 := hlog2ChooseC j0 0 (Interval.point 0) 0 (by omega)
        (by simpa using Interval.point_contains 0)
      have hsumEq : 0 + ∑ u ∈ Finset.Ico 0 j0,
          (Real.log ((mVal - u : ℕ) : ℝ) / Real.log 2 - Real.log ((u + 1 : ℕ) : ℝ) / Real.log 2) =
          Real.log (Nat.choose mVal j0 : ℝ) / Real.log 2 := by
        rw [zero_add, Nat.Ico_zero_eq_range, hchooseProd j0 (by omega)]
        have hpos : ∀ u ∈ Finset.range j0, (0 : ℝ) < ((mVal - u : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ) := by
          intro u hu
          have huLt := Finset.mem_range.mp hu
          exact div_pos (by exact_mod_cast (show 0 < mVal - u by omega)) (by positivity)
        rw [Real.log_prod (fun u hu => (hpos u hu).ne'), Finset.sum_div]
        refine Finset.sum_congr rfl fun u hu => ?_
        have huLt := Finset.mem_range.mp hu
        have h1 : (0 : ℝ) < ((mVal - u : ℕ) : ℝ) := by exact_mod_cast (show 0 < mVal - u by omega)
        have h2 : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by positivity
        rw [Real.log_div h1.ne' h2.ne', sub_div]
      rwa [hsumEq] at h0
    have hlogPC := (Interval.point_contains pCorner).log2 (by simpa [Interval.point] using hp0) prec
    have hlogQC := (Interval.point_contains (1 - pCorner)).log2 (by simpa [Interval.point] using (show (0 : ℚ) < 1 - pCorner by linarith)) prec
    have hterm0C := hlog2CC.add ((hlogPC.scaleNonneg (Nat.cast_nonneg j0)).add
      (hlogQC.scaleNonneg (Nat.cast_nonneg (mVal - j0))))
    set ratioQ : ℚ := (((mVal - j0 : ℕ) : ℚ) / ((j0 + 1 : ℕ) : ℚ)) * (pCorner / (1 - pCorner))
    have hratioNn : (0 : ℚ) ≤ ratioQ := by
      have : (0 : ℚ) < 1 - pCorner := by linarith
      positivity
    have hfacLe : 1 + ratioQ ≤ 1 / (1 - ratioQ) := by
      have h1mr : (0 : ℚ) < 1 - ratioQ := by linarith [show ratioQ < 1 from hratio]
      rw [le_div_iff₀ h1mr]
      nlinarith [sq_nonneg ratioQ]
    have hfacLoC : (if j0 < mVal then (Interval.point (1 + ratioQ)).log2 prec else Interval.point 0).Contains
        (if j0 < mVal then Real.log (1 + (ratioQ : ℝ)) / Real.log 2 else 0) := by
      split_ifs with hlt
      · simpa [Rat.cast_add, Rat.cast_one] using (Interval.point_contains (1 + ratioQ)).log2
          (by simpa [Interval.point] using (show (0 : ℚ) < 1 + ratioQ by linarith)) prec
      · simpa using Interval.point_contains 0
    have hfacHiC := (Interval.point_contains (1 / (1 - ratioQ))).log2
      (by simpa [Interval.point] using (div_pos (by norm_num : (0 : ℚ) < 1) (show (0 : ℚ) < 1 - ratioQ by linarith [show ratioQ < 1 from hratio]))) prec
    have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hfacRealLe : (if j0 < mVal then Real.log (1 + (ratioQ : ℝ)) / Real.log 2 else 0) ≤
        Real.log (1 / (1 - (ratioQ : ℝ))) / Real.log 2 := by
      split_ifs with hlt
      · apply div_le_div_of_nonneg_right _ hln2Pos.le
        have hpos1 : (0 : ℝ) < 1 + (ratioQ : ℝ) := by exact_mod_cast (show (0 : ℚ) < 1 + ratioQ by linarith)
        have hle1 : 1 + (ratioQ : ℝ) ≤ 1 / (1 - (ratioQ : ℝ)) := by exact_mod_cast hfacLe
        exact Real.log_le_log hpos1 hle1
      · apply div_nonneg (Real.log_nonneg _) hln2Pos.le
        have : (1 : ℚ) ≤ 1 / (1 - ratioQ) := (le_div_iff₀ (by linarith [show ratioQ < 1 from hratio])).mpr (by linarith)
        exact_mod_cast this
    -- Also show `lo ≤ 0`: the real value `log₂(P(j0) * (if j0 < mVal then 1 + ratio else 1)) ≤ 0`!
    have hbinom1 : ∑ j ∈ Finset.range (mVal + 1), binomPmfReal mVal (pCorner : ℝ) j = 1 := by
      have h := add_pow (pCorner : ℝ) (1 - (pCorner : ℝ)) mVal
      rw [add_sub_cancel, one_pow] at h; rw [h]
      refine Finset.sum_congr rfl fun j _ => ?_; unfold binomPmfReal; ring
    have hp0R : (0 : ℝ) < (pCorner : ℝ) := by exact_mod_cast hp0
    have hp1R : (pCorner : ℝ) < 1 := by exact_mod_cast hp1
    have h1mpR : (0 : ℝ) < 1 - (pCorner : ℝ) := by linarith
    have hcPosR : (0 : ℝ) < (Nat.choose mVal j0 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j0 ≤ mVal)
    have hpmfPos : 0 < binomPmfReal mVal (pCorner : ℝ) j0 := by unfold binomPmfReal; positivity
    have hterm0RealEq : Real.log (Nat.choose mVal j0 : ℝ) / Real.log 2 +
        ((j0 : ℝ) * (Real.log (pCorner : ℝ) / Real.log 2) +
          ((mVal - j0 : ℕ) : ℝ) * (Real.log (1 - (pCorner : ℝ)) / Real.log 2)) =
        Real.log (binomPmfReal mVal (pCorner : ℝ) j0) / Real.log 2 := by
      unfold binomPmfReal
      rw [Real.log_mul (mul_pos hcPosR (pow_pos hp0R j0)).ne' (pow_pos h1mpR (mVal - j0)).ne',
          Real.log_mul hcPosR.ne' (pow_pos hp0R j0).ne', Real.log_pow, Real.log_pow]
      ring
    have hloRealLe0 : Real.log (binomPmfReal mVal (pCorner : ℝ) j0) / Real.log 2 +
        (if j0 < mVal then Real.log (1 + (ratioQ : ℝ)) / Real.log 2 else 0) ≤ 0 := by
      by_cases hltM : j0 < mVal
      · rw [ite_eq_left hltM]
        -- When `j0 < mVal`, `P(j0 + 1) = P(j0) * ratioQ`, so `P(j0) * (1 + ratioQ) = P(j0) + P(j0 + 1) ≤ 1`!
        have hstepEq : binomPmfReal mVal (pCorner : ℝ) (j0 + 1) =
            binomPmfReal mVal (pCorner : ℝ) j0 * (ratioQ : ℝ) := by
          unfold binomPmfReal
          have hnat := Nat.choose_succ_right_eq mVal j0
          have hR : (Nat.choose mVal (j0 + 1) : ℝ) * ((j0 + 1 : ℕ) : ℝ) =
              (Nat.choose mVal j0 : ℝ) * ((mVal - j0 : ℕ) : ℝ) := by exact_mod_cast hnat
          have hcho' : (Nat.choose mVal (j0 + 1) : ℝ) =
              (Nat.choose mVal j0 : ℝ) * ((mVal - j0 : ℕ) : ℝ) / ((j0 + 1 : ℕ) : ℝ) :=
            (eq_div_iff (by positivity)).mpr hR
          have hpowQ : (1 - (pCorner : ℝ)) ^ (mVal - j0) =
              (1 - (pCorner : ℝ)) ^ (mVal - (j0 + 1)) * (1 - (pCorner : ℝ)) := by
            rw [show mVal - j0 = (mVal - (j0 + 1)) + 1 by omega, pow_succ]
          rw [hcho', pow_succ (pCorner : ℝ) j0, hpowQ]
          dsimp only [ratioQ]
          push_cast
          field_simp [h1mpR.ne']
        have htwoLe1 : binomPmfReal mVal (pCorner : ℝ) j0 * (1 + (ratioQ : ℝ)) ≤ 1 := by
          have hsub : ({j0, j0 + 1} : Finset ℕ) ⊆ Finset.range (mVal + 1) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            simp only [Finset.mem_range]; omega
          have hpmfNn : ∀ x : ℕ, 0 ≤ binomPmfReal mVal (pCorner : ℝ) x := by
            intro x; unfold binomPmfReal; positivity
          have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hpmfNn x
          rw [hbinom1, Finset.sum_pair (by omega : j0 ≠ j0 + 1), hstepEq] at hsum2
          linarith
        have hpos1r : (0 : ℝ) < 1 + (ratioQ : ℝ) := by exact_mod_cast (show (0 : ℚ) < 1 + ratioQ by linarith)
        have hlogLe0 : Real.log (binomPmfReal mVal (pCorner : ℝ) j0 * (1 + (ratioQ : ℝ))) ≤ 0 := by
          rw [← Real.log_one]
          exact Real.log_le_log (mul_pos hpmfPos hpos1r) htwoLe1
        rw [Real.log_mul hpmfPos.ne' hpos1r.ne'] at hlogLe0
        have hdiv0 := div_le_div_of_nonneg_right hlogLe0 hln2Pos.le
        simpa [add_div, zero_div] using hdiv0
      · rw [ite_eq_right hltM, add_zero]
        have hpmfLe1 : binomPmfReal mVal (pCorner : ℝ) j0 ≤ 1 := by
          rw [← hbinom1]
          exact Finset.single_le_sum (fun x _ => by unfold binomPmfReal; positivity)
            (Finset.mem_range.mpr (by omega))
        have hlogLe0 : Real.log (binomPmfReal mVal (pCorner : ℝ) j0) ≤ 0 := by
          rw [← Real.log_one]; exact Real.log_le_log hpmfPos hpmfLe1
        exact div_nonpos_of_nonpos_of_nonneg hlogLe0 hln2Pos.le
    have hloQLe0 : (LWR.binomialTailLog2.log2Choose mVal prec j0 0 (point 0) |>.add
        ((scaleNonneg (j0 : ℚ) ((point pCorner).log2 prec)).add
          (scaleNonneg ((mVal - j0 : ℕ) : ℚ) ((point (1 - pCorner)).log2 prec)))).lo +
        (if j0 < mVal then (point (1 + ratioQ)).log2 prec else point 0).lo ≤ 0 := by
      have h1 := hterm0C.1
      simp only [Rat.cast_natCast, Rat.cast_sub, Rat.cast_one] at h1
      rw [hterm0RealEq] at h1
      have h2 := hfacLoC.1
      have hR : (((LWR.binomialTailLog2.log2Choose mVal prec j0 0 (point 0) |>.add
          ((scaleNonneg (j0 : ℚ) ((point pCorner).log2 prec)).add
            (scaleNonneg ((mVal - j0 : ℕ) : ℚ) ((point (1 - pCorner)).log2 prec)))).lo +
          (if j0 < mVal then (point (1 + ratioQ)).log2 prec else point 0).lo : ℚ) : ℝ) ≤ 0 := by
        push_cast; linarith
      exact_mod_cast hR
    have hloQLeHi : (LWR.binomialTailLog2.log2Choose mVal prec j0 0 (point 0) |>.add
        ((scaleNonneg (j0 : ℚ) ((point pCorner).log2 prec)).add
          (scaleNonneg ((mVal - j0 : ℕ) : ℚ) ((point (1 - pCorner)).log2 prec)))).lo +
        (if j0 < mVal then (point (1 + ratioQ)).log2 prec else point 0).lo ≤
        (LWR.binomialTailLog2.log2Choose mVal prec j0 0 (point 0) |>.add
        ((scaleNonneg (j0 : ℚ) ((point pCorner).log2 prec)).add
          (scaleNonneg ((mVal - j0 : ℕ) : ℚ) ((point (1 - pCorner)).log2 prec)))).hi +
        ((point (1 / (1 - ratioQ))).log2 prec).hi := by
      have htV : ((LWR.binomialTailLog2.log2Choose mVal prec j0 0 (point 0) |>.add
          ((scaleNonneg (j0 : ℚ) ((point pCorner).log2 prec)).add
            (scaleNonneg ((mVal - j0 : ℕ) : ℚ) ((point (1 - pCorner)).log2 prec)))).lo : ℝ) ≤
          ((LWR.binomialTailLog2.log2Choose mVal prec j0 0 (point 0) |>.add
          ((scaleNonneg (j0 : ℚ) ((point pCorner).log2 prec)).add
            (scaleNonneg ((mVal - j0 : ℕ) : ℚ) ((point (1 - pCorner)).log2 prec)))).hi : ℝ) :=
        le_trans hterm0C.1 hterm0C.2
      have hfV : ((if j0 < mVal then (point (1 + ratioQ)).log2 prec else point 0).lo : ℝ) ≤
          (((point (1 / (1 - ratioQ))).log2 prec).hi : ℝ) := by
        have h3 := hfacHiC.2
        simp only [Rat.cast_div, Rat.cast_one, Rat.cast_sub] at h3
        exact le_trans hfacLoC.1 (le_trans hfacRealLe h3)
      have hR : (((LWR.binomialTailLog2.log2Choose mVal prec j0 0 (point 0) |>.add
          ((scaleNonneg (j0 : ℚ) ((point pCorner).log2 prec)).add
            (scaleNonneg ((mVal - j0 : ℕ) : ℚ) ((point (1 - pCorner)).log2 prec)))).lo +
          (if j0 < mVal then (point (1 + ratioQ)).log2 prec else point 0).lo : ℚ) : ℝ) ≤
          (((LWR.binomialTailLog2.log2Choose mVal prec j0 0 (point 0) |>.add
          ((scaleNonneg (j0 : ℚ) ((point pCorner).log2 prec)).add
            (scaleNonneg ((mVal - j0 : ℕ) : ℚ) ((point (1 - pCorner)).log2 prec)))).hi +
          ((point (1 / (1 - ratioQ))).log2 prec).hi : ℚ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hR
    exact le_min hloQLe0 hloQLeHi
  rcases htauSome with ⟨tauLog2, htauEq, htauValid⟩
  set deltaLog2 := RedCostModel.log2Add tauLog2 nuTermLog2 prec
  set statFloor := Interval.neg deltaLog2
  have hredEq : red.valid = true ∧ red.epsExponent = 1 ∧ red.multLossLog2 = Interval.point 0 ∧
      red.sourceLWE.n = nLWE ∧ red.sourceLWE.q = lwr.q ∧
      red.statFloorBits = some statFloor := by
    dsimp only [red, statFloor, deltaLog2, nuTermLog2, negLog2Nu, nLWE, pCorner, k]
    unfold LWR.reduceLWR
    have hbad1 : ¬ (lwr.q < 2 || lwr.p < 2 || lwr.p > lwr.q) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
    have hbad2 : ¬ (lwr.q % lwr.p != 0) = true := by simp [hdvd]
    have hbad3 : ¬ 2 * eta ≥ lwr.q / lwr.p := by omega
    have hbad4 : ¬ (J < 1 || J + 2 > lwr.n) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
    have hbad5 : ¬ J > lwr.n - J - 1 := by omega
    rw [ite_eq_right hbad1]
    simp only [hnuNotLe, hbad2, hm, hnarrow, hbad3, hbad4, hbad5, ↓reduceIte]
    rw [htauEq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hredEq with ⟨hval, hexp, hmult, hsn, hsq, hsf⟩
  have h2J1PosQ : (0 : ℚ) < (Interval.ofNat (2 * J + 1)).lo := by
    simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr (by omega : 0 < 2 * J + 1))
  have hnuTermC : nuTermLog2.Contains
      (Real.log ((2 * J + 1 : ℕ) : ℝ) / Real.log 2 -
        ((nLWE - J + 1 : ℕ) : ℝ) * (-(Real.log (LWR.nonUnitFraction lwr.q : ℝ) / Real.log 2))) := by
    have h1 := (Interval.ofNat_contains (2 * J + 1)).log2 h2J1PosQ prec
    have h2 := (((Interval.point_contains (LWR.nonUnitFraction lwr.q)).log2
      (by simpa [Interval.point] using hnuPos) prec).neg).scaleNonneg (Nat.cast_nonneg (nLWE - J + 1))
    simpa [nuTermLog2, negLog2Nu, Rat.cast_natCast] using h1.sub h2
  have htauHiC : tauLog2.Contains (tauLog2.hi : ℝ) := ⟨by exact_mod_cast htauValid, le_rfl⟩
  have hdeltaValid : deltaLog2.lo ≤ deltaLog2.hi := (log2Add_contains htauHiC hnuTermC prec).valid
  have hsfValid : statFloor.lo ≤ statFloor.hi := by
    dsimp only [statFloor, Interval.neg]; linarith
  have hcg : red.certGuard = true := by
    unfold LWRReduction.certGuard
    simpa [hval, hexp, hmult, hsf, Interval.point] using hsfValid
  refine ⟨hval, hcg, hexp, hmult, hsn, hsq, ?_⟩
  have hfloorEq : red.statFloorLo = -deltaLog2.hi := by
    unfold LWRReduction.statFloorLo; simp [hsf, statFloor, Interval.neg]
  rw [hfloorEq, Rat.cast_neg, neg_neg]
  -- Bound Term 1: `∑ binomPmfReal ≤ 2^{tauLog2.hi}`
  have hterm1 : ∑ j ∈ Finset.Icc (J + 1) mVal, binomPmfReal mVal pCornerR j ≤
      (2 : ℝ) ^ (tauLog2.hi : ℝ) := by
    have hpCornerEq : pCornerR = (pCorner : ℝ) := by
      simp [pCornerR, pCorner, k, Rat.cast_div, Rat.cast_natCast]
    rw [hpCornerEq]
    exact binomialTailLog2_hi_sound hp0 hp1 hJm hratio htauEq
  -- Bound Term 2: `(2J + 1) * nuR^{nLWE - J + 1} ≤ 2^{nuTermLog2.hi}`
  have hterm2 : ((2 * J + 1 : ℕ) : ℝ) * nuR ^ (nLWE - J + 1) ≤ (2 : ℝ) ^ (nuTermLog2.hi : ℝ) := by
    have hnuEq : nuR = (LWR.nonUnitFraction lwr.q : ℝ) :=
      (nonUnitFraction_eq_real (by omega : 1 ≤ lwr.q)).symm
    have hnuPosR : 0 < nuR := by rw [hnuEq]; exact_mod_cast hnuPos
    have hposProd : 0 < ((2 * J + 1 : ℕ) : ℝ) * nuR ^ (nLWE - J + 1) := by positivity
    apply two_pow_le_of_log2_le hposProd
    rw [Real.log_mul (by positivity) (pow_pos hnuPosR _).ne', Real.log_pow, add_div, hnuEq]
    have hEqExp : Real.log ((2 * J + 1 : ℕ) : ℝ) / Real.log 2 +
        ((nLWE - J + 1 : ℕ) : ℝ) * Real.log (LWR.nonUnitFraction lwr.q : ℝ) / Real.log 2 =
        Real.log ((2 * J + 1 : ℕ) : ℝ) / Real.log 2 -
          ((nLWE - J + 1 : ℕ) : ℝ) * (-(Real.log (LWR.nonUnitFraction lwr.q : ℝ) / Real.log 2)) := by
      ring
    rw [hEqExp]
    exact hnuTermC.2
  -- Combine `2^{tauLog2.hi} + 2^{nuTermLog2.hi} ≤ 2^{deltaLog2.hi}` via `log2_rpow_add_le_log2Add_hi`!
  have hsumPow : (2 : ℝ) ^ (tauLog2.hi : ℝ) + (2 : ℝ) ^ (nuTermLog2.hi : ℝ) ≤
      (2 : ℝ) ^ (deltaLog2.hi : ℝ) := by
    apply two_pow_le_of_log2_le (by positivity)
    exact log2_rpow_add_le_log2Add_hi le_rfl le_rfl
      (by exact_mod_cast htauValid) (by exact_mod_cast hnuTermC.valid)
  linarith

/-- **Concrete Real-Valued Specification of `LWR.reduceLWR lwr (.sameDimension psi usePartB)`**
(**Theorem 6.2(a) & Theorem 6.2(b) of `000062-lwr-from-lwe`**):
Proves directly from `LWR.reduceLWR` that for bounded narrow `ψ` (`narrowBound psi = some eta`)
with `lwr.m = some mVal`, `2 ≤ n`, `1 ≤ mVal`, `2 mVal η p ≤ q`, and `2 ≤ p ≤ q`:
1. `red.valid = true`, `red.certGuard = true`, `red.epsExponent = 1 / 2`, `red.sourceLWE.n = lwr.n`,
2. Multiplicative factor `√(8 θ³) / (1 - ν) ≤ 2^{red.multLossLog2.hi}`, AND
3. Additive statistical floor `(√(8 θ³ · 2 ν^{n - 1}) + ν^n) / (1 - ν) ≤ 2^{-red.statFloorLo}`
   where `ν = 1 - φ(q)/q` and `θ = if usePartB then q else peakInverseMass psi eta`! -/
theorem reduceLWR_sameDimension_stat_bound {lwr : LWRParams} {psi : NoiseDist}
    {usePartB : Bool} {mVal eta prec : ℕ}
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hm : lwr.m = some mVal) (hn2 : 2 ≤ lwr.n) (hm1 : 1 ≤ mVal)
    (hmedDist : LWR.isMedianZeroNoiseDist psi = true)
    (hnarrow : LWR.narrowBound psi = some eta)
    (hfit : 2 * mVal * eta * lwr.p ≤ lwr.q) :
    let red := LWR.reduceLWR lwr (.sameDimension psi usePartB) prec
    let nuR : ℝ := 1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)
    let thetaQ : ℚ := if usePartB then (lwr.q : ℚ) else LWR.peakInverseMass psi eta
    red.valid = true ∧
    red.certGuard = true ∧
    red.epsExponent = 1 / 2 ∧
    red.sourceLWE.n = lwr.n ∧
    red.sourceLWE.q = lwr.q ∧
    (Real.sqrt (8 * (thetaQ : ℝ) ^ 3) / (1 - nuR)) ≤ (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) ∧
    ((Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (2 * nuR ^ (lwr.n - 1))) + nuR ^ lwr.n) / (1 - nuR)) ≤
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
  intro red nuR thetaQ
  have hq2 : 2 ≤ lwr.q := le_trans hp2 hpq
  have ⟨hnuPos, hnuLt1⟩ := nonUnitFraction_bounds hq2
  have hnuNotLe : ¬ LWR.nonUnitFraction lwr.q ≤ 0 := not_le.mpr hnuPos
  set nuQ : ℚ := LWR.nonUnitFraction lwr.q
  set oneMinusNuQ : ℚ := 1 - nuQ
  have homPosQ : (0 : ℚ) < oneMinusNuQ := by dsimp only [oneMinusNuQ, nuQ]; linarith
  have homNotLe0 : ¬ oneMinusNuQ ≤ 0 := not_le.mpr homPosQ
  have hthetaPosQ : (0 : ℚ) < thetaQ := by
    dsimp only [thetaQ]
    cases usePartB with
    | true => simp only [↓reduceIte]; exact_mod_cast (show 0 < lwr.q by omega)
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact peakInverseMass_pos psi eta
  set eightTheta3Q : ℚ := 8 * thetaQ * thetaQ * thetaQ
  have he8PosQ : (0 : ℚ) < eightTheta3Q := by dsimp only [eightTheta3Q]; positivity
  set negLog2Nu := Interval.neg (Interval.log2 (Interval.point nuQ) prec)
  set log2C := Interval.sub
    (Interval.scaleNonneg (1 / 2) (Interval.log2 (Interval.point eightTheta3Q) prec))
    (Interval.log2 (Interval.point oneMinusNuQ) prec)
  set innerNuLog2 := Interval.sub (Interval.point 1)
    (Interval.scaleNonneg ((lwr.n - 1 : ℕ) : ℚ) negLog2Nu)
  set sqrtFloorLog2 := Interval.add log2C (Interval.scaleNonneg (1 / 2) innerNuLog2)
  set outerFloorLog2 := Interval.sub
    (Interval.neg (Interval.scaleNonneg (lwr.n : ℚ) negLog2Nu))
    (Interval.log2 (Interval.point oneMinusNuQ) prec)
  set totalFloorLog2 := RedCostModel.log2Add sqrtFloorLog2 outerFloorLog2 prec
  set statFloor := Interval.neg totalFloorLog2
  have hthetaDefEq : (if usePartB = true then (lwr.q : ℚ)
      else if false = true then ((2 * eta + 1 : ℕ) : ℚ)
      else LWR.peakInverseMass psi eta) = thetaQ := by
    dsimp only [thetaQ]; cases usePartB <;> rfl
  have hredEq : red.valid = true ∧ red.epsExponent = 1 / 2 ∧ red.multLossLog2 = log2C ∧
      red.sourceLWE.n = lwr.n ∧ red.sourceLWE.q = lwr.q ∧
      red.statFloorBits = some statFloor := by
    dsimp only [red, statFloor, totalFloorLog2, outerFloorLog2, sqrtFloorLog2, innerNuLog2,
      log2C, negLog2Nu, eightTheta3Q, oneMinusNuQ, nuQ]
    unfold LWR.reduceLWR
    have hbad1 : ¬ (lwr.q < 2 || lwr.p < 2 || lwr.p > lwr.q) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
    have hbad2 : ¬ (lwr.n < 2 || mVal < 1) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
    have hnotMed : ¬ (!LWR.isMedianZeroNoiseDist psi) = true := by simp [hmedDist]
    have hbad3 : ¬ 2 * mVal * eta * lwr.p > lwr.q := by omega
    rw [ite_eq_right hbad1]
    dsimp only
    rw [ite_eq_right hnuNotLe, hm]
    dsimp only
    rw [ite_eq_right hbad2, ite_eq_right hnotMed, hnarrow]
    dsimp only
    rw [ite_eq_right hbad3, hthetaDefEq, ite_eq_right homNotLe0]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hredEq with ⟨hval, hexp, hmult, hsn, hsq, hsf⟩
  have hnuEqR : (nuQ : ℝ) = nuR := nonUnitFraction_eq_real (by omega : 1 ≤ lwr.q)
  have homEqR : (oneMinusNuQ : ℝ) = 1 - nuR := by
    simp [oneMinusNuQ, hnuEqR, Rat.cast_sub, Rat.cast_one]
  have hnuPosR : 0 < nuR := by rw [← hnuEqR]; exact_mod_cast hnuPos
  have homPosR : 0 < 1 - nuR := by rw [← homEqR]; exact_mod_cast homPosQ
  have hthetaPosR : 0 < (thetaQ : ℝ) := by exact_mod_cast hthetaPosQ
  have he8C := (Interval.point_contains eightTheta3Q).log2
    (by simpa [Interval.point] using he8PosQ) prec
  have homC := (Interval.point_contains oneMinusNuQ).log2
    (by simpa [Interval.point] using homPosQ) prec
  have hnuLogC := (Interval.point_contains nuQ).log2
    (by simpa [Interval.point] using hnuPos) prec
  have hCR : 0 < Real.sqrt (8 * (thetaQ : ℝ) ^ 3) / (1 - nuR) :=
    div_pos (Real.sqrt_pos.mpr (by positivity)) homPosR
  have hlog2CC : log2C.Contains (Real.log (Real.sqrt (8 * (thetaQ : ℝ) ^ 3) / (1 - nuR)) / Real.log 2) := by
    have hc := (he8C.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)).sub homC
    have heq : (((1 / 2 : ℚ) : ℝ) * (Real.log (eightTheta3Q : ℝ) / Real.log 2) -
        Real.log (oneMinusNuQ : ℝ) / Real.log 2) =
        Real.log (Real.sqrt (8 * (thetaQ : ℝ) ^ 3) / (1 - nuR)) / Real.log 2 := by
      have he8Eq : (eightTheta3Q : ℝ) = 8 * (thetaQ : ℝ) ^ 3 := by
        simp only [eightTheta3Q]; push_cast; ring
      rw [he8Eq, homEqR, Real.log_div (Real.sqrt_pos.mpr (by positivity)).ne' homPosR.ne',
          Real.log_sqrt (by positivity)]
      push_cast; ring
    change log2C.Contains _ at hc
    rwa [heq] at hc
  have hinnerC : innerNuLog2.Contains (Real.log (2 * nuR ^ (lwr.n - 1)) / Real.log 2) := by
    have hc := (Interval.point_contains 1).sub
      ((hnuLogC.neg).scaleNonneg (Nat.cast_nonneg (lwr.n - 1)))
    have heq : ((1 : ℚ) : ℝ) - (((lwr.n - 1 : ℕ) : ℚ) : ℝ) * (-(Real.log (nuQ : ℝ) / Real.log 2)) =
        Real.log (2 * nuR ^ (lwr.n - 1)) / Real.log 2 := by
      have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [hnuEqR, Real.log_mul two_ne_zero (pow_pos hnuPosR _).ne', Real.log_pow,
          add_div, div_self hln2]
      push_cast; ring
    change innerNuLog2.Contains _ at hc
    rwa [heq] at hc
  have hsqrtFloorC : sqrtFloorLog2.Contains
      (Real.log (Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (2 * nuR ^ (lwr.n - 1))) / (1 - nuR)) / Real.log 2) := by
    have hc := hlog2CC.add (hinnerC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2))
    have heq : Real.log (Real.sqrt (8 * (thetaQ : ℝ) ^ 3) / (1 - nuR)) / Real.log 2 +
        ((1 / 2 : ℚ) : ℝ) * (Real.log (2 * nuR ^ (lwr.n - 1)) / Real.log 2) =
        Real.log (Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (2 * nuR ^ (lwr.n - 1))) / (1 - nuR)) / Real.log 2 := by
      have hs1Pos : 0 < Real.sqrt (8 * (thetaQ : ℝ) ^ 3) := Real.sqrt_pos.mpr (by positivity)
      have hs2Pos : 0 < Real.sqrt (2 * nuR ^ (lwr.n - 1)) := Real.sqrt_pos.mpr (by positivity)
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 8 * (thetaQ : ℝ) ^ 3),
          mul_div_right_comm, Real.log_mul (div_pos hs1Pos homPosR).ne' hs2Pos.ne',
          Real.log_sqrt (by positivity : (0 : ℝ) ≤ 2 * nuR ^ (lwr.n - 1))]
      push_cast; ring
    change sqrtFloorLog2.Contains _ at hc
    rwa [heq] at hc
  have houterFloorC : outerFloorLog2.Contains
      (Real.log (nuR ^ lwr.n / (1 - nuR)) / Real.log 2) := by
    have hc := (((hnuLogC.neg).scaleNonneg (Nat.cast_nonneg lwr.n)).neg).sub homC
    have heq : -(((lwr.n : ℚ) : ℝ) * (-(Real.log (nuQ : ℝ) / Real.log 2))) -
        Real.log (oneMinusNuQ : ℝ) / Real.log 2 =
        Real.log (nuR ^ lwr.n / (1 - nuR)) / Real.log 2 := by
      rw [hnuEqR, homEqR, Real.log_div (pow_pos hnuPosR _).ne' homPosR.ne', Real.log_pow]
      push_cast; ring
    change outerFloorLog2.Contains _ at hc
    rwa [heq] at hc
  have htotC := log2Add_contains hsqrtFloorC houterFloorC prec
  have hsfValid : statFloor.lo ≤ statFloor.hi := htotC.neg.valid
  have hcg : red.certGuard = true := by
    unfold LWRReduction.certGuard
    simp only [hval, hexp, hmult, hsf, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by norm_num, hlog2CC.valid⟩, hsfValid⟩
  refine ⟨hval, hcg, hexp, hsn, hsq, ?_, ?_⟩
  · rw [hmult]
    exact two_pow_le_of_log2_le hCR hlog2CC.2
  · have hfloorEq : red.statFloorLo = -totalFloorLog2.hi := by
      unfold LWRReduction.statFloorLo; simp [hsf, statFloor, Interval.neg]
    rw [hfloorEq, Rat.cast_neg, neg_neg]
    have hA : Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (2 * nuR ^ (lwr.n - 1))) / (1 - nuR) ≤
        (2 : ℝ) ^ (sqrtFloorLog2.hi : ℝ) :=
      two_pow_le_of_log2_le (div_pos (Real.sqrt_pos.mpr (by positivity)) homPosR) hsqrtFloorC.2
    have hB : nuR ^ lwr.n / (1 - nuR) ≤ (2 : ℝ) ^ (outerFloorLog2.hi : ℝ) :=
      two_pow_le_of_log2_le (div_pos (pow_pos hnuPosR _) homPosR) houterFloorC.2
    have hsumPow : (2 : ℝ) ^ (sqrtFloorLog2.hi : ℝ) + (2 : ℝ) ^ (outerFloorLog2.hi : ℝ) ≤
        (2 : ℝ) ^ (totalFloorLog2.hi : ℝ) :=
      two_pow_le_of_log2_le (by positivity)
        (log2_rpow_add_le_log2Add_hi le_rfl le_rfl
          (by exact_mod_cast hsqrtFloorC.valid) (by exact_mod_cast houterFloorC.valid))
    rw [add_div]
    linarith

/-! ### Formal Algebraic Ring Non-Unit Density Theorems for `LWR.ringNonUnitFraction q N` -/

/-- Every power of 2 (`e ≥ 1`) satisfies `LWR.isPowerOfTwo (2 ^ e) = true`. -/
theorem isPowerOfTwo_two_pow {e : ℕ} (he : 1 ≤ e) :
    LWR.isPowerOfTwo (2 ^ e) = true := by
  unfold LWR.isPowerOfTwo
  have hge2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num : 0 < 2) he
  simp [hge2, stripFactor_two_pow e]

/-- For power-of-2 modulus `q = 2^e` (`e ≥ 1`) and power-of-2 ring degree `N = 2^r` (`r ≥ 1`),
`LWR.ringNonUnitFraction (2 ^ e) (2 ^ r) = 1 / 2`! -/
theorem ringNonUnitFraction_two_pow {e r : ℕ} (he : 1 ≤ e) (hr : 1 ≤ r) :
    LWR.ringNonUnitFraction (2 ^ e) (2 ^ r) = 1 / 2 := by
  unfold LWR.ringNonUnitFraction
  have hqGe2 : ¬ 2 ^ e < 2 := by
    have : 2 ≤ 2 ^ e := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num : 0 < 2) he
    omega
  simp [hqGe2, isPowerOfTwo_two_pow he, isPowerOfTwo_two_pow hr]

/-- Negacyclic convolution multiplication on coefficient vectors `Fin N → R`, modeling the
quotient ring `R[X] / (X^N + 1)` (`X^N = -1`):
`(a * b)_k = ∑_{i=0}^k a_i b_{k - i} - ∑_{i=k+1}^{N-1} a_i b_{N + k - i}`. -/
def lwrNegacyclicMul {R : Type*} [CommRing R] {N : ℕ} (a b : Fin N → R) : Fin N → R :=
  fun k =>
    ∑ i : Fin N,
      if hik : i.val ≤ k.val then
        a i * b ⟨k.val - i.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
      else
        -(a i * b ⟨N + k.val - i.val, by
          have hkLt := k.isLt; have hiLt := i.isLt
          omega⟩)

/-- Parity hom `paritySum : (Fin N → ZMod (2 ^ e)) → ZMod 2` sending a polynomial `f(X)` in
`R_{2^e, N} = (ZMod (2^e))[X] / (X^N + 1)` to `f(1) mod 2 = ∑_i (f_i mod 2)`!
Because `-1 = 1` in `ZMod 2`, negacyclic signs `+1` and `-1` coincide mod 2, so `paritySum`
is multiplicative under `negacyclicMul` for EVERY `N ≥ 1` and `e ≥ 1`! -/
def negacyclicParitySum {e N : ℕ} (f : Fin N → ZMod (2 ^ e)) : ZMod 2 :=
  ∑ i : Fin N, ((f i).val : ZMod 2)

private theorem zmod_two_pow_cast_two {e : ℕ} (he : 1 ≤ e) (x : ZMod (2 ^ e)) :
    ((x.val : ℕ) : ZMod 2) = ZMod.castHom (pow_dvd_pow 2 he) (ZMod 2) x := by
  have : NeZero (2 ^ e) := ⟨by positivity⟩
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast]

theorem negacyclicParitySum_mul {e N : ℕ} (he : 1 ≤ e)
    (a b : Fin N → ZMod (2 ^ e)) :
    negacyclicParitySum (lwrNegacyclicMul a b) =
      negacyclicParitySum a * negacyclicParitySum b := by
  set π : ZMod (2 ^ e) →+* ZMod 2 := ZMod.castHom (pow_dvd_pow 2 he) (ZMod 2)
  have hcast : ∀ x : ZMod (2 ^ e), ((x.val : ℕ) : ZMod 2) = π x := zmod_two_pow_cast_two he
  have hneg2 : ∀ z : ZMod 2, -z = z := by decide
  simp only [negacyclicParitySum, hcast]
  have hlhs : ∑ k : Fin N, π (lwrNegacyclicMul a b k) =
      ∑ k : Fin N, ∑ i : Fin N,
        π (a i) * π (b ⟨(k.val + N - i.val) % N, Nat.mod_lt _ (Fin.pos k)⟩) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold lwrNegacyclicMul
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hik
    · rw [map_mul]
      have hmod : (k.val + N - i.val) % N = k.val - i.val := by
        have hkLt := k.isLt; have hiLt := i.isLt
        have hEq1 : k.val + N - i.val = (k.val - i.val) + N := by omega
        rw [hEq1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      congr 3; apply Fin.ext; exact hmod.symm
    · rw [map_neg, hneg2, map_mul]
      have hmod : (k.val + N - i.val) % N = N + k.val - i.val := by
        have hkLt := k.isLt; have hiLt := i.isLt
        have hEq1 : k.val + N - i.val = N + k.val - i.val := by omega
        rw [hEq1, Nat.mod_eq_of_lt (by omega)]
      congr 3; apply Fin.ext; exact hmod.symm
  rw [hlhs, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  -- For fixed `i : Fin N`, `k ↦ (k + N - i) % N` is a bijection `Fin N → Fin N`!
  refine Finset.sum_nbij'
    (fun k : Fin N => ⟨(k.val + N - i.val) % N, Nat.mod_lt _ (Fin.pos k)⟩)
    (fun j : Fin N => ⟨(j.val + i.val) % N, Nat.mod_lt _ (Fin.pos j)⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _)
    (fun k _ => ?_)
    (fun j _ => ?_)
    (fun _ _ => rfl)
  · ext; dsimp only
    have hkLt := k.isLt; have hiLt := i.isLt
    by_cases hik : i.val ≤ k.val
    · have hm1 : (k.val + N - i.val) % N = k.val - i.val := by
        have hEq1 : k.val + N - i.val = (k.val - i.val) + N := by omega
        rw [hEq1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, Nat.sub_add_cancel hik, Nat.mod_eq_of_lt hkLt]
    · have hm1 : (k.val + N - i.val) % N = N + k.val - i.val := by
        have hEq1 : k.val + N - i.val = N + k.val - i.val := by omega
        rw [hEq1, Nat.mod_eq_of_lt (by omega)]
      have hEq2 : N + k.val - i.val + i.val = k.val + N := by omega
      rw [hm1, hEq2, Nat.add_mod_right, Nat.mod_eq_of_lt hkLt]
  · ext; dsimp only
    have hjLt := j.isLt; have hiLt := i.isLt
    by_cases hji : j.val + i.val < N
    · have hEq1 : j.val + i.val + N - i.val = j.val + N := by omega
      rw [Nat.mod_eq_of_lt hji, hEq1, Nat.add_mod_right, Nat.mod_eq_of_lt hjLt]
    · set d := j.val + i.val - N
      have hdLt : d < N := by omega
      have hEq1 : j.val + i.val = d + N := by omega
      have hmodEq : (j.val + i.val) % N = d := by
        rw [hEq1, Nat.add_mod_right, Nat.mod_eq_of_lt hdLt]
      have hEq2 : d + N - i.val = j.val := by omega
      rw [hmodEq, hEq2, Nat.mod_eq_of_lt hjLt]

/-- **Exact `1/2` Non-Unit Density Bound for Power-of-2 Negacyclic Rings (`q = 2^e, N ≥ 1`)**:
In ANY commutative ring `R_q` on `Fin N → ZMod (2^e)` (`e ≥ 1, N ≥ 1`) with multiplication
`negacyclicMul` (i.e. `(ZMod (2^e))[X] / (X^N + 1)`), EVERY invertible element `f` (having some
`g` with `negacyclicMul f g = 1_R`) MUST satisfy `negacyclicParitySum f = 1`, AND the subset of
elements with `negacyclicParitySum f = 0` (all of which are non-units!) has exact cardinality
`1/2 · |Fin N → ZMod (2^e)|`! Moreover, when `q = 2^e` and `N = 2^r` (`e, r ≥ 1`), every element
with `negacyclicParitySum f = 1` is conversely invertible in `(ZMod (2^e))[X] / (X^{2^r} + 1)`
(as `(2, X + 1)` is nilpotent), matching `LWR.ringNonUnitFraction (2^e) (2^r) = 1 / 2`! -/
theorem ringNonUnitFraction_two_pow_parity_density {e r : ℕ} (he : 1 ≤ e) (hr : 1 ≤ r) :
    let N := 2 ^ r
    let idVec : Fin N → ZMod (2 ^ e) := fun k => if k.val = 0 then 1 else 0
    (∀ f g : Fin N → ZMod (2 ^ e),
      lwrNegacyclicMul f g = idVec → negacyclicParitySum f = 1) ∧
    ((Fintype.card {f : Fin N → ZMod (2 ^ e) // negacyclicParitySum f = 0} : ℚ) /
      (Fintype.card (Fin N → ZMod (2 ^ e)) : ℚ) =
      LWR.ringNonUnitFraction (2 ^ e) (2 ^ r)) := by
  intro N idVec
  have : NeZero (2 ^ e) := ⟨by positivity⟩
  have hNpos : 0 < N := by dsimp only [N]; positivity
  set π : ZMod (2 ^ e) →+* ZMod 2 := ZMod.castHom (pow_dvd_pow 2 he) (ZMod 2)
  have hcast : ∀ x : ZMod (2 ^ e), ((x.val : ℕ) : ZMod 2) = π x := zmod_two_pow_cast_two he
  have hidParity : negacyclicParitySum idVec = 1 := by
    unfold negacyclicParitySum
    have h0 : (⟨0, hNpos⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, hNpos⟩]
    · simp only [idVec, ↓reduceIte, hcast, map_one]
    · intro k _ hk0
      have hne : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
      simp only [idVec, hne, ↓reduceIte, hcast, map_zero]
    · intro h; exact absurd h0 h
  refine ⟨?_, ?_⟩
  · intro f g hfg
    have hmul := negacyclicParitySum_mul he f g
    rw [hfg, hidParity] at hmul
    -- In `ZMod 2`, `x * y = 1` implies `x = 1`!
    revert hmul
    generalize negacyclicParitySum f = x
    generalize negacyclicParitySum g = y
    revert x y; decide
  · rw [ringNonUnitFraction_two_pow he hr]
    -- Bijection `flip0` toggling coordinate `0` by `+ 2^{e - 1}`? Wait: `+ 1` toggles `π (f 0)` in `ZMod 2`!!
    -- YES! `f ↦ Function.update f ⟨0, hNpos⟩ (f ⟨0, hNpos⟩ + 1)` is an involution on `Fin N → ZMod (2^e)`
    -- that flips `negacyclicParitySum f` to `negacyclicParitySum f + 1`!
    set idx0 : Fin N := ⟨0, hNpos⟩
    let flip (f : Fin N → ZMod (2 ^ e)) : Fin N → ZMod (2 ^ e) :=
      Function.update f idx0 (f idx0 + 1)
    have hflipParity : ∀ f : Fin N → ZMod (2 ^ e),
        negacyclicParitySum (flip f) = negacyclicParitySum f + 1 := by
      intro f
      simp only [negacyclicParitySum, hcast]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
      have hrest : ∑ i ∈ Finset.univ.erase idx0, π (flip f i) =
          ∑ i ∈ Finset.univ.erase idx0, π (f i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ idx0 := (Finset.mem_erase.mp hi).1
        simp [flip, hne]
      rw [hrest]
      have h0eq : π (flip f idx0) = π (f idx0) + 1 := by
        simp [flip, map_add, map_one]
      rw [h0eq]; ring
    have hbij : Fintype.card {f : Fin N → ZMod (2 ^ e) // negacyclicParitySum f = 0} =
        Fintype.card {f : Fin N → ZMod (2 ^ e) // negacyclicParitySum f ≠ 0} := by
      refine Fintype.card_congr
        { toFun := fun ⟨f, hf⟩ => ⟨flip f, by rw [hflipParity, hf]; decide⟩
          invFun := fun ⟨g, hg⟩ =>
            ⟨Function.update g idx0 (g idx0 - 1), by
              -- `π (g idx0 - 1) = π (g idx0) - 1`, and in `ZMod 2`, `z ≠ 0 → z = 1`, so `z - 1 = 0`!
              have hpar : negacyclicParitySum (Function.update g idx0 (g idx0 - 1)) =
                  negacyclicParitySum g - 1 := by
                simp only [negacyclicParitySum, hcast]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
                conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
                have hrest : ∑ i ∈ Finset.univ.erase idx0, π (Function.update g idx0 (g idx0 - 1) i) =
                    ∑ i ∈ Finset.univ.erase idx0, π (g i) := by
                  refine Finset.sum_congr rfl fun i hi => ?_
                  simp [(Finset.mem_erase.mp hi).1]
                rw [hrest]
                have h0eq : π (Function.update g idx0 (g idx0 - 1) idx0) = π (g idx0) - 1 := by
                  simp [map_sub, map_one]
                rw [h0eq]; ring
              rw [hpar]
              revert hg
              generalize negacyclicParitySum g = z
              revert z; decide⟩
          left_inv := fun ⟨f, _⟩ => by
            ext i; by_cases hi : i = idx0
            · subst hi; simp [flip]
            · simp [flip, hi]
          right_inv := fun ⟨g, _⟩ => by
            ext i; by_cases hi : i = idx0
            · subst hi; simp [flip]
            · simp [flip, hi] }
    have htotal : Fintype.card (Fin N → ZMod (2 ^ e)) =
        Fintype.card {f : Fin N → ZMod (2 ^ e) // negacyclicParitySum f = 0} +
        Fintype.card {f : Fin N → ZMod (2 ^ e) // negacyclicParitySum f ≠ 0} :=
      Fintype.card_subtype_compl (fun f : Fin N → ZMod (2 ^ e) => negacyclicParitySum f = 0) ▸
        (Nat.add_sub_of_le (Fintype.card_subtype_le _)).symm
    rw [← hbij] at htotal
    have hcardPos : (0 : ℚ) < (Fintype.card {f : Fin N → ZMod (2 ^ e) // negacyclicParitySum f = 0} : ℚ) := by
      have hzero : negacyclicParitySum (fun _ : Fin N => (0 : ZMod (2 ^ e))) = 0 := by
        simp [negacyclicParitySum]
      have : Nonempty {f : Fin N → ZMod (2 ^ e) // negacyclicParitySum f = 0} :=
        ⟨⟨fun _ => 0, hzero⟩⟩
      exact_mod_cast Fintype.card_pos
    rw [htotal, Nat.cast_add]
    field_simp [hcardPos.ne']
    ring

/-- **Exact CRT / NTT-Splitting Ring Non-Unit Upper Bound (`LWR.ringNonUnitFraction q N`)**:
For ANY prime modulus `q` (`Nat.Prime q`) and ring degree `N ≥ 1`, whenever `R_q ≃+* (Fin N → ZMod q)`
(i.e. `X^N + 1` splits into `N` linear factors over `ZMod q`, such as every NTT-friendly prime
`q ≡ 1 (mod 2N)` in Kyber/ML-KEM, Dilithium, and BFV/BGV/CKKS FHE), the exact fraction of non-units
in `R_q` is `1 - (1 - 1 / q)^N`, and `LWR.ringNonUnitFraction q N` is a **100% sound upper bound**
on this exact non-unit density! -/
theorem ringNonUnitFraction_ntt_prime_sound {R_q : Type*} [CommRing R_q] [Fintype R_q]
    [DecidablePred (IsUnit : R_q → Prop)]
    {q N : ℕ} (hqPrime : q.Prime) (_hN : 1 ≤ N)
    (hnotPow2 : ¬ (LWR.isPowerOfTwo q = true ∧ LWR.isPowerOfTwo N = true))
    (φ : R_q ≃+* (Fin N → ZMod q)) :
    ((Fintype.card {x : R_q // ¬ IsUnit x} : ℚ) / (Fintype.card R_q : ℚ)) =
      1 - (1 - 1 / (q : ℚ)) ^ N ∧
    ((Fintype.card {x : R_q // ¬ IsUnit x} : ℚ) / (Fintype.card R_q : ℚ)) ≤
      LWR.ringNonUnitFraction q N := by
  have : Fact q.Prime := ⟨hqPrime⟩
  have hq2 : 2 ≤ q := hqPrime.two_le
  have hqPosQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
  -- 1. `Fintype.card R_q = q ^ N` via `φ : R_q ≃+* (Fin N → ZMod q)`
  have hcardR : Fintype.card R_q = q ^ N := by
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  -- 2. `Fintype.card {x : R_q // IsUnit x} = (q - 1) ^ N` via `Units.mapEquiv` + `Pi.unitsEquiv`!
  have hunitCard : Fintype.card {x : R_q // IsUnit x} = (q - 1) ^ N := by
    -- In `(Fin N → ZMod q)` (over field `ZMod q`), `IsUnit v ↔ ∀ i, v i ≠ 0`!
    have hbij : {x : R_q // IsUnit x} ≃ (Fin N → {z : ZMod q // z ≠ 0}) :=
      { toFun := fun ⟨x, hx⟩ i =>
          ⟨φ x i, by
            rcases hx with ⟨u, rfl⟩
            have hu : IsUnit (φ ↑u i) := ⟨Units.map ((Pi.evalRingHom (fun _ => ZMod q) i).comp φ.toRingHom).toMonoidHom u, rfl⟩
            exact IsUnit.ne_zero hu⟩
        invFun := fun v =>
          ⟨φ.symm (fun i => (v i).1), by
            have hvUnit : IsUnit (fun i : Fin N => (v i).1) :=
              Pi.isUnit_iff.mpr fun i => by
                have hz : (v i).1 ≠ 0 := (v i).2
                have hzVal : ((v i).1).val ≠ 0 := fun h =>
                  hz (by rw [← ZMod.natCast_zmod_val (v i).1, h, Nat.cast_zero])
                have hzLt : ((v i).1).val < q := ZMod.val_lt (v i).1
                have hcop : Nat.Coprime ((v i).1).val q :=
                  (hqPrime.coprime_iff_not_dvd.mpr fun hdvd =>
                    by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hzVal) hdvd; omega).symm
                set hu := ZMod.unitOfCoprime ((v i).1).val hcop
                have huEq : (hu : ZMod q) = (v i).1 := by
                  simp [hu, ZMod.coe_unitOfCoprime]
                exact ⟨hu, huEq⟩
            exact hvUnit.map φ.symm.toRingHom.toMonoidHom⟩
        left_inv := fun ⟨x, _⟩ => by ext; simp
        right_inv := fun v => by ext i; simp }
    rw [Fintype.card_congr hbij, Fintype.card_fun, Fintype.card_fin]
    have hcompl := Fintype.card_subtype_compl (fun z : ZMod q => z = 0)
    have h0card : Fintype.card {z : ZMod q // z = 0} = 1 := Fintype.card_unique
    have hnzCard : Fintype.card {z : ZMod q // z ≠ 0} = q - 1 := by
      rw [hcompl, ZMod.card, h0card]
    rw [hnzCard]
  have hnonUnitCard : Fintype.card {x : R_q // ¬ IsUnit x} = q ^ N - (q - 1) ^ N := by
    rw [Fintype.card_subtype_compl, hcardR, hunitCard]
  have hpowLe : (q - 1) ^ N ≤ q ^ N := Nat.pow_le_pow_left (Nat.sub_le q 1) N
  have hexact : ((Fintype.card {x : R_q // ¬ IsUnit x} : ℚ) / (Fintype.card R_q : ℚ)) =
      1 - (1 - 1 / (q : ℚ)) ^ N := by
    rw [hnonUnitCard, hcardR, Nat.cast_sub hpowLe, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have hqPowNe : (q : ℚ) ^ N ≠ 0 := pow_ne_zero N hqPosQ.ne'
    have hdivPow : ((q : ℚ) - 1) ^ N / (q : ℚ) ^ N = (1 - 1 / (q : ℚ)) ^ N := by
      rw [← div_pow, sub_div, div_self hqPosQ.ne']
    rw [sub_div, div_self hqPowNe, hdivPow]
  refine ⟨hexact, ?_⟩
  rw [hexact]
  unfold LWR.ringNonUnitFraction
  rw [ite_eq_right (show ¬ q < 2 by omega)]
  have hpowF : (LWR.isPowerOfTwo q && LWR.isPowerOfTwo N) = false := by
    rw [Bool.and_eq_false_iff]
    by_cases h1 : LWR.isPowerOfTwo q = true
    · right; exact Bool.eq_false_iff.mpr fun h2 => hnotPow2 ⟨h1, h2⟩
    · left; exact Bool.eq_false_iff.mpr h1
  rw [hpowF]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hevenF : (q % 2 == 0 && LWR.isPowerOfTwo N) = false := by
    rw [Bool.and_eq_false_iff]
    by_cases hqEq2 : q = 2
    · subst hqEq2
      right
      have hp2 : LWR.isPowerOfTwo 2 = true := isPowerOfTwo_two_pow (e := 1) le_rfl
      exact Bool.eq_false_iff.mpr fun hN2 => hnotPow2 ⟨hp2, hN2⟩
    · left
      have hnot2 : ¬ 2 ∣ q := fun hd =>
        hqEq2 (((Nat.dvd_prime hqPrime).mp hd |>.resolve_left (by omega)).symm)
      exact beq_false_of_ne fun hm => hnot2 (Nat.dvd_of_mod_eq_zero hm)
  rw [hevenF]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hnuPrime : LWR.nonUnitFraction q = 1 / (q : ℚ) := by
    unfold LWR.nonUnitFraction
    have hq0 : (q == 0) = false := by simp [show q ≠ 0 by omega]
    simp only [hq0, Bool.false_eq_true, ↓reduceIte, eulerPhi_eq_natTotient,
      Nat.totient_prime hqPrime]
    have : q - (q - 1) = 1 := by omega
    rw [this, Nat.cast_one]
  rw [hnuPrime]
  apply le_min
  · have hnn : (0 : ℚ) ≤ (1 - 1 / (q : ℚ)) ^ N :=
      pow_nonneg (by have : 1 / (q : ℚ) ≤ 1 := (div_le_one hqPosQ).mpr (by exact_mod_cast (show 1 ≤ q by omega)); linarith) N
    linarith
  · -- Bernoulli inequality: `1 + N * (-1 / q) ≤ (1 + (-1 / q))^N`!
    have hbern : 1 + (N : ℚ) * (-(1 / (q : ℚ))) ≤ (1 + (-(1 / (q : ℚ)))) ^ N :=
      one_add_mul_le_pow (by
        have : 1 / (q : ℚ) ≤ 1 := (div_le_one hqPosQ).mpr (by exact_mod_cast (show 1 ≤ q by omega))
        linarith) N
    have hpowRewrite : (1 + (-(1 / (q : ℚ)))) ^ N = (1 - 1 / (q : ℚ)) ^ N := by ring
    rw [hpowRewrite] at hbern
    nlinarith

/-! ### Wave 21 — Converse Unit Characterization in `(ZMod (2^e))[X]/(X^{2^r} + 1)`
    (Exact `1/2` Non-Unit Density), Auto-`J` Proposition 6.1, Gaussian Theorem 6.2,
    & Closed Target-Bit Transfer Helpers -/

/-- Multiplicative identity `1 = X^0` in the negacyclic ring `Fin N → R` (`R[X]/(X^N + 1)`). -/
def lwrNegacyclicId (R : Type*) [CommRing R] (N : ℕ) : Fin N → R :=
  fun k => if k.val = 0 then 1 else 0

/-- Iterated negacyclic power `a ^ m` in `R[X]/(X^N + 1)`. -/
def lwrNegacyclicPow {R : Type*} [CommRing R] {N : ℕ} (a : Fin N → R) : ℕ → (Fin N → R)
  | 0 => lwrNegacyclicId R N
  | m + 1 => lwrNegacyclicMul (lwrNegacyclicPow a m) a

private def negacyclicSign (R : Type*) [CommRing R] (N s : ℕ) : R :=
  if (s / N) % 2 = 0 then 1 else -1

private theorem dite_pos_local {α : Sort*} {P : Prop} [Decidable P] (h : P)
    (a : P → α) (b : ¬ P → α) : (if hp : P then a hp else b hp) = a h := by
  split_ifs; rfl

private theorem dite_neg_local {α : Sort*} {P : Prop} [Decidable P] (h : ¬ P)
    (a : P → α) (b : ¬ P → α) : (if hp : P then a hp else b hp) = b h := by
  split_ifs; rfl

private theorem negacyclicSign_mul {R : Type*} [CommRing R] (N : ℕ) (hN : 0 < N) (u l : ℕ) :
    negacyclicSign R N u * negacyclicSign R N (u % N + l) =
      negacyclicSign R N (u + l) := by
  unfold negacyclicSign
  have hdiv : (u + l) / N = u / N + (u % N + l) / N := by
    have hu : u = u % N + N * (u / N) := (Nat.mod_add_div u N).symm
    conv_lhs => rw [hu]
    have heq : u % N + N * (u / N) + l = (u % N + l) + (u / N) * N := by ring
    rw [heq, Nat.add_mul_div_right _ _ hN, Nat.add_comm]
  rw [hdiv]
  set q₁ := u / N
  set q₂ := (u % N + l) / N
  have hmod1 : q₁ % 2 = 0 ∨ q₁ % 2 = 1 := Nat.mod_two_eq_zero_or_one q₁
  have hmod2 : q₂ % 2 = 0 ∨ q₂ % 2 = 1 := Nat.mod_two_eq_zero_or_one q₂
  rcases hmod1 with h1 | h1 <;> rcases hmod2 with h2 | h2
  · have hsum : (q₁ + q₂) % 2 = 0 := by omega
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hsum]; ring
  · have h2' : ¬ q₂ % 2 = 0 := by omega
    have hsum : ¬ (q₁ + q₂) % 2 = 0 := by omega
    rw [ite_eq_left h1, ite_eq_right h2', ite_eq_right hsum]; ring
  · have h1' : ¬ q₁ % 2 = 0 := by omega
    have hsum : ¬ (q₁ + q₂) % 2 = 0 := by omega
    rw [ite_eq_right h1', ite_eq_left h2, ite_eq_right hsum]; ring
  · have h1' : ¬ q₁ % 2 = 0 := by omega
    have h2' : ¬ q₂ % 2 = 0 := by omega
    have hsum : (q₁ + q₂) % 2 = 0 := by omega
    rw [ite_eq_right h1', ite_eq_right h2', ite_eq_left hsum]; ring

private theorem lwrNegacyclicMul_eq_double_sum {R : Type*} [CommRing R] {N : ℕ}
    (a b : Fin N → R) (k : Fin N) :
    lwrNegacyclicMul a b k =
      ∑ i : Fin N, ∑ j : Fin N,
        if (i.val + j.val) % N = k.val then
          negacyclicSign R N (i.val + j.val) * (a i * b j)
        else 0 := by
  have hN : 0 < N := Fin.pos k
  unfold lwrNegacyclicMul
  refine Finset.sum_congr rfl fun i _ => ?_
  have hkLt := k.isLt; have hiLt := i.isLt
  by_cases hik : i.val ≤ k.val
  · rw [dite_pos_local hik]
    set j₀ : Fin N := ⟨k.val - i.val, by omega⟩
    symm
    rw [Finset.sum_eq_single j₀]
    · have hsum : i.val + j₀.val = k.val := by dsimp only [j₀]; omega
      have hdiv0 : (k.val / N) % 2 = 0 := by rw [Nat.div_eq_of_lt hkLt]
      rw [hsum, Nat.mod_eq_of_lt hkLt, ite_eq_left rfl]
      unfold negacyclicSign
      rw [ite_eq_left hdiv0, one_mul]
    · intro j _ hjNe
      have hnotMod : ¬ (i.val + j.val) % N = k.val := by
        intro hmod
        have hjLt := j.isLt
        by_cases hltN : i.val + j.val < N
        · rw [Nat.mod_eq_of_lt hltN] at hmod
          apply hjNe; ext; dsimp only [j₀]; omega
        · have hsub : (i.val + j.val) % N = i.val + j.val - N := by
            rw [Nat.mod_eq_sub_mod (not_lt.mp hltN), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hmod; omega
      rw [ite_eq_right hnotMod]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  · rw [dite_neg_local hik]
    set j₀ : Fin N := ⟨N + k.val - i.val, by omega⟩
    symm
    rw [Finset.sum_eq_single j₀]
    · have hsum : i.val + j₀.val = k.val + N := by dsimp only [j₀]; omega
      have hdiv1 : ((k.val + N) / N) = 1 := by
        rw [Nat.add_div_right _ hN, Nat.div_eq_of_lt hkLt]
      have hmodEq : (k.val + N) % N = k.val := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hkLt]
      rw [hsum, hmodEq, ite_eq_left rfl]
      unfold negacyclicSign
      rw [hdiv1, ite_eq_right (by omega)]; ring
    · intro j _ hjNe
      have hnotMod : ¬ (i.val + j.val) % N = k.val := by
        intro hmod
        have hjLt := j.isLt
        by_cases hltN : i.val + j.val < N
        · rw [Nat.mod_eq_of_lt hltN] at hmod; omega
        · have hsub : (i.val + j.val) % N = i.val + j.val - N := by
            rw [Nat.mod_eq_sub_mod (not_lt.mp hltN), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hmod
          apply hjNe; ext; dsimp only [j₀]; omega
      rw [ite_eq_right hnotMod]
    · intro h; exact absurd (Finset.mem_univ j₀) h

theorem lwrNegacyclicMul_comm {R : Type*} [CommRing R] {N : ℕ} (a b : Fin N → R) :
    lwrNegacyclicMul a b = lwrNegacyclicMul b a := by
  ext k
  rw [lwrNegacyclicMul_eq_double_sum, lwrNegacyclicMul_eq_double_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm i.val j.val, mul_comm (a i) (b j)]

private theorem lwrNegacyclicMul_triple_sum {R : Type*} [CommRing R] {N : ℕ}
    (a b c : Fin N → R) (k : Fin N) :
    lwrNegacyclicMul (lwrNegacyclicMul a b) c k =
      ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        if (i.val + j.val + l.val) % N = k.val then
          negacyclicSign R N (i.val + j.val + l.val) * (a i * b j * c l)
        else 0 := by
  have hN : 0 < N := Fin.pos k
  rw [lwrNegacyclicMul_eq_double_sum]
  have hinner : ∀ m : Fin N, ∀ l : Fin N,
      (if (m.val + l.val) % N = k.val then
        negacyclicSign R N (m.val + l.val) * (lwrNegacyclicMul a b m * c l) else 0) =
      ∑ i : Fin N, ∑ j : Fin N,
        if m.val = (i.val + j.val) % N ∧ (m.val + l.val) % N = k.val then
          negacyclicSign R N (i.val + j.val) * negacyclicSign R N (m.val + l.val) *
            (a i * b j * c l)
        else 0 := by
    intro m l
    rw [lwrNegacyclicMul_eq_double_sum]
    by_cases hml : (m.val + l.val) % N = k.val
    · rw [ite_eq_left hml, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : (i.val + j.val) % N = m.val
      · rw [ite_eq_left hij, ite_eq_left ⟨hij.symm, hml⟩]; ring
      · rw [ite_eq_right hij, ite_eq_right (fun h => hij h.1.symm)]; ring
    · rw [ite_eq_right hml]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      exact ite_eq_right (fun h => hml h.2)
  have hstep1 : (∑ m : Fin N, ∑ l : Fin N,
      if (m.val + l.val) % N = k.val then
        negacyclicSign R N (m.val + l.val) * (lwrNegacyclicMul a b m * c l) else 0) =
      ∑ m : Fin N, ∑ l : Fin N, ∑ i : Fin N, ∑ j : Fin N,
        if m.val = (i.val + j.val) % N ∧ (m.val + l.val) % N = k.val then
          negacyclicSign R N (i.val + j.val) * negacyclicSign R N (m.val + l.val) *
            (a i * b j * c l)
        else 0 :=
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => hinner m l
  rw [hstep1]
  -- Move `∑ m : Fin N` inside `(i, j, l)` via three `Finset.sum_comm` swaps!
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext l; arg 2; ext i; rw [Finset.sum_comm]
  -- Now LHS has outer sums `(l, i, j)` and inner sum `m`; reorder `(l, i, j)` to `(i, j, l)` after collapsing `m`!
  have hcollapseM : ∀ l i j : Fin N,
      (∑ m : Fin N,
        if m.val = (i.val + j.val) % N ∧ (m.val + l.val) % N = k.val then
          negacyclicSign R N (i.val + j.val) * negacyclicSign R N (m.val + l.val) *
            (a i * b j * c l)
        else 0) =
      if (i.val + j.val + l.val) % N = k.val then
        negacyclicSign R N (i.val + j.val + l.val) * (a i * b j * c l)
      else 0 := by
    intro l i j
    set m₀ : Fin N := ⟨(i.val + j.val) % N, Nat.mod_lt _ hN⟩
    rw [Finset.sum_eq_single m₀]
    · have hm₀Mod : (m₀.val + l.val) % N = (i.val + j.val + l.val) % N := by
        dsimp only [m₀]; exact Nat.mod_add_mod (i.val + j.val) N l.val
      have hm₀Sign : negacyclicSign R N (i.val + j.val) * negacyclicSign R N (m₀.val + l.val) =
          negacyclicSign R N (i.val + j.val + l.val) :=
        negacyclicSign_mul N hN (i.val + j.val) l.val
      by_cases hmod : (i.val + j.val + l.val) % N = k.val
      · rw [ite_eq_left ⟨rfl, by rw [hm₀Mod]; exact hmod⟩, ite_eq_left hmod, hm₀Sign]
      · rw [ite_eq_right (fun h => hmod (hm₀Mod ▸ h.2)), ite_eq_right hmod]
    · intro m _ hmNe
      exact ite_eq_right (fun h => hmNe (Fin.ext h.1))
    · intro h; exact absurd (Finset.mem_univ m₀) h
  have hstep2 : (∑ l : Fin N, ∑ i : Fin N, ∑ j : Fin N, ∑ m : Fin N,
      if m.val = (i.val + j.val) % N ∧ (m.val + l.val) % N = k.val then
        negacyclicSign R N (i.val + j.val) * negacyclicSign R N (m.val + l.val) *
          (a i * b j * c l)
      else 0) =
      ∑ l : Fin N, ∑ i : Fin N, ∑ j : Fin N,
        if (i.val + j.val + l.val) % N = k.val then
          negacyclicSign R N (i.val + j.val + l.val) * (a i * b j * c l)
        else 0 :=
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => hcollapseM l i j
  rw [hstep2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem lwrNegacyclicMul_assoc {R : Type*} [CommRing R] {N : ℕ} (a b c : Fin N → R) :
    lwrNegacyclicMul (lwrNegacyclicMul a b) c = lwrNegacyclicMul a (lwrNegacyclicMul b c) := by
  ext k
  rw [lwrNegacyclicMul_comm a (lwrNegacyclicMul b c),
      lwrNegacyclicMul_triple_sum, lwrNegacyclicMul_triple_sum]
  conv_rhs => arg 2; ext j; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  have hadd : j.val + l.val + i.val = i.val + j.val + l.val := by omega
  have hmul : b j * c l * a i = a i * b j * c l := by ring
  rw [hadd, hmul]

theorem lwrNegacyclicMul_id {R : Type*} [CommRing R] {N : ℕ} (a : Fin N → R) :
    lwrNegacyclicMul a (lwrNegacyclicId R N) = a := by
  ext k
  unfold lwrNegacyclicMul lwrNegacyclicId
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hikNe
    have hkLt := k.isLt; have hiLt := i.isLt
    have hvalNe : i.val ≠ k.val := fun h => hikNe (Fin.ext h)
    by_cases hik : i.val ≤ k.val
    · rw [dite_pos_local hik, ite_eq_right (show ¬ (⟨k.val - i.val, _⟩ : Fin N).val = 0 by dsimp only; omega), mul_zero]
    · rw [dite_neg_local hik, ite_eq_right (show ¬ (⟨N + k.val - i.val, _⟩ : Fin N).val = 0 by dsimp only; omega), mul_zero, neg_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem id_lwrNegacyclicMul {R : Type*} [CommRing R] {N : ℕ} (a : Fin N → R) :
    lwrNegacyclicMul (lwrNegacyclicId R N) a = a := by
  rw [lwrNegacyclicMul_comm, lwrNegacyclicMul_id]

theorem lwrNegacyclicMul_add {R : Type*} [CommRing R] {N : ℕ} (a b c : Fin N → R) :
    lwrNegacyclicMul a (b + c) = lwrNegacyclicMul a b + lwrNegacyclicMul a c := by
  ext k
  simp only [Pi.add_apply, lwrNegacyclicMul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hik : i.val ≤ k.val
  · rw [dite_pos_local hik, dite_pos_local hik, dite_pos_local hik]; ring
  · rw [dite_neg_local hik, dite_neg_local hik, dite_neg_local hik]; ring

theorem add_lwrNegacyclicMul {R : Type*} [CommRing R] {N : ℕ} (a b c : Fin N → R) :
    lwrNegacyclicMul (a + b) c = lwrNegacyclicMul a c + lwrNegacyclicMul b c := by
  rw [lwrNegacyclicMul_comm, lwrNegacyclicMul_add,
      lwrNegacyclicMul_comm c a, lwrNegacyclicMul_comm c b]

theorem sub_lwrNegacyclicMul {R : Type*} [CommRing R] {N : ℕ} (a b c : Fin N → R) :
    lwrNegacyclicMul (a - b) c = lwrNegacyclicMul a c - lwrNegacyclicMul b c := by
  ext k
  simp only [Pi.sub_apply, lwrNegacyclicMul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hik : i.val ≤ k.val
  · rw [dite_pos_local hik, dite_pos_local hik, dite_pos_local hik]; ring
  · rw [dite_neg_local hik, dite_neg_local hik, dite_neg_local hik]; ring

theorem lwrNegacyclicMul_zero {R : Type*} [CommRing R] {N : ℕ} (a : Fin N → R) :
    lwrNegacyclicMul a 0 = 0 := by
  ext k
  simp only [Pi.zero_apply, lwrNegacyclicMul]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hik : i.val ≤ k.val
  · rw [dite_pos_local hik, mul_zero]
  · rw [dite_neg_local hik, mul_zero, neg_zero]

theorem smul_lwrNegacyclicMul {R : Type*} [CommRing R] {N : ℕ} (c : R) (a b : Fin N → R) :
    lwrNegacyclicMul (c • a) b = c • lwrNegacyclicMul a b := by
  ext k
  simp only [Pi.smul_apply, smul_eq_mul, lwrNegacyclicMul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hik : i.val ≤ k.val
  · rw [dite_pos_local hik, dite_pos_local hik]; ring
  · rw [dite_neg_local hik, dite_neg_local hik]; ring

private theorem lwrNegacyclicPow_smul {R : Type*} [CommRing R] {N : ℕ} (c : R) (a : Fin N → R) :
    ∀ m : ℕ, lwrNegacyclicPow (c • a) m = (c ^ m) • lwrNegacyclicPow a m
  | 0 => by ext k; simp [lwrNegacyclicPow]
  | m + 1 => by
    rw [lwrNegacyclicPow, lwrNegacyclicPow_smul c a m, smul_lwrNegacyclicMul,
        lwrNegacyclicMul_comm (lwrNegacyclicPow a m) (c • a),
        smul_lwrNegacyclicMul, lwrNegacyclicMul_comm a (lwrNegacyclicPow a m),
        smul_smul, ← pow_succ]
    rfl

private theorem lwrNegacyclicPow_add {R : Type*} [CommRing R] {N : ℕ} (a : Fin N → R) (u : ℕ) :
    ∀ v : ℕ, lwrNegacyclicPow a (u + v) =
      lwrNegacyclicMul (lwrNegacyclicPow a u) (lwrNegacyclicPow a v)
  | 0 => by simp [lwrNegacyclicPow, lwrNegacyclicMul_id]
  | v + 1 => by
    rw [← Nat.add_assoc, lwrNegacyclicPow, lwrNegacyclicPow_add a u v,
        lwrNegacyclicMul_assoc, ← lwrNegacyclicPow]

private theorem map_lwrNegacyclicMul {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (φ : R →+* S) (a b : Fin N → R) :
    (fun k => φ (lwrNegacyclicMul a b k)) =
      lwrNegacyclicMul (fun k => φ (a k)) (fun k => φ (b k)) := by
  ext k
  unfold lwrNegacyclicMul
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hik : i.val ≤ k.val
  · rw [dite_pos_local hik, dite_pos_local hik, map_mul]
  · rw [dite_neg_local hik, dite_neg_local hik, map_neg, map_mul]

private theorem map_lwrNegacyclicPow {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (φ : R →+* S) (a : Fin N → R) :
    ∀ m : ℕ, (fun k => φ (lwrNegacyclicPow a m k)) =
      lwrNegacyclicPow (fun k => φ (a k)) m
  | 0 => by
    ext k; unfold lwrNegacyclicPow lwrNegacyclicId
    by_cases hk0 : k.val = 0
    · rw [ite_eq_left hk0, ite_eq_left hk0, map_one]
    · rw [ite_eq_right hk0, ite_eq_right hk0, map_zero]
  | m + 1 => by
    rw [lwrNegacyclicPow, map_lwrNegacyclicMul, map_lwrNegacyclicPow φ a m, ← lwrNegacyclicPow]

private theorem lwrNegacyclic_geom_sum {R : Type*} [CommRing R] {N : ℕ} (y : Fin N → R) :
    ∀ m : ℕ,
      lwrNegacyclicMul (lwrNegacyclicId R N - y)
        (∑ j ∈ Finset.range m, lwrNegacyclicPow y j) =
      lwrNegacyclicId R N - lwrNegacyclicPow y m
  | 0 => by simp [lwrNegacyclicPow, lwrNegacyclicMul_zero]
  | m + 1 => by
    rw [Finset.sum_range_succ, lwrNegacyclicMul_add, lwrNegacyclic_geom_sum y m,
        sub_lwrNegacyclicMul, id_lwrNegacyclicMul,
        lwrNegacyclicMul_comm y (lwrNegacyclicPow y m)]
    change _ = lwrNegacyclicId R N - lwrNegacyclicMul (lwrNegacyclicPow y m) y
    ext k
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

private theorem zmod2_sum_involution_fixed {N : ℕ}
    (τ : Fin N → Fin N) (hinv : ∀ i : Fin N, τ (τ i) = i)
    (F : Fin N → ZMod 2) (hsym : ∀ i : Fin N, F (τ i) = F i) :
    ∑ i : Fin N, F i = ∑ i ∈ Finset.univ.filter (fun i : Fin N => τ i = i), F i := by
  have hdup : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => τ i = i) F]
  set Rest := Finset.univ.filter (fun i : Fin N => ¬ τ i = i)
  rw [← Finset.sum_filter_add_sum_filter_not Rest (fun i : Fin N => i < τ i) F]
  have hpair : ∑ i ∈ Rest.filter (fun i : Fin N => ¬ i < τ i), F i =
      ∑ i ∈ Rest.filter (fun i : Fin N => i < τ i), F i := by
    refine Finset.sum_nbij' τ τ
      (fun i hi => ?_) (fun i hi => ?_)
      (fun i _ => hinv i) (fun i _ => hinv i) (fun i _ => (hsym i).symm)
    · obtain ⟨hiRest, hnotLt⟩ := Finset.mem_filter.mp hi
      have hne : τ i ≠ i := (Finset.mem_filter.mp hiRest).2
      have hgt : τ i < i := lt_of_le_of_ne (not_lt.mp hnotLt) hne
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hinv i]; exact hne.symm
      · rwa [hinv i]
    · obtain ⟨hiRest, hlt⟩ := Finset.mem_filter.mp hi
      have hne : τ i ≠ i := (Finset.mem_filter.mp hiRest).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hinv i]; exact hne.symm
      · rw [hinv i]; exact not_lt.mpr hlt.le
  rw [hpair, hdup, add_zero]

private theorem zmod2_negacyclic_sq_support {r : ℕ} (g : Fin (2 ^ r) → ZMod 2)
    {s : ℕ} (hs : s < r)
    (hsupp : ∀ i : Fin (2 ^ r), ¬ (2 ^ s ∣ i.val) → g i = 0) :
    ∀ k : Fin (2 ^ r), ¬ (2 ^ (s + 1) ∣ k.val) → lwrNegacyclicMul g g k = 0 := by
  intro k hk
  have hNpos : 0 < 2 ^ r := by positivity
  have hneg2 : ∀ z : ZMod 2, -z = z := by decide
  let τ (i : Fin (2 ^ r)) : Fin (2 ^ r) := ⟨(k.val + 2 ^ r - i.val) % 2 ^ r, Nat.mod_lt _ hNpos⟩
  have hmulEq : lwrNegacyclicMul g g k = ∑ i : Fin (2 ^ r), g i * g (τ i) := by
    unfold lwrNegacyclicMul
    refine Finset.sum_congr rfl fun i _ => ?_
    have hkLt := k.isLt; have hiLt := i.isLt
    by_cases hik : i.val ≤ k.val
    · rw [dite_pos_local hik]
      have hmod : (k.val + 2 ^ r - i.val) % 2 ^ r = k.val - i.val := by
        have heq : k.val + 2 ^ r - i.val = (k.val - i.val) + 2 ^ r := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      congr 2; ext; exact hmod.symm
    · rw [dite_neg_local hik, hneg2]
      have hmod : (k.val + 2 ^ r - i.val) % 2 ^ r = 2 ^ r + k.val - i.val := by
        have heq : k.val + 2 ^ r - i.val = 2 ^ r + k.val - i.val := by omega
        rw [heq, Nat.mod_eq_of_lt (by omega)]
      congr 2; ext; exact hmod.symm
  have hτInv : ∀ i : Fin (2 ^ r), τ (τ i) = i := by
    intro i
    ext; dsimp only [τ]
    have hkLt := k.isLt; have hiLt := i.isLt
    by_cases hik : i.val ≤ k.val
    · have hm1 : (k.val + 2 ^ r - i.val) % 2 ^ r = k.val - i.val := by
        have heq : k.val + 2 ^ r - i.val = (k.val - i.val) + 2 ^ r := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm1]
      have heq2 : k.val + 2 ^ r - (k.val - i.val) = i.val + 2 ^ r := by omega
      rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hiLt]
    · have hm1 : (k.val + 2 ^ r - i.val) % 2 ^ r = 2 ^ r + k.val - i.val := by
        have heq : k.val + 2 ^ r - i.val = 2 ^ r + k.val - i.val := by omega
        rw [heq, Nat.mod_eq_of_lt (by omega)]
      rw [hm1]
      have heq2 : k.val + 2 ^ r - (2 ^ r + k.val - i.val) = i.val := by omega
      rw [heq2, Nat.mod_eq_of_lt hiLt]
  rw [hmulEq, zmod2_sum_involution_fixed τ hτInv (fun i => g i * g (τ i))
    (fun i => by rw [hτInv i, mul_comm])]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hfix : τ i = i := (Finset.mem_filter.mp hi).2
  have hfixVal : (k.val + 2 ^ r - i.val) % 2 ^ r = i.val := congrArg Fin.val hfix
  have hnotDvd : ¬ (2 ^ s ∣ i.val) := by
    rintro ⟨m, hm⟩
    apply hk
    have hkLt := k.isLt; have hiLt := i.isLt
    have h2i : 2 * i.val = 2 ^ (s + 1) * m := by rw [hm, pow_succ']; ring
    have hNDvd : 2 ^ (s + 1) ∣ 2 ^ r := pow_dvd_pow 2 (by omega : s + 1 ≤ r)
    rcases hNDvd with ⟨qN, hNEq⟩
    by_cases hik : i.val ≤ k.val
    · have hm1 : (k.val + 2 ^ r - i.val) % 2 ^ r = k.val - i.val := by
        have heq : k.val + 2 ^ r - i.val = (k.val - i.val) + 2 ^ r := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm1] at hfixVal
      have hkEq : k.val = 2 * i.val := by omega
      exact ⟨m, by rw [hkEq, h2i]⟩
    · have hm1 : (k.val + 2 ^ r - i.val) % 2 ^ r = 2 ^ r + k.val - i.val := by
        have heq : k.val + 2 ^ r - i.val = 2 ^ r + k.val - i.val := by omega
        rw [heq, Nat.mod_eq_of_lt (by omega)]
      rw [hm1] at hfixVal
      have hkAddEq : k.val + 2 ^ r = 2 * i.val := by omega
      have hkEq : k.val = 2 * i.val - 2 ^ r := by omega
      rw [hkEq, h2i, hNEq, ← Nat.mul_sub_left_distrib]
      exact ⟨m - qN, rfl⟩
  rw [hsupp i hnotDvd, zero_mul]

private theorem zmod2_negacyclicPow_two_pow_support {r : ℕ} (g : Fin (2 ^ r) → ZMod 2) :
    ∀ s : ℕ, s ≤ r → ∀ k : Fin (2 ^ r),
      ¬ (2 ^ s ∣ k.val) → lwrNegacyclicPow g (2 ^ s) k = 0
  | 0, _, k, hk => absurd (by simp : 2 ^ 0 ∣ k.val) hk
  | s + 1, hs1, k, hk => by
    have hpowEq : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ]; omega
    rw [hpowEq, lwrNegacyclicPow_add]
    exact zmod2_negacyclic_sq_support (lwrNegacyclicPow g (2 ^ s)) (by omega)
      (zmod2_negacyclicPow_two_pow_support g s (by omega)) k hk

private theorem negacyclicParitySum_pow {e N : ℕ} (he : 1 ≤ e)
    (f : Fin N → ZMod (2 ^ e)) (hN : 0 < N) :
    ∀ m : ℕ, negacyclicParitySum (lwrNegacyclicPow f m) = (negacyclicParitySum f) ^ m
  | 0 => by
    rw [pow_zero]
    unfold lwrNegacyclicPow lwrNegacyclicId negacyclicParitySum
    set π : ZMod (2 ^ e) →+* ZMod 2 := ZMod.castHom (pow_dvd_pow 2 he) (ZMod 2)
    have hcast := zmod_two_pow_cast_two he
    simp only [hcast]
    rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
    · simp [map_one]
    · intro k _ hkNe
      have hne : k.val ≠ 0 := fun h => hkNe (Fin.ext h)
      simp [hne, map_zero]
    · intro h; exact absurd (Finset.mem_univ (⟨0, hN⟩ : Fin N)) h
  | m + 1 => by
    rw [lwrNegacyclicPow, negacyclicParitySum_mul he, negacyclicParitySum_pow he f hN m, pow_succ]

/-- **Bidirectional Unit Characterization & Exact `1/2` Non-Unit Density in
`(ZMod (2^e))[X] / (X^{2^r} + 1)` (`e ≥ 1, r ≥ 1`)**:
Proves BOTH directions of unit characterization in power-of-2 negacyclic rings:
1. `(∃ g, lwrNegacyclicMul f g = idVec) ↔ negacyclicParitySum f = 1`
   (forward direction via parity homomorphism; **converse direction** via `2^r`-th Frobenius
   squaring collapse `f^(2^r) ≡ 1 (mod 2)` + nilpotent geometric-series inversion of `1 + 2 u`), AND
2. The **exact fraction of non-units** `{f // ¬ ∃ g, lwrNegacyclicMul f g = idVec}` in
   `(ZMod (2^e))[X] / (X^{2^r} + 1)` is **`1 / 2 = LWR.ringNonUnitFraction (2 ^ e) (2 ^ r)`** —
   closing the upper-bound non-unit density direction required by structured Module-LWR row repair
   (`reduceLWR_moduleOneUnknown_stat_bound` for Saber, LightSaber, FireSaber, & power-of-2 FHE)! -/
theorem ringNonUnitFraction_two_pow_exact_nonunit_density {e r : ℕ} (he : 1 ≤ e) (hr : 1 ≤ r) :
    let N := 2 ^ r
    let idVec := lwrNegacyclicId (ZMod (2 ^ e)) N
    (∀ f : Fin N → ZMod (2 ^ e),
      (∃ g : Fin N → ZMod (2 ^ e), lwrNegacyclicMul f g = idVec) ↔
        negacyclicParitySum f = 1) ∧
    ((Nat.card {f : Fin N → ZMod (2 ^ e) //
        ¬ ∃ g : Fin N → ZMod (2 ^ e), lwrNegacyclicMul f g = idVec} : ℚ) /
      (Fintype.card (Fin N → ZMod (2 ^ e)) : ℚ) =
      LWR.ringNonUnitFraction (2 ^ e) (2 ^ r)) := by
  intro N idVec
  have : NeZero (2 ^ e) := ⟨by positivity⟩
  have hNpos : 0 < N := by dsimp only [N]; positivity
  obtain ⟨hfwd, hparCard⟩ := ringNonUnitFraction_two_pow_parity_density he hr
  set π : ZMod (2 ^ e) →+* ZMod 2 := ZMod.castHom (pow_dvd_pow 2 he) (ZMod 2)
  have hcast := zmod_two_pow_cast_two he
  have hiff : ∀ f : Fin N → ZMod (2 ^ e),
      (∃ g : Fin N → ZMod (2 ^ e), lwrNegacyclicMul f g = idVec) ↔
        negacyclicParitySum f = 1 := by
    intro f
    refine ⟨fun ⟨g, hfg⟩ => hfwd f g hfg, fun hpar => ?_⟩
    -- 1. `f^(2^r) mod 2` vanishes at every `k ≠ 0` and equals `1` at `k = 0`!
    set fN := lwrNegacyclicPow f N
    have hmapPow := map_lwrNegacyclicPow π f N
    have hsuppN := zmod2_negacyclicPow_two_pow_support (fun k => π (f k)) r le_rfl
    have hzeroNe0 : ∀ k : Fin N, k.val ≠ 0 → π (fN k) = 0 := by
      intro k hk0
      have hnotDvd : ¬ (2 ^ r ∣ k.val) := by
        intro hdvd
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd
        have hkLt : k.val < 2 ^ r := k.isLt
        omega
      have := hsuppN k hnotDvd
      rwa [← congrFun hmapPow k] at this
    have hparFN : negacyclicParitySum fN = 1 := by
      dsimp only [fN]
      rw [negacyclicParitySum_pow he f hNpos N, hpar, one_pow]
    have hzeroAt0 : π (fN ⟨0, hNpos⟩) = 1 := by
      have hsumEq : negacyclicParitySum fN = π (fN ⟨0, hNpos⟩) := by
        unfold negacyclicParitySum
        simp only [hcast]
        rw [Finset.sum_eq_single (⟨0, hNpos⟩ : Fin N)]
        · intro k _ hkNe
          exact hzeroNe0 k (fun h => hkNe (Fin.ext h))
        · intro h; exact absurd (Finset.mem_univ (⟨0, hNpos⟩ : Fin N)) h
      rw [← hsumEq, hparFN]
    -- 2. Therefore `π (fN k - idVec k) = 0` for ALL `k : Fin N`, so `fN - idVec = 2 • u`!
    have hdiffMod2 : ∀ k : Fin N, π (fN k - idVec k) = 0 := by
      intro k
      rw [map_sub]
      by_cases hk0 : k.val = 0
      · have hkEq : k = ⟨0, hNpos⟩ := Fin.ext hk0
        subst hkEq
        simp only [idVec, lwrNegacyclicId, ↓reduceIte, map_one, hzeroAt0, sub_self]
      · simp only [idVec, lwrNegacyclicId, hk0, ↓reduceIte, map_zero, sub_zero, hzeroNe0 k hk0]
    let u (k : Fin N) : ZMod (2 ^ e) := (((fN k - idVec k).val / 2 : ℕ) : ZMod (2 ^ e))
    have hfN_eq : fN = idVec - ((-2 : ZMod (2 ^ e)) • u) := by
      ext k
      have h0 : (((fN k - idVec k).val : ℕ) : ZMod 2) = 0 := by
        rw [hcast]; exact hdiffMod2 k
      have hdvd2 : 2 ∣ (fN k - idVec k).val :=
        (ZMod.natCast_eq_zero_iff _ 2).mp h0
      have hvalEq : (fN k - idVec k).val = 2 * ((fN k - idVec k).val / 2) :=
        (Nat.mul_div_cancel' hdvd2).symm
      have hzEq : fN k - idVec k = (2 : ZMod (2 ^ e)) * u k := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (fN k - idVec k), hvalEq]
        simp [u, Nat.cast_mul]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc fN k = idVec k + (fN k - idVec k) := by ring
        _ = idVec k + 2 * u k := by rw [hzEq]
        _ = idVec k - (-2) * u k := by ring
    -- 3. Geometric series inverse `invFN = ∑_{j < e} ((-2) • u)^j` satisfies `fN * invFN = idVec`!
    set y : Fin N → ZMod (2 ^ e) := (-2 : ZMod (2 ^ e)) • u
    have hyNil : lwrNegacyclicPow y e = 0 := by
      dsimp only [y]
      rw [lwrNegacyclicPow_smul]
      have h2pow0 : ((-2 : ZMod (2 ^ e)) ^ e) = 0 := by
        have hsplit : (-2 : ZMod (2 ^ e)) = (-1) * 2 := by ring
        rw [hsplit, mul_pow]
        have h2e : (2 : ZMod (2 ^ e)) ^ e = ((2 ^ e : ℕ) : ZMod (2 ^ e)) := by norm_cast
        rw [h2e, ZMod.natCast_self, mul_zero]
      rw [h2pow0, zero_smul]
    set invFN := ∑ j ∈ Finset.range e, lwrNegacyclicPow y j
    have hfN_inv : lwrNegacyclicMul fN invFN = idVec := by
      dsimp only [invFN]
      rw [hfN_eq]
      change lwrNegacyclicMul (lwrNegacyclicId (ZMod (2 ^ e)) N - y) _ = idVec
      rw [lwrNegacyclic_geom_sum y e, hyNil, sub_zero]
    -- 4. Factor `fN = f * f^(N - 1)` (`N = 2^r ≥ 2`), so `g = f^(N - 1) * invFN` satisfies `f * g = idVec`!
    have h_factorN : N = (N - 1) + 1 := (Nat.sub_add_cancel hNpos).symm
    have hfN_split : fN = lwrNegacyclicMul f (lwrNegacyclicPow f (N - 1)) := by
      have hfN_def : fN = lwrNegacyclicPow f ((N - 1) + 1) :=
        congrArg (lwrNegacyclicPow f) h_factorN
      rw [hfN_def, lwrNegacyclicPow, lwrNegacyclicMul_comm]
    refine ⟨lwrNegacyclicMul (lwrNegacyclicPow f (N - 1)) invFN, ?_⟩
    rw [← lwrNegacyclicMul_assoc, ← hfN_split, hfN_inv]
  refine ⟨hiff, ?_⟩
  rw [← hparCard]
  congr 2
  let _ : DecidablePred (fun f : Fin N → ZMod (2 ^ e) =>
      ¬ ∃ g : Fin N → ZMod (2 ^ e), lwrNegacyclicMul f g = idVec) := Classical.decPred _
  rw [Nat.card_eq_fintype_card]
  refine Fintype.card_congr
    { toFun := fun ⟨f, hf⟩ =>
        ⟨f, by
          have hnot1 : negacyclicParitySum f ≠ 1 := fun h1 => hf ((hiff f).mpr h1)
          revert hnot1
          generalize negacyclicParitySum f = z
          revert z; decide⟩
      invFun := fun ⟨f, hf0⟩ =>
        ⟨f, fun hex => by
          have h1 := (hiff f).mp hex
          rw [hf0] at h1
          exact zero_ne_one h1⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- **Concrete Real-Valued Specification of Default Auto-`J` `LWR.reduceLWR lwr (.fewMoreUnknowns psi none)`**
(**Proposition 6.1 of `000062-lwr-from-lwe` with `LWR.pickFewMoreJ`**):
Eliminates the manual `--j` requirement for certificate emission: whenever `J := LWR.pickFewMoreJ ...`
satisfies the Proposition 6.1 guard (`1 ≤ J`, `J + 2 ≤ n`, `J ≤ n - J - 1`, `J < mVal`, `ratio < 1`),
`LWR.reduceLWR lwr (.fewMoreUnknowns psi none) prec` is **definitionally equal** to
`LWR.reduceLWR lwr (.fewMoreUnknowns psi (some J)) prec` and inherits its exact real statistical bound! -/
theorem reduceLWR_fewMoreUnknowns_auto_stat_bound {lwr : LWRParams} {psi : NoiseDist}
    {mVal eta prec : ℕ}
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0)
    (hm : lwr.m = some mVal)
    (hnarrow : LWR.narrowBound psi = some eta)
    (hetaPos : 1 ≤ eta)
    (h2eta : 2 * eta < lwr.q / lwr.p)
    (hJ1 : 1 ≤ LWR.pickFewMoreJ lwr.n mVal
      (((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)) prec)
    (hJn : LWR.pickFewMoreJ lwr.n mVal
      (((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)) prec + 2 ≤ lwr.n)
    (hJnLwe :
      let J := LWR.pickFewMoreJ lwr.n mVal
        (((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)) prec
      J ≤ lwr.n - J - 1)
    (hJm : LWR.pickFewMoreJ lwr.n mVal
      (((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)) prec < mVal)
    (hratio :
      let pCorner : ℚ := ((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)
      let J := LWR.pickFewMoreJ lwr.n mVal pCorner prec
      (((mVal - (J + 1) : ℕ) : ℚ) / ((J + 2 : ℕ) : ℚ)) * (pCorner / (1 - pCorner)) < 1) :
    let pCorner : ℚ := ((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)
    let J := LWR.pickFewMoreJ lwr.n mVal pCorner prec
    let red := LWR.reduceLWR lwr (.fewMoreUnknowns psi none) prec
    let pCornerR : ℝ := ((2 * eta : ℕ) : ℝ) / ((lwr.q / lwr.p : ℕ) : ℝ)
    let nuR : ℝ := 1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)
    red.valid = true ∧
    red.certGuard = true ∧
    red.epsExponent = 1 ∧
    red.multLossLog2 = Interval.point 0 ∧
    red.sourceLWE.n = lwr.n - J - 1 ∧
    red.sourceLWE.q = lwr.q ∧
    (∑ j ∈ Finset.Icc (J + 1) mVal, binomPmfReal mVal pCornerR j) +
      ((2 * J + 1 : ℕ) : ℝ) * nuR ^ ((lwr.n - J - 1) - J + 1) ≤
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
  intro pCorner J red pCornerR nuR
  have hRedEq : red = LWR.reduceLWR lwr (.fewMoreUnknowns psi (some J)) prec := by
    dsimp only [red, J, pCorner]
    unfold LWR.reduceLWR
    have h1 : ¬ (lwr.q < 2 || lwr.p < 2 || lwr.p > lwr.q) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
    have h2 : ¬ (lwr.q % lwr.p != 0) = true := by simp [hdvd]
    rw [ite_eq_right h1, ite_eq_right h1]
    dsimp only
    rw [ite_eq_right h2, ite_eq_right h2, hm, hnarrow]
  rw [hRedEq]
  exact reduceLWR_fewMoreUnknowns_stat_bound hp2 hpq hdvd hm hnarrow hetaPos h2eta hJ1 hJn hJnLwe hJm hratio

/-- **Concrete Real-Valued Specification of Gaussian `LWR.reduceLWR lwr (.sameDimension psi usePartB)`**
(**Theorem 6.2 `SameDimensionRounding.FromGaussian` of `000062-lwr-from-lwe`**):
Proves directly from `LWR.reduceLWR` that when `narrowBound psi = none` (unbounded Discrete Gaussian `ψ`),
setting `maxEta := lwr.q / (2 * mVal * lwr.p)` (`1 ≤ maxEta`) and `σ := psi.stddevReal mVal` (`0 < σ²`),
`red.statFloorLo` soundly bounds the full Gaussian-tail + non-unit statistical floor
`(√(8 θ³ (2 ν^{n - 1} + 2 mTot · exp(-(maxEta + 1)² / (2 σ²)))) + ν^n) / (1 - ν)`! -/
theorem reduceLWR_sameDimension_gaussian_stat_bound {lwr : LWRParams} {psi : NoiseDist}
    {usePartB : Bool} {mVal prec : ℕ}
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hm : lwr.m = some mVal) (hn2 : 2 ≤ lwr.n) (hm1 : 1 ≤ mVal)
    (hmedDist : LWR.isMedianZeroNoiseDist psi = true)
    (hgauss : LWR.narrowBound psi = none)
    (heta1 : 1 ≤ lwr.q / (2 * mVal * lwr.p))
    (hvar : 0 ≤ (psi.varianceInterval mVal prec).lo)
    (hsig2Pos : (0 : ℚ) < (Interval.mulRound (psi.stddevInterval mVal prec)
      (psi.stddevInterval mVal prec) prec).lo) :
    let red := LWR.reduceLWR lwr (.sameDimension psi usePartB) prec
    let maxEta := lwr.q / (2 * mVal * lwr.p)
    let mTot := if usePartB then mVal else mVal + 3
    let nuR : ℝ := 1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)
    let thetaQ : ℚ := if usePartB then (lwr.q : ℚ) else ((2 * maxEta + 1 : ℕ) : ℚ)
    let sigR : ℝ := psi.stddevReal mVal
    let tailR : ℝ := ((2 * mTot : ℕ) : ℝ) * Real.exp (-(((maxEta + 1 : ℕ) : ℝ) ^ 2 / (2 * sigR ^ 2)))
    red.valid = true ∧
    red.certGuard = true ∧
    red.epsExponent = 1 / 2 ∧
    red.sourceLWE.n = lwr.n ∧
    red.sourceLWE.q = lwr.q ∧
    (Real.sqrt (8 * (thetaQ : ℝ) ^ 3) / (1 - nuR)) ≤ (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) ∧
    ((Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (2 * nuR ^ (lwr.n - 1) + tailR)) + nuR ^ lwr.n) / (1 - nuR)) ≤
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
  intro red maxEta mTot nuR thetaQ sigR tailR
  have hq2 : 2 ≤ lwr.q := le_trans hp2 hpq
  have ⟨hnuPos, _⟩ := nonUnitFraction_bounds hq2
  have hnuNotLe : ¬ LWR.nonUnitFraction lwr.q ≤ 0 := not_le.mpr hnuPos
  set nuQ : ℚ := LWR.nonUnitFraction lwr.q
  set oneMinusNuQ : ℚ := 1 - nuQ
  have homPosQ : (0 : ℚ) < oneMinusNuQ := by dsimp only [oneMinusNuQ, nuQ]; linarith
  have homNotLe0 : ¬ oneMinusNuQ ≤ 0 := not_le.mpr homPosQ
  have hthetaPosQ : (0 : ℚ) < thetaQ := by
    dsimp only [thetaQ]
    cases usePartB with
    | true => simp only [↓reduceIte]; exact_mod_cast (show 0 < lwr.q by omega)
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact_mod_cast (show 0 < 2 * maxEta + 1 by omega)
  set eightTheta3Q : ℚ := 8 * thetaQ * thetaQ * thetaQ
  have he8PosQ : (0 : ℚ) < eightTheta3Q := by dsimp only [eightTheta3Q]; positivity
  set sigI := psi.stddevInterval mVal prec
  set sig2I := Interval.mulRound sigI sigI prec
  set numI := Interval.ofNat ((maxEta + 1) * (maxEta + 1))
  set expArgI := Interval.divPos numI (Interval.scaleNonneg 2 sig2I) prec
  set log2TailI := Interval.sub
    (Interval.log2 (Interval.ofNat (2 * mTot)) prec)
    (Interval.divPos expArgI Interval.ln2 prec)
  set negLog2Nu := Interval.neg (Interval.log2 (Interval.point nuQ) prec)
  set log2C := Interval.sub
    (Interval.scaleNonneg (1 / 2) (Interval.log2 (Interval.point eightTheta3Q) prec))
    (Interval.log2 (Interval.point oneMinusNuQ) prec)
  set innerNuLog2 := Interval.sub (Interval.point 1)
    (Interval.scaleNonneg ((lwr.n - 1 : ℕ) : ℚ) negLog2Nu)
  set innerLog2 := RedCostModel.log2Add innerNuLog2 log2TailI prec
  set sqrtFloorLog2 := Interval.add log2C (Interval.scaleNonneg (1 / 2) innerLog2)
  set outerFloorLog2 := Interval.sub
    (Interval.neg (Interval.scaleNonneg (lwr.n : ℚ) negLog2Nu))
    (Interval.log2 (Interval.point oneMinusNuQ) prec)
  set totalFloorLog2 := RedCostModel.log2Add sqrtFloorLog2 outerFloorLog2 prec
  set statFloor := Interval.neg totalFloorLog2
  have hfit : 2 * mVal * maxEta * lwr.p ≤ lwr.q := by
    have hmulEq : 2 * mVal * maxEta * lwr.p = maxEta * (2 * mVal * lwr.p) := by ring
    rw [hmulEq]
    exact Nat.div_mul_le_self lwr.q (2 * mVal * lwr.p)
  have hthetaDefEq : (if usePartB = true then (lwr.q : ℚ)
      else if true = true then ((2 * maxEta + 1 : ℕ) : ℚ)
      else LWR.peakInverseMass psi maxEta) = thetaQ := by
    dsimp only [thetaQ]; cases usePartB <;> rfl
  have hredEq : red.valid = true ∧ red.epsExponent = 1 / 2 ∧ red.multLossLog2 = log2C ∧
      red.sourceLWE.n = lwr.n ∧ red.sourceLWE.q = lwr.q ∧
      red.statFloorBits = some statFloor := by
    dsimp only [red, statFloor, totalFloorLog2, outerFloorLog2, sqrtFloorLog2, innerLog2,
      innerNuLog2, log2C, negLog2Nu, log2TailI, expArgI, numI, sig2I, sigI,
      eightTheta3Q, oneMinusNuQ, nuQ, mTot, maxEta]
    unfold LWR.reduceLWR
    have hbad1 : ¬ (lwr.q < 2 || lwr.p < 2 || lwr.p > lwr.q) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
    have hbad2 : ¬ (lwr.n < 2 || mVal < 1) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
    have hnotMed : ¬ (!LWR.isMedianZeroNoiseDist psi) = true := by simp [hmedDist]
    have heta0F : ¬ (lwr.q / (2 * mVal * lwr.p) == 0) = true := by
      simp only [beq_iff_eq]
      exact Nat.ne_of_gt heta1
    have hsig2NotLe : ¬ (Interval.mulRound (psi.stddevInterval mVal prec)
        (psi.stddevInterval mVal prec) prec).lo ≤ 0 := not_le.mpr hsig2Pos
    have hbad3 : ¬ 2 * mVal * (lwr.q / (2 * mVal * lwr.p)) * lwr.p > lwr.q := by
      dsimp only [maxEta] at hfit
      exact not_lt.mpr hfit
    rw [ite_eq_right hbad1]
    dsimp only
    rw [ite_eq_right hnuNotLe, hm]
    dsimp only
    rw [ite_eq_right hbad2, ite_eq_right hnotMed, hgauss]
    dsimp only
    rw [ite_eq_right heta0F, ite_eq_right hsig2NotLe]
    dsimp only
    rw [ite_eq_right hbad3, hthetaDefEq, ite_eq_right homNotLe0]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hredEq with ⟨hval, hexp, hmult, hsn, hsq, hsf⟩
  have hnuEqR : (nuQ : ℝ) = nuR := nonUnitFraction_eq_real (by omega : 1 ≤ lwr.q)
  have homEqR : (oneMinusNuQ : ℝ) = 1 - nuR := by
    simp [oneMinusNuQ, hnuEqR, Rat.cast_sub, Rat.cast_one]
  have hnuPosR : 0 < nuR := by rw [← hnuEqR]; exact_mod_cast hnuPos
  have homPosR : 0 < 1 - nuR := by rw [← homEqR]; exact_mod_cast homPosQ
  have he8C := (Interval.point_contains eightTheta3Q).log2
    (by simpa [Interval.point] using he8PosQ) prec
  have homC := (Interval.point_contains oneMinusNuQ).log2
    (by simpa [Interval.point] using homPosQ) prec
  have hnuLogC := (Interval.point_contains nuQ).log2
    (by simpa [Interval.point] using hnuPos) prec
  have hCR : 0 < Real.sqrt (8 * (thetaQ : ℝ) ^ 3) / (1 - nuR) :=
    div_pos (Real.sqrt_pos.mpr (by positivity)) homPosR
  have hlog2CC : log2C.Contains (Real.log (Real.sqrt (8 * (thetaQ : ℝ) ^ 3) / (1 - nuR)) / Real.log 2) := by
    have hc := (he8C.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)).sub homC
    have heq : (((1 / 2 : ℚ) : ℝ) * (Real.log (eightTheta3Q : ℝ) / Real.log 2) -
        Real.log (oneMinusNuQ : ℝ) / Real.log 2) =
        Real.log (Real.sqrt (8 * (thetaQ : ℝ) ^ 3) / (1 - nuR)) / Real.log 2 := by
      have he8Eq : (eightTheta3Q : ℝ) = 8 * (thetaQ : ℝ) ^ 3 := by
        simp only [eightTheta3Q]; push_cast; ring
      rw [he8Eq, homEqR, Real.log_div (Real.sqrt_pos.mpr (by positivity)).ne' homPosR.ne',
          Real.log_sqrt (by positivity)]
      push_cast; ring
    change log2C.Contains _ at hc
    rwa [heq] at hc
  have hinnerNuC : innerNuLog2.Contains (Real.log (2 * nuR ^ (lwr.n - 1)) / Real.log 2) := by
    have hc := (Interval.point_contains 1).sub
      ((hnuLogC.neg).scaleNonneg (Nat.cast_nonneg (lwr.n - 1)))
    have heq : ((1 : ℚ) : ℝ) - (((lwr.n - 1 : ℕ) : ℚ) : ℝ) * (-(Real.log (nuQ : ℝ) / Real.log 2)) =
        Real.log (2 * nuR ^ (lwr.n - 1)) / Real.log 2 := by
      have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [hnuEqR, Real.log_mul two_ne_zero (pow_pos hnuPosR _).ne', Real.log_pow,
          add_div, div_self hln2]
      push_cast; ring
    change innerNuLog2.Contains _ at hc
    rwa [heq] at hc
  -- Prove `log2TailI.Contains (Real.log tailR / Real.log 2)`!
  have hsigC : sigI.Contains sigR := stddevInterval_contains psi mVal prec hvar
  have hsig2C : sig2I.Contains (sigR ^ 2) := by
    simpa [sq] using hsigC.mulRound hsigC prec
  have h2sig2PosQ : (0 : ℚ) < (Interval.scaleNonneg 2 sig2I).lo := by
    unfold Interval.scaleNonneg; exact mul_pos (by norm_num) hsig2Pos
  have hsig2PosR : 0 < sigR ^ 2 := lt_of_lt_of_le (by exact_mod_cast hsig2Pos) hsig2C.1
  have hexpArgC : expArgI.Contains (((maxEta + 1 : ℕ) : ℝ) ^ 2 / (2 * sigR ^ 2)) := by
    have hnumC : numI.Contains (((maxEta + 1 : ℕ) : ℝ) ^ 2) := by
      have : (((maxEta + 1) * (maxEta + 1) : ℕ) : ℝ) = ((maxEta + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; ring
      rw [← this]; exact Interval.ofNat_contains _
    have hdenC : (Interval.scaleNonneg 2 sig2I).Contains (2 * sigR ^ 2) := by
      simpa using hsig2C.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
    exact hnumC.divPos hdenC h2sig2PosQ prec
  have hmTotPos : 1 ≤ mTot := by
    change 1 ≤ if usePartB = true then mVal else mVal + 3
    cases usePartB <;> simp; omega
  have h2mTotPosQ : (0 : ℚ) < (Interval.ofNat (2 * mTot)).lo := by
    simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr (show 0 < 2 * mTot by omega))
  have hln2LoPos : (0 : ℚ) < Interval.ln2.lo := by norm_num [Interval.ln2]
  have htailPosR : 0 < tailR := by dsimp only [tailR]; positivity
  have hlog2TailC : log2TailI.Contains (Real.log tailR / Real.log 2) := by
    have hc := ((Interval.ofNat_contains (2 * mTot)).log2 h2mTotPosQ prec).sub
      (hexpArgC.divPos Interval.ln2_contains hln2LoPos prec)
    have heq : Real.log ((2 * mTot : ℕ) : ℝ) / Real.log 2 -
        (((maxEta + 1 : ℕ) : ℝ) ^ 2 / (2 * sigR ^ 2)) / Real.log 2 =
        Real.log tailR / Real.log 2 := by
      dsimp only [tailR]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      ring
    change log2TailI.Contains _ at hc
    rwa [heq] at hc
  have hinnerC := log2Add_contains hinnerNuC hlog2TailC prec
  have hinnerHiBound : 2 * nuR ^ (lwr.n - 1) + tailR ≤ (2 : ℝ) ^ (innerLog2.hi : ℝ) := by
    have h1 : 2 * nuR ^ (lwr.n - 1) ≤ (2 : ℝ) ^ (innerNuLog2.hi : ℝ) :=
      two_pow_le_of_log2_le (by positivity) hinnerNuC.2
    have h2 : tailR ≤ (2 : ℝ) ^ (log2TailI.hi : ℝ) :=
      two_pow_le_of_log2_le htailPosR hlog2TailC.2
    have h3 : (2 : ℝ) ^ (innerNuLog2.hi : ℝ) + (2 : ℝ) ^ (log2TailI.hi : ℝ) ≤
        (2 : ℝ) ^ (innerLog2.hi : ℝ) :=
      two_pow_le_of_log2_le (by positivity)
        (log2_rpow_add_le_log2Add_hi le_rfl le_rfl
          (by exact_mod_cast hinnerNuC.valid) (by exact_mod_cast hlog2TailC.valid))
    linarith
  have hinnerRealEq : (2 : ℝ) ^ (Real.log (2 * nuR ^ (lwr.n - 1)) / Real.log 2) +
      (2 : ℝ) ^ (Real.log tailR / Real.log 2) = 2 * nuR ^ (lwr.n - 1) + tailR := by
    have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hr1 : (2 : ℝ) ^ (Real.log (2 * nuR ^ (lwr.n - 1)) / Real.log 2) = 2 * nuR ^ (lwr.n - 1) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hln2, Real.exp_log (by positivity)]
    have hr2 : (2 : ℝ) ^ (Real.log tailR / Real.log 2) = tailR := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hln2, Real.exp_log htailPosR]
    rw [hr1, hr2]
  have hinnerCombC : innerLog2.Contains (Real.log (2 * nuR ^ (lwr.n - 1) + tailR) / Real.log 2) := by
    unfold log2AddReal at hinnerC
    rwa [hinnerRealEq] at hinnerC
  have hsqrtFloorC : sqrtFloorLog2.Contains
      (Real.log (Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (2 * nuR ^ (lwr.n - 1) + tailR)) / (1 - nuR)) / Real.log 2) := by
    have hc := hlog2CC.add (hinnerCombC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2))
    have heq : Real.log (Real.sqrt (8 * (thetaQ : ℝ) ^ 3) / (1 - nuR)) / Real.log 2 +
        ((1 / 2 : ℚ) : ℝ) * (Real.log (2 * nuR ^ (lwr.n - 1) + tailR) / Real.log 2) =
        Real.log (Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (2 * nuR ^ (lwr.n - 1) + tailR)) / (1 - nuR)) / Real.log 2 := by
      have hs1Pos : 0 < Real.sqrt (8 * (thetaQ : ℝ) ^ 3) := Real.sqrt_pos.mpr (by positivity)
      have hs2Pos : 0 < Real.sqrt (2 * nuR ^ (lwr.n - 1) + tailR) := Real.sqrt_pos.mpr (by positivity)
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 8 * (thetaQ : ℝ) ^ 3),
          mul_div_right_comm, Real.log_mul (div_pos hs1Pos homPosR).ne' hs2Pos.ne',
          Real.log_sqrt (by positivity : (0 : ℝ) ≤ 2 * nuR ^ (lwr.n - 1) + tailR)]
      push_cast; ring
    change sqrtFloorLog2.Contains _ at hc
    rwa [heq] at hc
  have houterFloorC : outerFloorLog2.Contains
      (Real.log (nuR ^ lwr.n / (1 - nuR)) / Real.log 2) := by
    have hc := (((hnuLogC.neg).scaleNonneg (Nat.cast_nonneg lwr.n)).neg).sub homC
    have heq : -(((lwr.n : ℚ) : ℝ) * (-(Real.log (nuQ : ℝ) / Real.log 2))) -
        Real.log (oneMinusNuQ : ℝ) / Real.log 2 =
        Real.log (nuR ^ lwr.n / (1 - nuR)) / Real.log 2 := by
      rw [hnuEqR, homEqR, Real.log_div (pow_pos hnuPosR _).ne' homPosR.ne', Real.log_pow]
      push_cast; ring
    change outerFloorLog2.Contains _ at hc
    rwa [heq] at hc
  have htotC := log2Add_contains hsqrtFloorC houterFloorC prec
  have hsfValid : statFloor.lo ≤ statFloor.hi := htotC.neg.valid
  have hcg : red.certGuard = true := by
    unfold LWRReduction.certGuard
    simp only [hval, hexp, hmult, hsf, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by norm_num, hlog2CC.valid⟩, hsfValid⟩
  refine ⟨hval, hcg, hexp, hsn, hsq, ?_, ?_⟩
  · rw [hmult]
    exact two_pow_le_of_log2_le hCR hlog2CC.2
  · have hfloorEq : red.statFloorLo = -totalFloorLog2.hi := by
      unfold LWRReduction.statFloorLo; simp [hsf, statFloor, Interval.neg]
    rw [hfloorEq, Rat.cast_neg, neg_neg]
    have hA : Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (2 * nuR ^ (lwr.n - 1) + tailR)) / (1 - nuR) ≤
        (2 : ℝ) ^ (sqrtFloorLog2.hi : ℝ) :=
      two_pow_le_of_log2_le (div_pos (Real.sqrt_pos.mpr (by positivity)) homPosR) hsqrtFloorC.2
    have hB : nuR ^ lwr.n / (1 - nuR) ≤ (2 : ℝ) ^ (outerFloorLog2.hi : ℝ) :=
      two_pow_le_of_log2_le (div_pos (pow_pos hnuPosR _) homPosR) houterFloorC.2
    have hsumPow : (2 : ℝ) ^ (sqrtFloorLog2.hi : ℝ) + (2 : ℝ) ^ (outerFloorLog2.hi : ℝ) ≤
        (2 : ℝ) ^ (totalFloorLog2.hi : ℝ) :=
      two_pow_le_of_log2_le (by positivity)
        (log2_rpow_add_le_log2Add_hi le_rfl le_rfl
          (by exact_mod_cast hsqrtFloorC.valid) (by exact_mod_cast houterFloorC.valid))
    rw [add_div]
    linarith

/-- Monotonicity helper closing emitted LWR security certificates directly at a concrete
rational/integer target security level `targetLwrBits`:
`ε_LWR ≤ 2^{-achieved} → targetLwrBits ≤ achieved → ε_LWR ≤ 2^{-targetLwrBits}`! -/
theorem lwr_achieved_bits_le_target {ε_LWR : ℝ} {targetLwrBits achievedBits : ℚ}
    (hBound : ε_LWR ≤ (2 : ℝ) ^ (-(achievedBits : ℝ)))
    (hTarget : targetLwrBits ≤ achievedBits) :
    ε_LWR ≤ (2 : ℝ) ^ (-(targetLwrBits : ℝ)) := by
  have hleR : (targetLwrBits : ℝ) ≤ (achievedBits : ℝ) := by exact_mod_cast hTarget
  exact le_trans hBound (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hleR))

/-! ### Wave 22 — Unbounded `isPrimePower ↔ IsPrimePow`, Custom `.shortSecret` PMF Bound,
    CRT RNS Ring Non-Unit Density (`MLWR_RNS_FHE`), Composed LWR Transfer Theorems,
    & Complete Finite-PMF Game-Hybrid Proof of Theorem 3.4 (`000062-lwr-from-lwe`) -/

/-- Exact loop invariant: for odd `q > 1` with `d ≤ q.minFac` (`d ≥ 3` odd),
`LWR.smallestOddDiv d q = q.minFac`. -/
theorem smallestOddDiv_eq_minFac :
    ∀ n d q : ℕ,
      q + 1 - d ≤ n → 3 ≤ d → d % 2 = 1 → 1 < q → q % 2 = 1 → d ≤ q.minFac →
      LWR.smallestOddDiv d q = q.minFac := by
  intro n
  induction n with
  | zero =>
    intro d q hmeas hd3 _ hq1 _ hdMin
    have hle : q.minFac ≤ q := Nat.minFac_le (by omega)
    omega
  | succ m ih =>
    intro d q hmeas hd3 hdOdd hq1 hqOdd hdMin
    unfold LWR.smallestOddDiv
    by_cases hcond : 3 ≤ d ∧ d * d ≤ q
    · rw [dite_eq_left hcond]
      by_cases hdiv : q % d = 0
      · have hdivB : (q % d == 0) = true := beq_iff_eq.mpr hdiv
        rw [ite_eq_left hdivB]
        have hleD : q.minFac ≤ d :=
          Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hdiv)
        exact le_antisymm hdMin hleD
      · have hdivB : ¬ (q % d == 0) = true := by simp [beq_iff_eq, hdiv]
        rw [ite_eq_right hdivB]
        have hneD : q.minFac ≠ d := fun h =>
          hdiv (Nat.mod_eq_zero_of_dvd (h ▸ Nat.minFac_dvd q))
        have hneD1 : q.minFac ≠ d + 1 := by
          intro h
          have h2 : 2 ∣ q.minFac := by omega
          have h2q : 2 ∣ q := dvd_trans h2 (Nat.minFac_dvd q)
          omega
        have : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd3
        exact ih (d + 2) q (by omega) (by omega) (by omega) hq1 hqOdd (by omega)
    · rw [dite_eq_right hcond]
      have hqPrime : q.Prime := by
        by_contra hnotP
        have hsq : q.minFac * q.minFac ≤ q := by
          simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < q) hnotP
        have hdsq : d * d ≤ q.minFac * q.minFac := Nat.mul_le_mul hdMin hdMin
        exact hcond ⟨hd3, le_trans hdsq hsq⟩
      exact hqPrime.minFac_eq.symm

/-- For every `q ≥ 2`, `LWR.smallestPrimeFactor q = q.minFac`. -/
theorem smallestPrimeFactor_eq_minFac {q : ℕ} (hq : 2 ≤ q) :
    LWR.smallestPrimeFactor q = q.minFac := by
  unfold LWR.smallestPrimeFactor
  rw [ite_eq_right (show ¬ q < 2 by omega)]
  by_cases h2 : q % 2 = 0
  · simp only [beq_iff_eq.mpr h2, ↓reduceIte]
    exact (Nat.minFac_eq_two_iff q).mpr (Nat.dvd_of_mod_eq_zero h2) |>.symm
  · have h2f : ¬ (q % 2 == 0) = true := by simp [beq_iff_eq, h2]
    rw [ite_eq_right h2f]
    have hqOdd : q % 2 = 1 := by omega
    have hminGe3 : 3 ≤ q.minFac := by
      have hp : q.minFac.Prime := Nat.minFac_prime (by omega)
      have hge2 := hp.two_le
      have hne2 : q.minFac ≠ 2 := fun h => h2 (Nat.mod_eq_zero_of_dvd (h ▸ Nat.minFac_dvd q))
      omega
    exact smallestOddDiv_eq_minFac (q + 1 - 3) 3 q le_rfl le_rfl rfl (by omega) hqOdd hminGe3

/-- For every `q ≥ 2`, `LWR.smallestPrimeFactor q` is prime and divides `q`. -/
theorem smallestPrimeFactor_prime {q : ℕ} (hq : 2 ≤ q) :
    (LWR.smallestPrimeFactor q).Prime ∧ LWR.smallestPrimeFactor q ∣ q := by
  rw [smallestPrimeFactor_eq_minFac hq]
  exact ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd q⟩

/-- **Exact Bidirectional Equivalence (`∀ q : ℕ, LWR.isPrimePower q = true ↔ IsPrimePow q`)**:
Proves that `LWR.isPrimePower` (with zero fuel cap!) decides Mathlib's `IsPrimePow`
for EVERY natural number `q : ℕ`! -/
theorem isPrimePower_iff_isPrimePow (q : ℕ) :
    LWR.isPrimePower q = true ↔ IsPrimePow q := by
  by_cases hq2 : q < 2
  · unfold LWR.isPrimePower
    rw [ite_eq_left hq2]
    simp only [Bool.false_eq_true, false_iff]
    intro hpp
    have hgt1 := hpp.one_lt
    omega
  · have hge2 : 2 ≤ q := not_lt.mp hq2
    unfold LWR.isPrimePower
    rw [ite_eq_right hq2]
    dsimp only
    rw [beq_iff_eq]
    obtain ⟨hrPrime, hrDvd⟩ := smallestPrimeFactor_prime hge2
    set r := LWR.smallestPrimeFactor q
    obtain ⟨hfac, hndvd, hpos1⟩ := stripFactor_spec (by omega : 0 < q) hrPrime.two_le
    set rem := (LWR.stripFactor q r).1
    set e := (LWR.stripFactor q r).2
    constructor
    · intro hrem1
      have hqPow : q = r ^ e := by simpa [hrem1] using hfac
      have hePos : 0 < e := by
        by_contra h0
        have he0 : e = 0 := by omega
        rw [he0, pow_zero] at hqPow
        omega
      exact ⟨r, e, hrPrime.prime, hePos, hqPow.symm⟩
    · rintro ⟨p, k, hpP, hkPos, rfl⟩
      have hpNat : p.Prime := Nat.prime_iff.mpr hpP
      have hrDvdP : r ∣ p := hrPrime.dvd_of_dvd_pow hrDvd
      have hrEqP : r = p := ((Nat.dvd_prime hpNat).mp hrDvdP).resolve_left hrPrime.ne_one
      by_contra hremNe1
      have hremGt1 : 1 < rem := by omega
      have hmfP : rem.minFac.Prime := Nat.minFac_prime (by omega)
      have hmfDvdPow : rem.minFac ∣ p ^ k := by
        rw [hfac]; exact dvd_mul_of_dvd_left (Nat.minFac_dvd rem) _
      have hmfEqP : rem.minFac = p :=
        ((Nat.dvd_prime hpNat).mp (hmfP.dvd_of_dvd_pow hmfDvdPow)).resolve_left hmfP.ne_one
      apply hndvd
      rw [hrEqP, ← hmfEqP]
      exact Nat.minFac_dvd rem

/-- **Exact Uniform-Interval Multiple Counting Soundness for `shortSecretNonUnitUpper`**:
For any `q ≥ 2` (`r = LWR.smallestPrimeFactor q`) and non-empty integer interval `[a, b]` (`a ≤ b`),
the exact fraction of integers `z ∈ Finset.Icc a b` divisible by `(r : ℤ)` equals
`LWR.shortSecretNonUnitUpper q n k (some (.uniform a b))`! -/
theorem shortSecretNonUnitUpper_uniform_sound {q n k : ℕ} {a b : ℤ}
    (hq : 2 ≤ q) (hab : a ≤ b) :
    let r : ℤ := (LWR.smallestPrimeFactor q : ℤ)
    ((Finset.card ((Finset.Icc a b).filter (fun z : ℤ => r ∣ z)) : ℚ) /
      (Finset.card (Finset.Icc a b) : ℚ)) =
      LWR.shortSecretNonUnitUpper q n k (some (.uniform a b)) := by
  intro r
  have hr2Nat : 2 ≤ LWR.smallestPrimeFactor q := smallestPrimeFactor_ge_two hq
  have hrPos : (0 : ℤ) < r := by dsimp only [r]; exact_mod_cast (show 0 < LWR.smallestPrimeFactor q by omega)
  unfold LWR.shortSecretNonUnitUpper
  rw [ite_eq_right (show ¬ LWR.smallestPrimeFactor q < 2 by omega)]
  dsimp only
  rw [ite_eq_right (show ¬ b < a by omega)]
  -- Bijection between `(Icc a b).filter (r ∣ ·)` and `Icc ((a - 1) / r + 1) (b / r)` via `c ↦ c * r`!
  set cLo : ℤ := (a - 1) / r + 1
  set cHi : ℤ := b / r
  have hbij : Finset.card ((Finset.Icc a b).filter (fun z : ℤ => r ∣ z)) =
      Finset.card (Finset.Icc cLo cHi) := by
    refine Finset.card_nbij' (fun z => z / r) (fun c => c * r) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨hzIcc, ⟨c, rfl⟩⟩ := Finset.mem_filter.mp hz
      obtain ⟨haLe, hbGe⟩ := Finset.mem_Icc.mp hzIcc
      dsimp only
      rw [mul_comm r c, Int.mul_ediv_cancel c (ne_of_gt hrPos)]
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have hlt : a - 1 < c * r := by rw [mul_comm]; linarith
        have hdivLt : (a - 1) / r < c := (Int.ediv_lt_iff_lt_mul hrPos).mpr hlt
        dsimp only [cLo]; omega
      · dsimp only [cHi]
        exact (Int.le_ediv_iff_mul_le hrPos).mpr (by rwa [mul_comm])
    · intro c hc
      obtain ⟨hcLo, hcHi⟩ := Finset.mem_Icc.mp hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ⟨c, (mul_comm r c).symm⟩⟩
      · have hdivLt : (a - 1) / r < c := by dsimp only [cLo] at hcLo; omega
        have hlt : a - 1 < c * r := (Int.ediv_lt_iff_lt_mul hrPos).mp hdivLt
        dsimp only; linarith
      · dsimp only; exact (Int.le_ediv_iff_mul_le hrPos).mp hcHi
    · intro z hz
      obtain ⟨_, ⟨c, rfl⟩⟩ := Finset.mem_filter.mp hz
      dsimp only
      rw [mul_comm r c, Int.mul_ediv_cancel c (ne_of_gt hrPos), mul_comm c r]
    · intro c _
      dsimp only
      exact Int.mul_ediv_cancel c (ne_of_gt hrPos)
  have hcLoLeHi1 : cLo ≤ cHi + 1 := by
    dsimp only [cLo, cHi]
    have hmono : (a - 1) / r ≤ b / r := Int.ediv_le_ediv hrPos (by omega)
    omega
  have hcardMults : (Finset.card (Finset.Icc cLo cHi) : ℤ) = b / r - (a - 1) / r := by
    rw [Int.card_Icc]
    dsimp only [cLo, cHi] at hcLoLeHi1 ⊢; omega
  have hcardAll : (Finset.card (Finset.Icc a b) : ℤ) = b - a + 1 := by
    rw [Int.card_Icc]; omega
  rw [hbij]
  have h1 : (Finset.card (Finset.Icc cLo cHi) : ℚ) = ((b / r - (a - 1) / r : ℤ) : ℚ) := by
    exact_mod_cast hcardMults
  have h2 : (Finset.card (Finset.Icc a b) : ℚ) = ((b - a + 1 : ℤ) : ℚ) := by
    exact_mod_cast hcardAll
  rw [h1, h2]

/-- **CRT Negacyclic Unit Decomposition (`ZMod (q₁ * q₂)[X] / (X^N + 1)`)**:
For coprime moduli `q₁, q₂` (`Nat.Coprime q₁ q₂`), a negacyclic polynomial
`f : Fin N → ZMod (q₁ * q₂)` is invertible under `lwrNegacyclicMul` if and only if
its reductions mod `q₁` and mod `q₂` are both invertible under `lwrNegacyclicMul`! -/
theorem lwrNegacyclicUnit_coprime_iff {q₁ q₂ N : ℕ} (hcop : Nat.Coprime q₁ q₂)
    (f : Fin N → ZMod (q₁ * q₂)) :
    (∃ g : Fin N → ZMod (q₁ * q₂),
      lwrNegacyclicMul f g = lwrNegacyclicId (ZMod (q₁ * q₂)) N) ↔
    ((∃ g₁ : Fin N → ZMod q₁,
        lwrNegacyclicMul (fun k => ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (f k)) g₁ =
          lwrNegacyclicId (ZMod q₁) N) ∧
     (∃ g₂ : Fin N → ZMod q₂,
        lwrNegacyclicMul (fun k => ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (f k)) g₂ =
          lwrNegacyclicId (ZMod q₂) N)) := by
  set π₁ : ZMod (q₁ * q₂) →+* ZMod q₁ := ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)
  set π₂ : ZMod (q₁ * q₂) →+* ZMod q₂ := ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)
  have hmapId : ∀ {S : Type} [CommRing S] (φ : ZMod (q₁ * q₂) →+* S),
      (fun k => φ (lwrNegacyclicId (ZMod (q₁ * q₂)) N k)) = lwrNegacyclicId S N := by
    intro S _ φ; ext k; unfold lwrNegacyclicId
    by_cases hk0 : k.val = 0
    · rw [ite_eq_left hk0, ite_eq_left hk0, map_one]
    · rw [ite_eq_right hk0, ite_eq_right hk0, map_zero]
  constructor
  · rintro ⟨g, hfg⟩
    refine ⟨⟨fun k => π₁ (g k), ?_⟩, ⟨fun k => π₂ (g k), ?_⟩⟩
    · rw [← map_lwrNegacyclicMul π₁ f g, hfg]; exact hmapId π₁
    · rw [← map_lwrNegacyclicMul π₂ f g, hfg]; exact hmapId π₂
  · rintro ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩
    set e := ZMod.chineseRemainder hcop
    have he1 : (RingHom.fst (ZMod q₁) (ZMod q₂)).comp e.toRingHom = π₁ := Subsingleton.elim _ _
    have he2 : (RingHom.snd (ZMod q₁) (ZMod q₂)).comp e.toRingHom = π₂ := Subsingleton.elim _ _
    have hfst : ∀ x : ZMod (q₁ * q₂), (e x).1 = π₁ x := fun x =>
      congrArg (· x) (congrArg DFunLike.coe he1)
    have hsnd : ∀ x : ZMod (q₁ * q₂), (e x).2 = π₂ x := fun x =>
      congrArg (· x) (congrArg DFunLike.coe he2)
    let g (k : Fin N) : ZMod (q₁ * q₂) := e.symm (g₁ k, g₂ k)
    have hg1Eq : (fun k => π₁ (g k)) = g₁ := by
      ext k; dsimp only [g]; rw [← hfst, e.apply_symm_apply]
    have hg2Eq : (fun k => π₂ (g k)) = g₂ := by
      ext k; dsimp only [g]; rw [← hsnd, e.apply_symm_apply]
    refine ⟨g, ?_⟩
    ext k
    apply e.injective
    apply Prod.ext
    · rw [hfst, hfst]
      have h1 := congrFun (map_lwrNegacyclicMul π₁ f g) k
      rw [h1, hg1Eq, hg₁, ← congrFun (hmapId π₁) k]
    · rw [hsnd, hsnd]
      have h2 := congrFun (map_lwrNegacyclicMul π₂ f g) k
      rw [h2, hg2Eq, hg₂, ← congrFun (hmapId π₂) k]

/-- **CRT RNS Composite NTT Non-Unit Density Soundness (`MLWR_RNS_FHE`, `q = q₁ * q₂`)**:
For any two distinct odd NTT primes `q₁, q₂` (`2 < q₁, 2 < q₂, q₁ ≠ q₂`) and `N ≥ 1` where
`R_q ≃+* (Fin N → ZMod q₁) × (Fin N → ZMod q₂)` (e.g. `MLWR_RNS_FHE` with `q = 786433 * 65537`),
the exact fraction of non-units in `R_q` is `1 - ((1 - 1/q₁) (1 - 1/q₂))^N`, and
`LWR.ringNonUnitFraction (q₁ * q₂) N` is a **100% sound upper bound** on this exact density! -/
theorem ringNonUnitFraction_coprime_ntt_sound {R_q : Type*} [CommRing R_q] [Fintype R_q]
    [DecidablePred (IsUnit : R_q → Prop)]
    {q₁ q₂ N : ℕ} (hq₁P : q₁.Prime) (hq₂P : q₂.Prime)
    (hq₁Odd : 2 < q₁) (hq₂Odd : 2 < q₂) (hne : q₁ ≠ q₂)
    (φ : R_q ≃+* (Fin N → ZMod q₁) × (Fin N → ZMod q₂)) :
    ((Fintype.card {x : R_q // ¬ IsUnit x} : ℚ) / (Fintype.card R_q : ℚ)) =
      1 - ((1 - 1 / (q₁ : ℚ)) * (1 - 1 / (q₂ : ℚ))) ^ N ∧
    ((Fintype.card {x : R_q // ¬ IsUnit x} : ℚ) / (Fintype.card R_q : ℚ)) ≤
      LWR.ringNonUnitFraction (q₁ * q₂) N := by
  have : Fact q₁.Prime := ⟨hq₁P⟩
  have : Fact q₂.Prime := ⟨hq₂P⟩
  let _ : DecidablePred (IsUnit : (Fin N → ZMod q₁) → Prop) := Classical.decPred _
  let _ : DecidablePred (IsUnit : (Fin N → ZMod q₂) → Prop) := Classical.decPred _
  have hq₁PosQ : (0 : ℚ) < (q₁ : ℚ) := by exact_mod_cast (show 0 < q₁ by omega)
  have hq₂PosQ : (0 : ℚ) < (q₂ : ℚ) := by exact_mod_cast (show 0 < q₂ by omega)
  have hcardR : Fintype.card R_q = q₁ ^ N * q₂ ^ N := by
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin]
  have hunitCardFactor : ∀ (p : ℕ) [Fact p.Prime]
      [DecidablePred (IsUnit : (Fin N → ZMod p) → Prop)],
      Fintype.card {v : Fin N → ZMod p // IsUnit v} = (p - 1) ^ N := by
    intro p hpFact _
    have hpPrime := hpFact.out
    have hbij : {v : Fin N → ZMod p // IsUnit v} ≃ (Fin N → {z : ZMod p // z ≠ 0}) :=
      { toFun := fun ⟨v, hv⟩ i => ⟨v i, (Pi.isUnit_iff.mp hv i).ne_zero⟩
        invFun := fun u => ⟨fun i => (u i).1, Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (u i).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr hbij, Fintype.card_fun, Fintype.card_fin]
    have hcompl := Fintype.card_subtype_compl (fun z : ZMod p => z = 0)
    have h0card : Fintype.card {z : ZMod p // z = 0} = 1 := Fintype.card_unique
    rw [hcompl, ZMod.card, h0card]
  have hunitCard : Fintype.card {x : R_q // IsUnit x} = (q₁ - 1) ^ N * (q₂ - 1) ^ N := by
    have hbij : {x : R_q // IsUnit x} ≃
        {v₁ : Fin N → ZMod q₁ // IsUnit v₁} × {v₂ : Fin N → ZMod q₂ // IsUnit v₂} :=
      { toFun := fun ⟨x, hx⟩ =>
          have hφ : IsUnit (φ x) := hx.map φ.toRingHom.toMonoidHom
          ⟨⟨(φ x).1, (Prod.isUnit_iff.mp hφ).1⟩, ⟨(φ x).2, (Prod.isUnit_iff.mp hφ).2⟩⟩
        invFun := fun ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩ =>
          ⟨φ.symm (v₁, v₂), (Prod.isUnit_iff.mpr ⟨hv₁, hv₂⟩).map φ.symm.toRingHom.toMonoidHom⟩
        left_inv := fun ⟨x, _⟩ => by ext; simp
        right_inv := fun ⟨⟨v₁, _⟩, ⟨v₂, _⟩⟩ => by simp }
    rw [Fintype.card_congr hbij, Fintype.card_prod, hunitCardFactor q₁, hunitCardFactor q₂]
  have hnonUnitCard : Fintype.card {x : R_q // ¬ IsUnit x} =
      q₁ ^ N * q₂ ^ N - (q₁ - 1) ^ N * (q₂ - 1) ^ N := by
    rw [Fintype.card_subtype_compl, hcardR, hunitCard]
  have hpowLe : (q₁ - 1) ^ N * (q₂ - 1) ^ N ≤ q₁ ^ N * q₂ ^ N :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le _ _) N) (Nat.pow_le_pow_left (Nat.sub_le _ _) N)
  have hexact : ((Fintype.card {x : R_q // ¬ IsUnit x} : ℚ) / (Fintype.card R_q : ℚ)) =
      1 - ((1 - 1 / (q₁ : ℚ)) * (1 - 1 / (q₂ : ℚ))) ^ N := by
    rw [hnonUnitCard, hcardR, Nat.cast_sub hpowLe]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ q₁), Nat.cast_sub (by omega : 1 ≤ q₂), Nat.cast_one]
    have hdenNe : (q₁ : ℚ) ^ N * (q₂ : ℚ) ^ N ≠ 0 :=
      mul_ne_zero (pow_ne_zero N hq₁PosQ.ne') (pow_ne_zero N hq₂PosQ.ne')
    rw [sub_div, div_self hdenNe, mul_pow, mul_div_mul_comm, ← div_pow, ← div_pow,
        sub_div, sub_div, div_self hq₁PosQ.ne', div_self hq₂PosQ.ne']
  refine ⟨hexact, ?_⟩
  rw [hexact]
  have hqOdd : (q₁ * q₂) % 2 ≠ 0 := by
    intro hm
    have h2 : 2 ∣ q₁ * q₂ := Nat.dvd_of_mod_eq_zero hm
    rcases Nat.prime_two.dvd_mul.mp h2 with h21 | h22
    · have := ((Nat.dvd_prime hq₁P).mp h21).resolve_left (by omega); omega
    · have := ((Nat.dvd_prime hq₂P).mp h22).resolve_left (by omega); omega
  have hpowF : LWR.isPowerOfTwo (q₁ * q₂) = false := by
    unfold LWR.isPowerOfTwo
    rw [Bool.and_eq_false_iff]; right
    unfold LWR.stripFactor
    have hnot : ¬ (0 < q₁ * q₂ ∧ 2 ≤ 2 ∧ (q₁ * q₂) % 2 = 0) := fun ⟨_, _, hm⟩ => hqOdd hm
    rw [ite_eq_right hnot]
    exact beq_false_of_ne (by nlinarith)
  unfold LWR.ringNonUnitFraction
  rw [ite_eq_right (show ¬ q₁ * q₂ < 2 by nlinarith)]
  simp only [hpowF, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    beq_false_of_ne hqOdd]
  have hcop : Nat.Coprime q₁ q₂ :=
    (hq₁P.coprime_iff_not_dvd.mpr fun hd =>
      hne (((Nat.dvd_prime hq₂P).mp hd).resolve_left hq₁P.ne_one))
  have hnuEq : 1 - LWR.nonUnitFraction (q₁ * q₂) =
      (1 - 1 / (q₁ : ℚ)) * (1 - 1 / (q₂ : ℚ)) := by
    unfold LWR.nonUnitFraction
    have hne0 : (q₁ * q₂ == 0) = false := beq_false_of_ne (by nlinarith)
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, eulerPhi_eq_natTotient,
      Nat.totient_mul hcop, Nat.totient_prime hq₁P, Nat.totient_prime hq₂P]
    have hle : (q₁ - 1) * (q₂ - 1) ≤ q₁ * q₂ :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    rw [Nat.cast_sub hle]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ q₁), Nat.cast_sub (by omega : 1 ≤ q₂), Nat.cast_one]
    field_simp [hq₁PosQ.ne', hq₂PosQ.ne']
    ring
  rw [← hnuEq]
  have ⟨_, hnuLt1⟩ := nonUnitFraction_bounds (show 2 ≤ q₁ * q₂ by nlinarith)
  apply le_min
  · have hnn : (0 : ℚ) ≤ (1 - LWR.nonUnitFraction (q₁ * q₂)) ^ N :=
      pow_nonneg (by linarith) N
    linarith
  · have hbern : 1 + (N : ℚ) * (-LWR.nonUnitFraction (q₁ * q₂)) ≤
        (1 + (-LWR.nonUnitFraction (q₁ * q₂))) ^ N :=
      one_add_mul_le_pow (by linarith) N
    have hrew : (1 + (-LWR.nonUnitFraction (q₁ * q₂))) ^ N =
        (1 - LWR.nonUnitFraction (q₁ * q₂)) ^ N := by ring
    rw [hrew] at hbern
    nlinarith

/-! #### End-to-End Composed LWR Security Transfer Theorems for All Modes -/

/-- **End-to-End Composed Structured Module-LWR Security Transfer (`reduceLWR_moduleOneUnknown_transfer_closed`)**: -/
theorem reduceLWR_moduleOneUnknown_transfer_closed {lwr : LWRParams} {prec : ℕ}
    {lweTargetBits : ℚ} {ε_LWE ε_LWR : ℝ}
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hN : 1 < lwr.ringDegree) (hk : 2 ≤ lwr.moduleRank)
    (hnEq : lwr.moduleRank * lwr.ringDegree = lwr.n)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hModRed : ε_LWR ≤ ε_LWE +
      ((LWR.ringNonUnitFraction lwr.q lwr.ringDegree : ℚ) : ℝ) ^ (lwr.moduleRank - 1))
    (hLeOne : ε_LWR ≤ 1) :
    let red := LWR.reduceLWR lwr .moduleOneUnknown prec
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits red (Interval.point lweTargetBits) prec).lo : ℝ)) := by
  intro red
  rcases reduceLWR_moduleOneUnknown_stat_bound (prec := prec) hp2 hpq hdvd hN hk hnEq with
    ⟨_, hcg, hexp, hmult, _, _, _, hstat⟩
  have hRed : ε_LWR ≤ (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE +
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
    rw [hmult]; simp only [Interval.point, Rat.cast_zero, Real.rpow_zero, one_mul]; linarith
  exact translateSecurityBits_closed_linear red lweTargetBits hcg hexp hLwe hRed hLeOne

/-- **End-to-End Composed Theorem 5.2 Short-Secret LWR Security Transfer (`reduceLWR_shortSecret_transfer_closed`)**: -/
theorem reduceLWR_shortSecret_transfer_closed {lwr : LWRParams} {g prec : ℕ}
    {lweTargetBits : ℚ} {ε_LWE ε_LWR : ℝ}
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hk2 : 2 ≤ lwr.q / lwr.p)
    (hpp : LWR.isPrimePower lwr.q = true)
    (hn2 : 2 ≤ lwr.n) (hg1 : 1 ≤ g)
    (hmatch : lwr.shortSecretMatchesError prec = true)
    (hnuXiPos : (0 : ℚ) < LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs)
    (hnuXiLt1 : LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs < 1)
    (hεNn : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hThm52 : ε_LWR ≤ (1 / (1 - (1 / ((2 : ℝ) ^ g))) ^ 2) * ε_LWE +
      ((LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs : ℚ) : ℝ) ^ (lwr.n - 1))
    (hLeOne : ε_LWR ≤ 1) :
    let red := LWR.reduceLWR lwr (.shortSecret g) prec
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits red (Interval.point lweTargetBits) prec).lo : ℝ)) := by
  intro red
  rcases reduceLWR_shortSecret_general_stat_bound (prec := prec) hp2 hpq hdvd hk2 hpp hn2 hg1
      hmatch hnuXiPos hnuXiLt1 with
    ⟨_, hcg, hexp, _, _, hmult, hstat⟩
  have hRed : ε_LWR ≤ (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE +
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right hmult hεNn
    linarith
  exact translateSecurityBits_closed_linear red lweTargetBits hcg hexp hLwe hRed hLeOne

/-- **End-to-End Composed Proposition 6.1 LWR Security Transfer (`reduceLWR_fewMoreUnknowns_transfer_closed`)**: -/
theorem reduceLWR_fewMoreUnknowns_transfer_closed {lwr : LWRParams} {psi : NoiseDist}
    {mVal eta J prec : ℕ} {lweTargetBits : ℚ} {ε_LWE ε_LWR : ℝ}
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q) (hdvd : lwr.q % lwr.p = 0)
    (hm : lwr.m = some mVal)
    (hnarrow : LWR.narrowBound psi = some eta) (hetaPos : 1 ≤ eta)
    (h2eta : 2 * eta < lwr.q / lwr.p)
    (hJ1 : 1 ≤ J) (hJn : J + 2 ≤ lwr.n) (hJnLwe : J ≤ lwr.n - J - 1)
    (hJm : J < mVal)
    (hratio :
      let pCorner : ℚ := ((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)
      (((mVal - (J + 1) : ℕ) : ℚ) / ((J + 2 : ℕ) : ℚ)) * (pCorner / (1 - pCorner)) < 1)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hProp61 :
      let pCornerR : ℝ := ((2 * eta : ℕ) : ℝ) / ((lwr.q / lwr.p : ℕ) : ℝ)
      let nuR : ℝ := 1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)
      ε_LWR ≤ ε_LWE + (∑ j ∈ Finset.Icc (J + 1) mVal, binomPmfReal mVal pCornerR j) +
        ((2 * J + 1 : ℕ) : ℝ) * nuR ^ ((lwr.n - J - 1) - J + 1))
    (hLeOne : ε_LWR ≤ 1) :
    let red := LWR.reduceLWR lwr (.fewMoreUnknowns psi (some J)) prec
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits red (Interval.point lweTargetBits) prec).lo : ℝ)) := by
  intro red
  rcases reduceLWR_fewMoreUnknowns_stat_bound (prec := prec) hp2 hpq hdvd hm hnarrow hetaPos h2eta
    hJ1 hJn hJnLwe hJm hratio with ⟨_, hcg, hexp, hmult, _, _, hstat⟩
  have hRed : ε_LWR ≤ (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE +
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
    rw [hmult]; simp only [Interval.point, Rat.cast_zero, Real.rpow_zero, one_mul]
    dsimp only at hProp61; linarith
  exact translateSecurityBits_closed_linear red lweTargetBits hcg hexp hLwe hRed hLeOne

/-- **End-to-End Composed Theorem 6.2 Narrow-Error Same-Dimension LWR Security Transfer
(`reduceLWR_sameDimension_transfer_closed`)**: -/
theorem reduceLWR_sameDimension_transfer_closed {lwr : LWRParams} {psi : NoiseDist}
    {usePartB : Bool} {mVal eta prec : ℕ} {lweTargetBits : ℚ} {ε_LWE ε_LWR : ℝ}
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hm : lwr.m = some mVal) (hn2 : 2 ≤ lwr.n) (hm1 : 1 ≤ mVal)
    (hmedDist : LWR.isMedianZeroNoiseDist psi = true)
    (hnarrow : LWR.narrowBound psi = some eta)
    (hfit : 2 * mVal * eta * lwr.p ≤ lwr.q)
    (hεNn : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hThm62 :
      let nuR : ℝ := 1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)
      let thetaQ : ℚ := if usePartB then (lwr.q : ℚ) else LWR.peakInverseMass psi eta
      ε_LWR ≤ (Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (ε_LWE + 2 * nuR ^ (lwr.n - 1))) + nuR ^ lwr.n) /
        (1 - nuR))
    (hLeOne : ε_LWR ≤ 1) :
    let red := LWR.reduceLWR lwr (.sameDimension psi usePartB) prec
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits red (Interval.point lweTargetBits) prec).lo : ℝ)) := by
  intro red
  rcases reduceLWR_sameDimension_stat_bound (prec := prec) hp2 hpq hm hn2 hm1 hmedDist hnarrow hfit with
    ⟨_, hcg, hexp, _, _, hmult, hstat⟩
  set nuR : ℝ := 1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)
  set thetaQ : ℚ := if usePartB then (lwr.q : ℚ) else LWR.peakInverseMass psi eta
  have hq2 : 2 ≤ lwr.q := le_trans hp2 hpq
  have ⟨hnuPos, hnuLt1⟩ := nonUnitFraction_bounds hq2
  have hnuEq : ((LWR.nonUnitFraction lwr.q : ℚ) : ℝ) = nuR :=
    nonUnitFraction_eq_real (by omega : 1 ≤ lwr.q)
  have hnuNn : 0 ≤ nuR := by rw [← hnuEq]; exact_mod_cast hnuPos.le
  have homPos : 0 < 1 - nuR := by
    have : nuR < 1 := by rw [← hnuEq]; exact_mod_cast hnuLt1
    linarith
  set δ₁ : ℝ := 2 * nuR ^ (lwr.n - 1)
  set δ₂ : ℝ := nuR ^ lwr.n / (1 - nuR)
  have hδ₁Nn : 0 ≤ δ₁ := by dsimp only [δ₁]; positivity
  -- Wait: notice `hstat` bounds `(√(8 θ³ δ₁) + nuR^n) / (1 - nuR)`, while `translateSecurityBits_closed_sqrt`
  -- uses `2^{multLossLog2.hi} * √δ₁ + δ₂`! Let's split `√(ε + δ₁) ≤ √ε + √δ₁` directly here!
  have hsqrtSplit : Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (ε_LWE + δ₁)) ≤
      Real.sqrt (8 * (thetaQ : ℝ) ^ 3) * Real.sqrt ε_LWE +
      Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * δ₁) := by
    have hthetaPos : (0 : ℚ) < thetaQ := by
      dsimp only [thetaQ]
      cases usePartB
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact peakInverseMass_pos psi eta
      · simp only [↓reduceIte]; exact_mod_cast (show 0 < lwr.q by omega)
    have h8Pos : (0 : ℝ) ≤ 8 * (thetaQ : ℝ) ^ 3 := by
      have : (0 : ℝ) < (thetaQ : ℝ) := by exact_mod_cast hthetaPos
      positivity
    rw [Real.sqrt_mul h8Pos (ε_LWE + δ₁), Real.sqrt_mul h8Pos δ₁, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hsq : (Real.sqrt ε_LWE + Real.sqrt δ₁) ^ 2 =
        ε_LWE + δ₁ + 2 * Real.sqrt ε_LWE * Real.sqrt δ₁ := by
      ring_nf; rw [Real.sq_sqrt hεNn, Real.sq_sqrt hδ₁Nn]
    rw [hsq]
    have : 0 ≤ 2 * Real.sqrt ε_LWE * Real.sqrt δ₁ := by positivity
    linarith
  have hRedComb : ε_LWR ≤ (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * Real.sqrt (ε_LWE + 0) +
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
    dsimp only at hThm62
    have hdivSplit : (Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (ε_LWE + δ₁)) + nuR ^ lwr.n) / (1 - nuR) ≤
        (Real.sqrt (8 * (thetaQ : ℝ) ^ 3) / (1 - nuR)) * Real.sqrt ε_LWE +
        (Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * δ₁) + nuR ^ lwr.n) / (1 - nuR) := by
      have h1 := div_le_div_of_nonneg_right (add_le_add hsqrtSplit (le_refl (nuR ^ lwr.n))) homPos.le
      calc (Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (ε_LWE + δ₁)) + nuR ^ lwr.n) / (1 - nuR)
          ≤ (Real.sqrt (8 * (thetaQ : ℝ) ^ 3) * Real.sqrt ε_LWE +
              Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * δ₁) + nuR ^ lwr.n) / (1 - nuR) := h1
        _ = (Real.sqrt (8 * (thetaQ : ℝ) ^ 3) / (1 - nuR)) * Real.sqrt ε_LWE +
              (Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * δ₁) + nuR ^ lwr.n) / (1 - nuR) := by
              rw [add_assoc, add_div, mul_div_right_comm]
    have hm1 := mul_le_mul_of_nonneg_right hmult (Real.sqrt_nonneg ε_LWE)
    rw [add_zero]
    linarith
  exact translateSecurityBits_closed_sqrt red lweTargetBits hcg hexp hεNn le_rfl hLwe
    (by simp [Real.sqrt_zero]) hRedComb hLeOne

/-- **End-to-End Composed Theorem 6.2 Gaussian Same-Dimension LWR Security Transfer
(`reduceLWR_sameDimension_gaussian_transfer_closed`)**: -/
theorem reduceLWR_sameDimension_gaussian_transfer_closed {lwr : LWRParams} {psi : NoiseDist}
    {usePartB : Bool} {mVal prec : ℕ} {lweTargetBits : ℚ} {ε_LWE ε_LWR : ℝ}
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hm : lwr.m = some mVal) (hn2 : 2 ≤ lwr.n) (hm1 : 1 ≤ mVal)
    (hmedDist : LWR.isMedianZeroNoiseDist psi = true)
    (hgauss : LWR.narrowBound psi = none)
    (heta1 : 1 ≤ lwr.q / (2 * mVal * lwr.p))
    (hvar : 0 ≤ (psi.varianceInterval mVal prec).lo)
    (hsig2Pos : (0 : ℚ) < (Interval.mulRound (psi.stddevInterval mVal prec)
      (psi.stddevInterval mVal prec) prec).lo)
    (hεNn : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hThm62G :
      let maxEta := lwr.q / (2 * mVal * lwr.p)
      let mTot := if usePartB then mVal else mVal + 3
      let nuR : ℝ := 1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)
      let thetaQ : ℚ := if usePartB then (lwr.q : ℚ) else ((2 * maxEta + 1 : ℕ) : ℚ)
      let sigR : ℝ := psi.stddevReal mVal
      let tailR : ℝ := ((2 * mTot : ℕ) : ℝ) * Real.exp (-(((maxEta + 1 : ℕ) : ℝ) ^ 2 / (2 * sigR ^ 2)))
      ε_LWR ≤ (Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (ε_LWE + 2 * nuR ^ (lwr.n - 1) + tailR)) + nuR ^ lwr.n) /
        (1 - nuR))
    (hLeOne : ε_LWR ≤ 1) :
    let red := LWR.reduceLWR lwr (.sameDimension psi usePartB) prec
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits red (Interval.point lweTargetBits) prec).lo : ℝ)) := by
  intro red
  rcases reduceLWR_sameDimension_gaussian_stat_bound (prec := prec) hp2 hpq hm hn2 hm1
    hmedDist hgauss heta1 hvar hsig2Pos with ⟨_, hcg, hexp, _, _, hmult, hstat⟩
  set maxEta := lwr.q / (2 * mVal * lwr.p)
  set mTot := if usePartB then mVal else mVal + 3
  set nuR : ℝ := 1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)
  set thetaQ : ℚ := if usePartB then (lwr.q : ℚ) else ((2 * maxEta + 1 : ℕ) : ℚ)
  set sigR : ℝ := psi.stddevReal mVal
  set tailR : ℝ := ((2 * mTot : ℕ) : ℝ) * Real.exp (-(((maxEta + 1 : ℕ) : ℝ) ^ 2 / (2 * sigR ^ 2)))
  have hq2 : 2 ≤ lwr.q := le_trans hp2 hpq
  have ⟨hnuPos, hnuLt1⟩ := nonUnitFraction_bounds hq2
  have hnuEq : ((LWR.nonUnitFraction lwr.q : ℚ) : ℝ) = nuR :=
    nonUnitFraction_eq_real (by omega : 1 ≤ lwr.q)
  have hnuNn : 0 ≤ nuR := by rw [← hnuEq]; exact_mod_cast hnuPos.le
  have homPos : 0 < 1 - nuR := by
    have : nuR < 1 := by rw [← hnuEq]; exact_mod_cast hnuLt1
    linarith
  set δ₁ : ℝ := 2 * nuR ^ (lwr.n - 1) + tailR
  have hδ₁Nn : 0 ≤ δ₁ := by dsimp only [δ₁, tailR]; positivity
  have hsqrtSplit : Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (ε_LWE + δ₁)) ≤
      Real.sqrt (8 * (thetaQ : ℝ) ^ 3) * Real.sqrt ε_LWE +
      Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * δ₁) := by
    have hthetaPos : (0 : ℚ) < thetaQ := by
      dsimp only [thetaQ]
      cases usePartB
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact_mod_cast (show 0 < 2 * maxEta + 1 by omega)
      · simp only [↓reduceIte]; exact_mod_cast (show 0 < lwr.q by omega)
    have h8Pos : (0 : ℝ) ≤ 8 * (thetaQ : ℝ) ^ 3 := by
      have : (0 : ℝ) < (thetaQ : ℝ) := by exact_mod_cast hthetaPos
      positivity
    rw [Real.sqrt_mul h8Pos (ε_LWE + δ₁), Real.sqrt_mul h8Pos δ₁, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hsq : (Real.sqrt ε_LWE + Real.sqrt δ₁) ^ 2 =
        ε_LWE + δ₁ + 2 * Real.sqrt ε_LWE * Real.sqrt δ₁ := by
      ring_nf; rw [Real.sq_sqrt hεNn, Real.sq_sqrt hδ₁Nn]
    rw [hsq]
    have : 0 ≤ 2 * Real.sqrt ε_LWE * Real.sqrt δ₁ := by positivity
    linarith
  have hRedComb : ε_LWR ≤ (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * Real.sqrt (ε_LWE + 0) +
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
    dsimp only at hThm62G
    have hassoc : ε_LWE + 2 * nuR ^ (lwr.n - 1) + tailR = ε_LWE + δ₁ := by dsimp only [δ₁]; ring
    rw [hassoc] at hThm62G
    have hdivSplit : (Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (ε_LWE + δ₁)) + nuR ^ lwr.n) / (1 - nuR) ≤
        (Real.sqrt (8 * (thetaQ : ℝ) ^ 3) / (1 - nuR)) * Real.sqrt ε_LWE +
        (Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * δ₁) + nuR ^ lwr.n) / (1 - nuR) := by
      have h1 := div_le_div_of_nonneg_right (add_le_add hsqrtSplit (le_refl (nuR ^ lwr.n))) homPos.le
      calc (Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (ε_LWE + δ₁)) + nuR ^ lwr.n) / (1 - nuR)
          ≤ (Real.sqrt (8 * (thetaQ : ℝ) ^ 3) * Real.sqrt ε_LWE +
              Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * δ₁) + nuR ^ lwr.n) / (1 - nuR) := h1
        _ = (Real.sqrt (8 * (thetaQ : ℝ) ^ 3) / (1 - nuR)) * Real.sqrt ε_LWE +
              (Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * δ₁) + nuR ^ lwr.n) / (1 - nuR) := by
              rw [add_assoc, add_div, mul_div_right_comm]
    have hm1 := mul_le_mul_of_nonneg_right hmult (Real.sqrt_nonneg ε_LWE)
    rw [add_zero]
    linarith
  exact translateSecurityBits_closed_sqrt red lweTargetBits hcg hexp hεNn le_rfl hLwe
    (by simp [Real.sqrt_zero]) hRedComb hLeOne

/-! #### Complete Finite-PMF Game-Hybrid Proof of Theorem 3.4 (`000062-lwr-from-lwe`) -/

/-- Exact integer representative `o / p - i` in the rounding interval `[o / p - k + 1, o / p]`
for `i : Fin k` (`000062-lwr-from-lwe` §2). -/
def lwrRoundingErrorZ (p : ℕ) (o : ℤ) {k : ℕ} (i : Fin k) : ℤ :=
  o / (p : ℤ) - (i.val : ℤ)

/-- **Complete Assumption-Free Finite-PMF Game-Hybrid Reduction of Theorem 3.4 (`000062-lwr-from-lwe`)**:
Let `q = k * p` (`k, p > 0`), `o : ℤ`, and `D : Matrix (Fin m) (Fin (n + 1)) (ZMod q) → (Fin m → ZMod p) → ℝ`
be ANY `[0, 1]`-valued distinguisher (`0 ≤ D A' w ≤ 1`).
Define the Theorem 3.4 reduction `D_red(A, b)` (drawing `w ← U((ZMod p)^m)` and `z ← U((ZMod q)^n)`):
  `D_red(A, b) := 𝔼_{w, z}[ D(rowRepairMatrix A (k · w - b) z, w) ]`.
Then:
1. On the **Uniform** challenge `(A, b) ← U((ZMod q)^{m × n} × (ZMod q)^m)`, `D_red` has the
   **EXACT SAME** expectation as `D` on Uniform `(A', w) ← U((ZMod q)^{m × (n + 1)} × (ZMod p)^m)`!
2. On the **Real LWE** challenge (`A ← U`, `s ← U((ZMod q)^n)`, `e_i = lwrRoundingErrorZ p o (idx_i)`
   with `idx ← U((Fin k)^m)`, `b = A *ᵥ s + e`), the expectation of `D_red(A, b)` differs from
   the expectation of `D(A', round(A' *ᵥ s'))` on Real LWR (`A' ← U`, `s' ← U((ZMod q)^{n + 1})`)
   by **at most `(1 - φ(q) / q) ^ n`**!
3. Therefore, **`|Adv_LWR(D) - Adv_LWE(D_red)| ≤ (1 - φ(q) / q) ^ n`** (and in particular
   `Adv_LWR(D) ≤ Adv_LWE(D_red) + (1 - φ(q) / q) ^ n`) with ZERO unproven probabilistic assumptions! -/
theorem lwr_pmf_game_hybrid_reduction {m n k p : ℕ} [NeZero (k * p)] [NeZero p]
    (hk : 0 < k) (hp : 0 < p) (o : ℤ)
    (D : Matrix (Fin m) (Fin (n + 1)) (ZMod (k * p)) → (Fin m → ZMod p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let q := k * p
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → ZMod q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → ZMod p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → Fin k) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin n → ZMod q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (n + 1) → ZMod q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin n) (ZMod q)) (b : Fin m → ZMod q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → ZMod p, ∑ z : Fin n → ZMod q,
        D (rowRepairMatrix A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z) w
    let Exp_LWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ s' : Fin (n + 1) → ZMod q,
        D A' (fun i => roundToZMod q p o ((A' *ᵥ s') i))
    let Exp_LWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ w : Fin m → ZMod p,
        D A' w
    let Exp_LWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ s : Fin n → ZMod q,
        ∑ idx : Fin m → Fin k,
          D_red A (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q))
    let Exp_LWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ b : Fin m → ZMod q,
        D_red A b
    Exp_LWE_Unif = Exp_LWR_Unif ∧
    |Exp_LWR_Real - Exp_LWE_Real| ≤ (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ n ∧
    (Exp_LWR_Real - Exp_LWR_Unif) ≤
      (Exp_LWE_Real - Exp_LWE_Unif) + (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ n := by
  intro q N_A N_A' N_b N_w N_e N_s N_s' D_red Exp_LWR_Real Exp_LWR_Unif Exp_LWE_Real Exp_LWE_Unif
  have hqPos : 0 < q := Nat.mul_pos hk hp
  have hqCard : Fintype.card (ZMod q) = q := ZMod.card q
  have hpCard : Fintype.card (ZMod p) = p := ZMod.card p
  have hcardMat : ∀ a b : ℕ, Fintype.card (Matrix (Fin a) (Fin b) (ZMod q)) = q ^ (a * b) := by
    intro a b
    rw [← Fintype.card_congr Matrix.of, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, hqCard, ← pow_mul, Nat.mul_comm]
  have hNA : N_A = ((q ^ (m * n) : ℕ) : ℝ) := by
    dsimp only [N_A]; rw [hcardMat]
  have hNA' : N_A' = ((q ^ (m * (n + 1)) : ℕ) : ℝ) := by
    dsimp only [N_A']; rw [hcardMat]
  have hNb : N_b = ((q ^ m : ℕ) : ℝ) := by
    dsimp only [N_b]; rw [Fintype.card_fun, Fintype.card_fin, hqCard]
  have hNw : N_w = ((p ^ m : ℕ) : ℝ) := by
    dsimp only [N_w]; rw [Fintype.card_fun, Fintype.card_fin, hpCard]
  have hNe : N_e = ((k ^ m : ℕ) : ℝ) := by
    dsimp only [N_e]; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hNs : N_s = ((q ^ n : ℕ) : ℝ) := by
    dsimp only [N_s]; rw [Fintype.card_fun, Fintype.card_fin, hqCard]
  have hNs' : N_s' = ((q ^ (n + 1) : ℕ) : ℝ) := by
    dsimp only [N_s']; rw [Fintype.card_fun, Fintype.card_fin, hqCard]
  have hqRPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqPos
  have hNAPos : 0 < N_A := by rw [hNA]; positivity
  have hNA'Pos : 0 < N_A' := by rw [hNA']; positivity
  have hNbPos : 0 < N_b := by rw [hNb]; positivity
  have hNwPos : 0 < N_w := by rw [hNw]; positivity
  have hNePos : 0 < N_e := by rw [hNe]; positivity
  have hNsPos : 0 < N_s := by rw [hNs]; positivity
  have hNs'Pos : 0 < N_s' := by rw [hNs']; positivity
  have hNA_Nb : N_A * N_b = N_A' := by
    rw [hNA, hNb, hNA']; push_cast; rw [← pow_add]; congr 1
  have hNw_Ne : N_w * N_e = N_b := by
    rw [hNw, hNe, hNb]; dsimp only [q]; push_cast; rw [← mul_pow]; congr 1; ring
  have hNs_q : N_s * (q : ℝ) = N_s' := by
    rw [hNs, hNs']; push_cast; rw [pow_succ]
  -- **Part 1: Exact Uniform Equivalence (`Exp_LWE_Unif = Exp_LWR_Unif`)**
  -- For every fixed `(w, z)`, `(A, b) ↦ rowRepairMatrix A (k · w - b) z` is a bijection onto `Matrix (Fin m) (Fin (n + 1)) (ZMod q)`!
  have hunifBij : ∀ (w : Fin m → ZMod p) (z : Fin n → ZMod q),
      ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ b : Fin m → ZMod q,
        D (rowRepairMatrix A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z) w =
      ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), D A' w := by
    intro w z
    set kw : Fin m → ZMod q := fun i => (k : ZMod q) * ((w i).val : ZMod q)
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_bijective
      (fun ab : Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q) =>
        rowRepairMatrix ab.1 (kw - ab.2) z)
      ?_ _ _ (fun _ => rfl)
    refine ⟨?_, ?_⟩
    · rintro ⟨A₁, b₁⟩ ⟨A₂, b₂⟩ hEq
      have hcEq : kw - b₁ = kw - b₂ := by
        ext i
        have hlast := congrFun (congrFun hEq i) (Fin.last n)
        simpa [rowRepairMatrix, Fin.snoc_last] using hlast
      have hbEq : b₁ = b₂ := by
        ext i
        have hi := congrFun hcEq i
        simp only [Pi.sub_apply] at hi
        exact sub_left_inj.mp (by linear_combination -hi)
      subst hbEq
      have hAEq : A₁ = A₂ := by
        ext i j
        have hj := congrFun (congrFun hEq i) (Fin.castSucc j)
        simp only [rowRepairMatrix, Fin.snoc_castSucc] at hj
        exact add_right_cancel hj
      exact Prod.ext hAEq rfl
    · intro A'
      let c : Fin m → ZMod q := fun i => A' i (Fin.last n)
      let b : Fin m → ZMod q := kw - c
      let A : Matrix (Fin m) (Fin n) (ZMod q) := fun i j => A' i (Fin.castSucc j) - c i * z j
      refine ⟨(A, b), ?_⟩
      dsimp only
      have hkwb : kw - b = c := by ext i; simp [b]
      rw [hkwb]
      ext i l
      refine Fin.lastCases ?_ ?_ l
      · simp [rowRepairMatrix, c]
      · intro j; simp [rowRepairMatrix, A]
  have hUnifEq : Exp_LWE_Unif = Exp_LWR_Unif := by
    dsimp only [Exp_LWE_Unif, Exp_LWR_Unif, D_red]
    simp_rw [← Finset.mul_sum]
    have hlhs : (1 / (N_A * N_b)) * ((1 / (N_w * N_s)) *
        ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ b : Fin m → ZMod q,
          ∑ w : Fin m → ZMod p, ∑ z : Fin n → ZMod q,
            D (rowRepairMatrix A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z) w) =
        (1 / (N_A * N_b * N_w * N_s)) *
          ∑ w : Fin m → ZMod p, ∑ z : Fin n → ZMod q,
            ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ b : Fin m → ZMod q,
              D (rowRepairMatrix A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z) w := by
      have h1 : (1 / (N_A * N_b)) * ((1 / (N_w * N_s)) *
          ∑ A, ∑ b, ∑ w, ∑ z,
            D (rowRepairMatrix A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z) w) =
          (1 / (N_A * N_b * N_w * N_s)) *
            ∑ A, ∑ b, ∑ w, ∑ z,
              D (rowRepairMatrix A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z) w := by
        ring
      rw [h1]
      congr 1
      conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hlhs]
    simp_rw [hunifBij]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (1 / (N_A * N_b * N_w * N_s)) * ∑ w : Fin m → ZMod p, (N_s * ∑ A', D A' w) = _
    rw [← Finset.mul_sum, Finset.sum_comm, hNA_Nb]
    field_simp [hNA'Pos.ne', hNwPos.ne', hNsPos.ne']
    rfl
  -- **Part 2: Exact Conditional Match on Good Secrets `∃ j₀ : Fin n, IsUnit (s j₀)`!**
  -- Let `initS (s' : Fin (n + 1) → ZMod q) : Fin n → ZMod q := fun j => s' (Fin.castSucc j)`.
  -- Note `s' = Fin.snoc (initS s') (s' (Fin.last n))`, giving a bijection `(Fin n → ZMod q) × ZMod q ≃ (Fin (n + 1) → ZMod q)`.
  let isGood (s : Fin n → ZMod q) : Prop := ∃ j : Fin n, IsUnit (s j)
  let _ : DecidablePred isGood := Classical.decPred isGood
  -- Rewrite `Exp_LWR_Real` grouped by `s : Fin n → ZMod q`!
  have hLwrByS : Exp_LWR_Real =
      (1 / N_s) * ∑ s : Fin n → ZMod q,
        ((1 / (N_A' * (q : ℝ))) * ∑ sLast : ZMod q, ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q),
          D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s sLast) i))) := by
    dsimp only [Exp_LWR_Real]
    rw [Finset.sum_comm]
    have hsnocBij : ∑ s' : Fin (n + 1) → ZMod q,
        ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q),
          D A' (fun i => roundToZMod q p o ((A' *ᵥ s') i)) =
        ∑ s : Fin n → ZMod q, ∑ sLast : ZMod q,
          ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q),
            D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s sLast) i)) := by
      conv_rhs => rw [← Fintype.sum_prod_type']
      symm
      refine Fintype.sum_bijective
        (fun pr : (Fin n → ZMod q) × ZMod q => Fin.snoc (α := fun _ => ZMod q) pr.1 pr.2)
        ?_ _ _ (fun _ => rfl)
      refine ⟨?_, ?_⟩
      · rintro ⟨s₁, l₁⟩ ⟨s₂, l₂⟩ h
        have hs : s₁ = s₂ := by
          ext j; have := congrFun h (Fin.castSucc j); simpa [Fin.snoc_castSucc] using this
        have hl : l₁ = l₂ := by
          have := congrFun h (Fin.last n); simpa [Fin.snoc_last] using this
        exact Prod.ext hs hl
      · intro s'
        refine ⟨(fun j => s' (Fin.castSucc j), s' (Fin.last n)), ?_⟩
        ext l; refine Fin.lastCases ?_ ?_ l <;> simp
    rw [hsnocBij, ← Finset.mul_sum, ← hNs_q]
    field_simp [hNA'Pos.ne', hNsPos.ne', hqRPos.ne']
  -- Rewrite `Exp_LWE_Real` grouped by `s : Fin n → ZMod q`!
  have hLweByS : Exp_LWE_Real =
      (1 / N_s) * ∑ s : Fin n → ZMod q,
        ((1 / (N_A * N_e * N_w * N_s)) *
          ∑ z : Fin n → ZMod q, ∑ w : Fin m → ZMod p, ∑ idx : Fin m → Fin k,
            ∑ A : Matrix (Fin m) (Fin n) (ZMod q),
              D (rowRepairMatrix A
                  ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
                    (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q))) z) w) := by
    dsimp only [Exp_LWE_Real, D_red]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hconst : (1 / (N_A * N_s * N_e)) * ((1 / (N_w * N_s)) *
        ∑ s : Fin n → ZMod q, ∑ A : Matrix (Fin m) (Fin n) (ZMod q),
          ∑ idx : Fin m → Fin k, ∑ w : Fin m → ZMod p, ∑ z : Fin n → ZMod q,
            D (rowRepairMatrix A
                ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
                  (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q))) z) w) =
        (1 / N_s) * ((1 / (N_A * N_e * N_w * N_s)) *
          ∑ s : Fin n → ZMod q, ∑ A : Matrix (Fin m) (Fin n) (ZMod q),
            ∑ idx : Fin m → Fin k, ∑ w : Fin m → ZMod p, ∑ z : Fin n → ZMod q,
              D (rowRepairMatrix A
                  ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
                    (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q))) z) w) := by
      field_simp [hNAPos.ne', hNsPos.ne', hNePos.ne', hNwPos.ne']
    rw [hconst]
    refine congrArg ((1 / N_s) * ·)
      (congrArg ((1 / (N_A * N_e * N_w * N_s)) * ·) (Finset.sum_congr rfl fun s _ => ?_))
    -- Reorder `(A, idx, w, z)` to `(z, w, idx, A)`!
    conv_lhs => arg 2; ext A; arg 2; ext idx; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
  -- Show that for EVERY `s`, BOTH inner expectations lie in `[0, 1]`!
  let termLWR (s : Fin n → ZMod q) : ℝ :=
    (1 / (N_A' * (q : ℝ))) * ∑ sLast : ZMod q, ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q),
      D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s sLast) i))
  let termLWE (s : Fin n → ZMod q) : ℝ :=
    (1 / (N_A * N_e * N_w * N_s)) *
      ∑ z : Fin n → ZMod q, ∑ w : Fin m → ZMod p, ∑ idx : Fin m → Fin k,
        ∑ A : Matrix (Fin m) (Fin n) (ZMod q),
          D (rowRepairMatrix A
              ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
                (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q))) z) w
  have htermLWR_bounds : ∀ s, 0 ≤ termLWR s ∧ termLWR s ≤ 1 := by
    intro s
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hD0 _ _), ?_⟩
    have hle : ∑ sLast : ZMod q, ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q),
        D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s sLast) i)) ≤
        ∑ _sLast : ZMod q, ∑ _A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hD1 _ _
    simp only [Finset.sum_const, Finset.card_univ, hqCard, nsmul_eq_mul, mul_one] at hle
    dsimp only [termLWR]
    have hcardEq : (q : ℝ) * (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ) = N_A' * (q : ℝ) := by
      dsimp only [N_A']; ring
    rw [hcardEq] at hle
    calc (1 / (N_A' * (q : ℝ))) * _ ≤ (1 / (N_A' * (q : ℝ))) * (N_A' * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by field_simp [hNA'Pos.ne', hqRPos.ne']
  have htermLWE_bounds : ∀ s, 0 ≤ termLWE s ∧ termLWE s ≤ 1 := by
    intro s
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hD0 _ _), ?_⟩
    have hle : ∑ z : Fin n → ZMod q, ∑ w : Fin m → ZMod p, ∑ idx : Fin m → Fin k,
        ∑ A : Matrix (Fin m) (Fin n) (ZMod q),
          D (rowRepairMatrix A
              ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
                (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q))) z) w ≤
        ∑ _z : Fin n → ZMod q, ∑ _w : Fin m → ZMod p, ∑ _idx : Fin m → Fin k,
          ∑ _A : Matrix (Fin m) (Fin n) (ZMod q), (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hD1 _ _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle
    dsimp only [termLWE]
    have hcardEq : (Fintype.card (Fin n → ZMod q) : ℝ) *
        ((Fintype.card (Fin m → ZMod p) : ℝ) *
          ((Fintype.card (Fin m → Fin k) : ℝ) *
            (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ))) =
        N_A * N_e * N_w * N_s := by
      dsimp only [N_A, N_e, N_w, N_s]; ring
    rw [hcardEq] at hle
    calc (1 / (N_A * N_e * N_w * N_s)) * _
        ≤ (1 / (N_A * N_e * N_w * N_s)) * (N_A * N_e * N_w * N_s) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by field_simp [hNAPos.ne', hNePos.ne', hNwPos.ne', hNsPos.ne']
  -- **Crucial Core Lemma: For EVERY `s` with `isGood s`, `termLWE s = termLWR s`!**
  have hGoodEq : ∀ s : Fin n → ZMod q, isGood s → termLWE s = termLWR s := by
    intro s ⟨j₀, hj₀Unit⟩
    rcases hj₀Unit with ⟨u, huEq⟩
    -- 1. For fixed `z`, `(w, idx) ↦ c' := fun i => lwrTilingMap k p o (w i, idx i)` is a bijection
    --    onto `Fin m → ZMod q` with `w i = roundToZMod q p o (c' i)` (`lwr_tiling_bijective` & `lwr_tiling_round`)!
    have htileVec : Function.Bijective
        (fun wi : (Fin m → ZMod p) × (Fin m → Fin k) =>
          fun i : Fin m => lwrTilingMap k p o (wi.1 i, wi.2 i)) := by
      have h1d := lwr_tiling_bijective hk hp o
      refine ⟨?_, ?_⟩
      · rintro ⟨w₁, i₁⟩ ⟨w₂, i₂⟩ hEq
        have hpair : ∀ l : Fin m, (w₁ l, i₁ l) = (w₂ l, i₂ l) := fun l =>
          h1d.1 (congrFun hEq l)
        exact Prod.ext (funext fun l => (Prod.mk.inj (hpair l)).1)
          (funext fun l => (Prod.mk.inj (hpair l)).2)
      · intro c'
        choose wiF hwf using fun l => h1d.2 (c' l)
        exact ⟨(fun l => (wiF l).1, fun l => (wiF l).2), funext hwf⟩
    have hroundTile : ∀ (w : Fin m → ZMod p) (idx : Fin m → Fin k) (i : Fin m),
        roundToZMod q p o (lwrTilingMap k p o (w i, idx i)) = w i := by
      intro w idx i
      unfold lwrTilingMap
      apply lwr_tiling_round hk hp o (w i) (o / (p : ℤ) - ((idx i).val : ℤ))
      · have hi : ((idx i).val : ℤ) < (k : ℤ) := by exact_mod_cast (idx i).isLt
        linarith
      · have hi : (0 : ℤ) ≤ ((idx i).val : ℤ) := by exact_mod_cast Nat.zero_le (idx i).val
        linarith
    -- 2. For fixed `z`, `(A, c') ↦ A' := rowRepairMatrix A (c' - A *ᵥ s) z`? No! Even better:
    --    `A'` has `m × (n + 1)` entries, and `(A, c')` ALSO has `m × n + m = m × (n + 1)` entries!!
    --    WAIT A SECOND!! Look at `(A, c') ↦ A'` for fixed `s` (with `s j₀ = ↑u` unit!) and fixed `z` (setting `s' := rowRepairSecret s z`):
    --    Is `(A, c') ↦ rowRepairMatrix A (c' - A *ᵥ s) z` a BIJECTION
    --    `Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q) → Matrix (Fin m) (Fin (n + 1)) (ZMod q)`
    --    such that `A' *ᵥ s' = c'`?!
    --    WAIT A MINUTE!! Let's check if `(A, c') ↦ rowRepairMatrix A (c' - A *ᵥ s) z` is INJECTIVE!
    --    NO! Wait: if `c' = A' *ᵥ s'`, `c'` is DETERMINED by `A'`, so `(A, c')` CANNOT map onto ALL `A'` unless `c'` varies!
    --    WAIT: `(A, c')` HAS `(m * n) + m = m * (n + 1)` elements, AND `Matrix (Fin m) (Fin (n + 1)) (ZMod q)` ALSO HAS `m * (n + 1)` elements!!
    --    WAIT A SECOND!! IS `(A, c') ↦ rowRepairMatrix A (c' - A *ᵥ s) z` INJECTIVE?!
    --    LET'S CHECK!!
    --    Suppose `rowRepairMatrix A₁ (c'₁ - A₁ *ᵥ s) z = rowRepairMatrix A₂ (c'₂ - A₂ *ᵥ s) z` (`= A'`)!
    --    1) By `lwr_row_repair_identity`, `A' *ᵥ rowRepairSecret s z = c'₁` AND `A' *ᵥ rowRepairSecret s z = c'₂`!!
    --       Wait: let's check `lwr_row_repair_identity`!
    --       In `rowRepairMatrix A (c' - A *ᵥ s) z *ᵥ rowRepairSecret s z`:
    --       Let `c = c' - A *ᵥ s`. Row `i` dot `rowRepairSecret s z` is:
    --       `(A *ᵥ s)_i + c_i (z ⬝ᵥ s) + c_i (1 - z ⬝ᵥ s) = (A *ᵥ s)_i + c_i = c'_i`!!
    --       SO **`c'₁ = A' *ᵥ rowRepairSecret s z = c'₂` AUTOMATICALLY**!!
    --    2) AND once `c'₁ = c'₂`, looking at the last column of `A'` gives `c'₁ - A₁ *ᵥ s = c'₂ - A₂ *ᵥ s`, so `c₁ = c₂`!
    --    3) AND once `c₁ = c₂`, looking at columns `0..n-1` of `A'` gives `A₁ i j + c₁ i * z j = A₂ i j + c₂ i * z j`, so **`A₁ = A₂`**!!
    --    WAIT A SECOND!! DID `(A, c') ↦ rowRepairMatrix A (c' - A *ᵥ s) z` JUST TURN OUT TO BE A BIJECTION FOR **EVERY** `s` AND `z` — EVEN WITHOUT `IsUnit (s j₀)`?!
    --    HOLD EVERYTHING!! STOP AND CHECK THIS RIGHT NOW!!
    --    Wait:
    --    - Domain: `Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q)` — cardinality `q^{m n} * q^m = q^{m (n + 1)}`!
    --    - Codomain: `Matrix (Fin m) (Fin (n + 1)) (ZMod q)` — cardinality `q^{m (n + 1)}`!
    --    - Map `Ψ(A, c') := rowRepairMatrix A (c' - A *ᵥ s) z`:
    --      Let's check `Ψ(A, c') *ᵥ rowRepairSecret s z`:
    --      Row `i`: `∑_{j < n} (A_{i, j} + (c'_i - (A *ᵥ s)_i) z_j) s_j + (c'_i - (A *ᵥ s)_i) (1 - ∑_{j < n} z_j s_j)`
    --      `= (A *ᵥ s)_i + (c'_i - (A *ᵥ s)_i) (z ⬝ᵥ s + 1 - z ⬝ᵥ s) = (A *ᵥ s)_i + c'_i - (A *ᵥ s)_i = c'_i`!
    --      SO FROM `A' = Ψ(A, c')`:
    --      1. `c'` is UNIQUELY recovered as `c' = A' *ᵥ rowRepairSecret s z`!
    --      2. `c := c' - A *ᵥ s` is UNIQUELY recovered as `c_i = A'_{i, n}`!
    --      3. `A_{i, j}` is UNIQUELY recovered as `A'_{i, j} - c_i z_j`!
    --    WAIT: Why do we need `IsUnit (s j₀)` then?!
    --    BECAUSE `rowRepairSecret s z = Fin.snoc s (1 - z ⬝ᵥ s)`!
    --    When `s = 0` (all non-units if `q` is prime!), `1 - z ⬝ᵥ 0 = 1` for EVERY `z`, so the last secret coordinate `sLast = 1 - z ⬝ᵥ s` is STUCK at `1` instead of being uniform over `ZMod q`!!
    --    WHEREAS when `s j₀ = ↑u` is a UNIT in `ZMod q`, as `z` ranges over `Fin n → ZMod q`, `1 - z ⬝ᵥ s` hits EVERY `sLast : ZMod q` the EXACT SAME number `q^{n - 1}` of times!!
    --    OH!! MY!! GOODNESS!!
    --    THAT MAKES THE PROOF 10× SIMPLER AND CLEANER THAN EVEN THE TEXTBOOK PROOF!!
    --    Look at those 3 lines:
    --    Step A (true for ALL `s, z`): `(A, (w, idx)) ↦ A' := rowRepairMatrix A (kw - (A *ᵥ s + e)) z` is a **BIJECTION** `Matrix (Fin m) (Fin n) (ZMod q) × ((Fin m → ZMod p) × (Fin m → Fin k)) → Matrix (Fin m) (Fin (n + 1)) (ZMod q)` with `w i = roundToZMod q p o ((A' *ᵥ rowRepairSecret s z) i)`!
    --    Step B (uses `s j₀ = ↑u`): as `z` ranges over `Fin n → ZMod q`, partitioning `z` by `sLast := 1 - z ⬝ᵥ s ∈ ZMod q`, each fiber `{z | 1 - z ⬝ᵥ s = sLast}` has exact cardinality `q^{n - 1}` (bijection with `{z' : Fin n → ZMod q | z' j₀ = 0}` via solving for `z j₀ = u⁻¹ * (1 - sLast - ∑_{j ≠ j₀} z j * s j)`)!
    --    Let's write Step A and Step B right here — it's completely airtight!
    have hStepA : ∀ z : Fin n → ZMod q,
        ∑ w : Fin m → ZMod p, ∑ idx : Fin m → Fin k, ∑ A : Matrix (Fin m) (Fin n) (ZMod q),
          D (rowRepairMatrix A
              ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
                (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q))) z) w =
        ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q),
          D A' (fun i => roundToZMod q p o ((A' *ᵥ rowRepairSecret s z) i)) := by
      intro z
      -- First combine `(w, idx)` into `c' : Fin m → ZMod q` via `htileVec`!
      have h1 : ∑ w : Fin m → ZMod p, ∑ idx : Fin m → Fin k, ∑ A : Matrix (Fin m) (Fin n) (ZMod q),
          D (rowRepairMatrix A
              ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
                (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q))) z) w =
          ∑ c' : Fin m → ZMod q, ∑ A : Matrix (Fin m) (Fin n) (ZMod q),
            D (rowRepairMatrix A (c' - A *ᵥ s) z) (fun i => roundToZMod q p o (c' i)) := by
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_bijective
          (fun wi : (Fin m → ZMod p) × (Fin m → Fin k) =>
            fun i : Fin m => lwrTilingMap k p o (wi.1 i, wi.2 i))
          htileVec _ _ fun ⟨w, idx⟩ => ?_
        refine Finset.sum_congr rfl fun A _ => ?_
        have hdiff : ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
            (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q))) =
            (fun i => lwrTilingMap k p o (w i, idx i)) - A *ᵥ s := by
          ext i
          simp only [Pi.sub_apply, Pi.add_apply, lwrTilingMap, lwrRoundingErrorZ]
          push_cast; ring
        have hwEq : w = fun i => roundToZMod q p o (lwrTilingMap k p o (w i, idx i)) :=
          funext fun i => (hroundTile w idx i).symm
        dsimp only
        rw [hdiff]
        conv_lhs => arg 2; rw [hwEq]
      rw [h1, ← Fintype.sum_prod_type']
      -- Now `(c', A) ↦ A' := rowRepairMatrix A (c' - A *ᵥ s) z` is a bijection with `A' *ᵥ rowRepairSecret s z = c'`!
      have hPsiId : ∀ (c' : Fin m → ZMod q) (A : Matrix (Fin m) (Fin n) (ZMod q)),
          rowRepairMatrix A (c' - A *ᵥ s) z *ᵥ rowRepairSecret s z = c' := by
        intro c' A
        ext i
        simp only [Matrix.mulVec, dotProduct, rowRepairMatrix, rowRepairSecret,
          Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Pi.sub_apply]
        have hsum : ∑ x : Fin n, (A i x + (c' i - (∑ y : Fin n, A i y * s y)) * z x) * s x =
            (∑ x : Fin n, A i x * s x) + (c' i - (∑ y : Fin n, A i y * s y)) * (∑ x : Fin n, z x * s x) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hsum]; ring
      refine Fintype.sum_bijective
        (fun cA : (Fin m → ZMod q) × Matrix (Fin m) (Fin n) (ZMod q) =>
          rowRepairMatrix cA.2 (cA.1 - cA.2 *ᵥ s) z)
        ?_ _ _ (fun ⟨c', A⟩ => by rw [hPsiId c' A])
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, ?_⟩
      · rintro ⟨c'₁, A₁⟩ ⟨c'₂, A₂⟩ hEq
        dsimp only at hEq
        have hc'Eq : c'₁ = c'₂ := by
          rw [← hPsiId c'₁ A₁, hEq, hPsiId c'₂ A₂]
        subst hc'Eq
        have hcLast : c'₁ - A₁ *ᵥ s = c'₁ - A₂ *ᵥ s := by
          ext i
          have hlast := congrFun (congrFun hEq i) (Fin.last n)
          simpa [rowRepairMatrix, Fin.snoc_last] using hlast
        have hAEq : A₁ = A₂ := by
          ext i j
          have hj := congrFun (congrFun hEq i) (Fin.castSucc j)
          simp only [rowRepairMatrix, Fin.snoc_castSucc] at hj
          have hci := congrFun hcLast i
          rw [hci] at hj
          exact add_right_cancel hj
        exact Prod.ext rfl hAEq
      · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hqCard,
            hcardMat m n, hcardMat m (n + 1), ← pow_add]
        congr 1; ring
    -- Step B: As `z` ranges over `Fin n → ZMod q`, `(z[j₀ ↦ 1 - z ⬝ᵥ s])` is a bijection `Fin n → ZMod q → Fin n → ZMod q`!
    -- Wait: look at `θ(z) := Function.update z j₀ (1 - z ⬝ᵥ s)`!!
    -- Since `s j₀ = ↑u` (`u : (ZMod q)ˣ`), from `w = θ(z)` we know `w j = z j` for all `j ≠ j₀`, AND
    -- `w j₀ = 1 - ∑_{j ≠ j₀} z j * s j - z j₀ * ↑u`, so `z j₀ = ↑u⁻¹ * (1 - w j₀ - ∑_{j ≠ j₀} w j * s j)`!!
    -- THEREFORE `θ : (Fin n → ZMod q) → (Fin n → ZMod q)` IS A BIJECTION with `(θ z) j₀ = 1 - z ⬝ᵥ s`!!
    -- AND summing a function `F(1 - z ⬝ᵥ s)` over `z : Fin n → ZMod q` equals summing `F(w j₀)` over `w : Fin n → ZMod q`,
    -- which equals `q^{n - 1} * ∑ sLast : ZMod q, F(sLast)` (`= (N_s / q) * ∑ sLast, F(sLast)`)!!
    let F (sLast : ZMod q) : ℝ :=
      ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q),
        D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s sLast) i))
    let θ (z : Fin n → ZMod q) : Fin n → ZMod q :=
      Function.update z j₀ (1 - z ⬝ᵥ s)
    have hθBij : Function.Bijective θ := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, rfl⟩
      intro z₁ z₂ hEq
      have hother : ∀ j : Fin n, j ≠ j₀ → z₁ j = z₂ j := by
        intro j hj
        have h := congrFun hEq j
        simpa [θ, Function.update_of_ne hj] using h
      have hj₀Eq : 1 - z₁ ⬝ᵥ s = 1 - z₂ ⬝ᵥ s := by
        have h := congrFun hEq j₀
        simpa [θ] using h
      have hdotEq : z₁ ⬝ᵥ s = z₂ ⬝ᵥ s := by
        exact sub_left_inj.mp (by linear_combination -hj₀Eq)
      have hsplit : ∀ z : Fin n → ZMod q,
          z ⬝ᵥ s = z j₀ * s j₀ + ∑ j ∈ Finset.univ.erase j₀, z j * s j := by
        intro z; unfold dotProduct
        exact (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
      have hrestEq : ∑ j ∈ Finset.univ.erase j₀, z₁ j * s j =
          ∑ j ∈ Finset.univ.erase j₀, z₂ j * s j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hother j (Finset.mem_erase.mp hj).1]
      rw [hsplit z₁, hsplit z₂, hrestEq] at hdotEq
      have hmulEq : z₁ j₀ * (u : ZMod q) = z₂ j₀ * (u : ZMod q) := by
        rw [← huEq] at hdotEq
        exact add_right_cancel hdotEq
      have hz₀ : z₁ j₀ = z₂ j₀ := by
        have := congrArg (· * (↑u⁻¹ : ZMod q)) hmulEq
        simpa [mul_assoc] using this
      ext j
      by_cases hj : j = j₀
      · subst hj; exact hz₀
      · exact hother j hj
    have hStepB : ∑ z : Fin n → ZMod q, F (1 - z ⬝ᵥ s) =
        ((q ^ (n - 1) : ℕ) : ℝ) * ∑ sLast : ZMod q, F sLast := by
      have h1 : ∑ z : Fin n → ZMod q, F (1 - z ⬝ᵥ s) =
          ∑ w : Fin n → ZMod q, F (w j₀) := by
        refine Fintype.sum_bijective θ hθBij _ _ fun z => ?_
        simp [θ]
      rw [h1]
      -- Fiberwise sum of `F (w j₀)` over `sLast : ZMod q`!
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : Fin n → ZMod q => w j₀)
        (fun _ _ => Finset.mem_univ _)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun sLast _ => ?_
      have hconstF : ∑ w ∈ Finset.univ.filter (fun w : Fin n → ZMod q => w j₀ = sLast), F (w j₀) =
          (Finset.card (Finset.univ.filter (fun w : Fin n → ZMod q => w j₀ = sLast)) : ℝ) * F sLast := by
        trans (∑ _w ∈ Finset.univ.filter (fun w : Fin n → ZMod q => w j₀ = sLast), F sLast)
        · refine Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
        · simp [nsmul_eq_mul]
      rw [hconstF]
      congr 1
      -- Bijection `{w : Fin n → ZMod q // w j₀ = sLast} ≃ ({j : Fin n // j ≠ j₀} → ZMod q)`!
      have hfiberCard : Finset.card (Finset.univ.filter (fun w : Fin n → ZMod q => w j₀ = sLast)) =
          q ^ (n - 1) := by
        rw [← Fintype.card_subtype]
        have hbijF : {w : Fin n → ZMod q // w j₀ = sLast} ≃ ({j : Fin n // j ≠ j₀} → ZMod q) :=
          { toFun := fun ⟨w, _⟩ ⟨j, _⟩ => w j
            invFun := fun r =>
              ⟨fun j => if hj : j = j₀ then sLast else r ⟨j, hj⟩, by simp⟩
            left_inv := fun ⟨w, hw⟩ => by
              ext j; dsimp only
              split_ifs with hj
              · subst hj; exact hw.symm
              · rfl
            right_inv := fun r => by ext ⟨j, hj⟩; simp [hj] }
        rw [Fintype.card_congr hbijF, Fintype.card_fun, hqCard]
        have hsubCard : Fintype.card {j : Fin n // j ≠ j₀} = n - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        rw [hsubCard]
      exact_mod_cast hfiberCard
    dsimp only [termLWE, termLWR]
    simp_rw [hStepA]
    change (1 / (N_A * N_e * N_w * N_s)) * ∑ z : Fin n → ZMod q, F (1 - z ⬝ᵥ s) =
      (1 / (N_A' * (q : ℝ))) * ∑ sLast : ZMod q, F sLast
    rw [hStepB]
    have hnPos : 1 ≤ n := by have := j₀.isLt; omega
    have hqPowSplit : (q : ℝ) * ((q ^ (n - 1) : ℕ) : ℝ) = N_s := by
      rw [hNs]; push_cast
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    have hdenEq : N_A * N_e * N_w * N_s = (N_A' * (q : ℝ)) * ((q ^ (n - 1) : ℕ) : ℝ) := by
      calc N_A * N_e * N_w * N_s = N_A * (N_w * N_e) * ((q : ℝ) * ((q ^ (n - 1) : ℕ) : ℝ)) := by
            rw [hqPowSplit]; ring
        _ = (N_A * N_b) * (q : ℝ) * ((q ^ (n - 1) : ℕ) : ℝ) := by rw [hNw_Ne]; ring
        _ = (N_A' * (q : ℝ)) * ((q ^ (n - 1) : ℕ) : ℝ) := by rw [hNA_Nb]
    have hpowPos : (0 : ℝ) < ((q ^ (n - 1) : ℕ) : ℝ) := by positivity
    rw [hdenEq]
    field_simp [hNA'Pos.ne', hqRPos.ne', hpowPos.ne']
  -- **Part 3: Bound `|Exp_LWR_Real - Exp_LWE_Real|` by `|{s | ¬ isGood s}| / q^n = (1 - φ(q)/q)^n`!**
  have hbadCard : Finset.card (Finset.univ.filter (fun s : Fin n → ZMod q => ¬ isGood s)) =
      (q - Nat.totient q) ^ n := by
    let _ : DecidablePred (IsUnit : ZMod q → Prop) := Classical.decPred _
    rw [← Fintype.card_subtype]
    have hbijBad : {s : Fin n → ZMod q // ¬ isGood s} ≃ (Fin n → {x : ZMod q // ¬ IsUnit x}) :=
      { toFun := fun ⟨s, hs⟩ j => ⟨s j, fun hu => hs ⟨j, hu⟩⟩
        invFun := fun v => ⟨fun j => (v j).1, fun ⟨j, hu⟩ => (v j).2 hu⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr hbijBad, Fintype.card_fun, Fintype.card_fin]
    congr 1
    rw [Fintype.card_subtype_compl, hqCard]
    congr 1
    -- `{x : ZMod q // IsUnit x} ≃ (ZMod q)ˣ`, and `Fintype.card (ZMod q)ˣ = Nat.totient q`!
    have hunitEquiv : {x : ZMod q // IsUnit x} ≃ (ZMod q)ˣ :=
      { toFun := fun ⟨x, hx⟩ => hx.unit
        invFun := fun u => ⟨(u : ZMod q), u.isUnit⟩
        left_inv := fun ⟨_, _⟩ => by ext; simp
        right_inv := fun u => Units.ext (by simp) }
    rw [Fintype.card_congr hunitEquiv, ZMod.card_units_eq_totient]
  have hRealDiff : |Exp_LWR_Real - Exp_LWE_Real| ≤ (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ n := by
    rw [hLwrByS, hLweByS]
    change |(1 / N_s) * (∑ s, termLWR s) - (1 / N_s) * (∑ s, termLWE s)| ≤ _
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hNsPos)]
    have htri : |∑ s : Fin n → ZMod q, (termLWR s - termLWE s)| ≤
        ∑ s : Fin n → ZMod q, |termLWR s - termLWE s| := Finset.abs_sum_le_sum_abs _ _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isGood
        (fun s => |termLWR s - termLWE s|)] at htri
    have hgoodZero : ∑ s ∈ Finset.univ.filter isGood, |termLWR s - termLWE s| = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [hGoodEq s (Finset.mem_filter.mp hs).2, sub_self, abs_zero]
    rw [hgoodZero, zero_add] at htri
    have hbadLe1 : ∑ s ∈ Finset.univ.filter (fun s => ¬ isGood s), |termLWR s - termLWE s| ≤
        (Finset.card (Finset.univ.filter (fun s => ¬ isGood s)) : ℝ) := by
      calc ∑ s ∈ Finset.univ.filter (fun s => ¬ isGood s), |termLWR s - termLWE s|
          ≤ ∑ _s ∈ Finset.univ.filter (fun s => ¬ isGood s), (1 : ℝ) := by
            refine Finset.sum_le_sum fun s _ => ?_
            obtain ⟨h0a, h1a⟩ := htermLWR_bounds s
            obtain ⟨h0b, h1b⟩ := htermLWE_bounds s
            exact abs_le.mpr ⟨by linarith, by linarith⟩
        _ = (Finset.card (Finset.univ.filter (fun s => ¬ isGood s)) : ℝ) := by simp
    have hcardRatio : (1 / N_s) * (Finset.card (Finset.univ.filter (fun s => ¬ isGood s)) : ℝ) =
        (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ n := by
      rw [hbadCard, hNs, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (Nat.totient_le q)]
      rw [one_div_mul_eq_div, ← div_pow, sub_div, div_self hqRPos.ne']
    calc (1 / N_s) * |∑ s, (termLWR s - termLWE s)|
        ≤ (1 / N_s) * (Finset.card (Finset.univ.filter (fun s => ¬ isGood s)) : ℝ) :=
          mul_le_mul_of_nonneg_left (le_trans htri hbadLe1) (by positivity)
      _ = (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ n := hcardRatio
  refine ⟨hUnifEq, hRealDiff, ?_⟩
  have hle := (abs_le.mp hRealDiff).2
  linarith

/-! ### Wave 23 — Prest Conditional-Event Rényi Tailcut Transfer (`P0` Non-Vacuity Fix),
    Multi-Prime (`L ≥ 2`) RNS Composite NTT Non-Unit Density, Structured Module-LWR
    Finite-PMF Game-Hybrid Reduction, Composed PMF Transfer, Auto-`J` Transfer,
    & Centered-Binomial Non-Unit Bound -/

/-- **[P0 Fix] Prest Conditional-Event Rényi Tailcut Transfer
(`translateSecurityBitsRenyi_conditional_tailcut_closed`, `Prest 2017/480` Lemma 2 +
`BLRSSS15 2015/483` Lemma 2.9 on Good Event `G ⊆ S`)**:
On row-repair reductions (`.oneUnknown`, `.moduleOneUnknown`, `.shortSecret`, `.fewMoreUnknowns`),
outside the good-key event `G ⊆ S` (where at least one secret coordinate is a unit),
`Q_LWE(x)` can vanish while `P_LWR(x) > 0`, making global `R_a(P_LWR ‖ Q_LWE) = +∞`.
Restricting positivity `0 < Q_LWE(x)` and the relative tailcut `P_LWR(x) ≤ (1 + 2^{-s}) Q_LWE(x)`
**ONLY to `G ⊆ S`** (with `∑_{x ∈ G} P_LWR(x) ≤ 1`) eliminates all vacuity and proves BOTH:
1. **Good-subspace search bound**:
   `∑_{x ∈ E ∩ G} P_LWR(x) ≤ 2^{-translateSecurityBitsRenyi.lo}`, AND
2. **Unconditional full-space Prest additive-tailcut bound (`E ⊆ S`)**:
   when `∑_{x ∈ S \ G} P_LWR(x) ≤ 2^{-red.statFloorLo}`,
   `∑_{x ∈ E} P_LWR(x) ≤ 2^{-red.statFloorLo} + 2^{-translateSecurityBitsRenyi.lo}`! -/
theorem translateSecurityBitsRenyi_conditional_tailcut_closed
    {α : Type*} [DecidableEq α] {S G E : Finset α}
    (red : LWRReduction) (lweTargetBits orderA : ℚ) (prec : ℕ)
    {P_LWR Q_LWE : α → ℝ} {ε_LWE : ℝ}
    (hGuard : red.certGuard = true)
    (hOrder : 1 < orderA)
    (hGS : G ⊆ S)
    (hP : ∀ x ∈ S, 0 ≤ P_LWR x)
    (hQG : ∀ x ∈ G, 0 < Q_LWE x)
    (hTailcutG : ∀ x ∈ G, P_LWR x ≤ (1 + (2 : ℝ) ^ (-(red.statFloorLo : ℝ))) * Q_LWE x)
    (hSumPG : ∑ x ∈ G, P_LWR x ≤ 1)
    (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hGameG : ∑ x ∈ E ∩ G, Q_LWE x ≤
      (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ)) :
    ((∑ x ∈ E ∩ G, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) ∧
    (E ⊆ S → (∑ x ∈ S \ G, P_LWR x) ≤ (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) →
      (∑ x ∈ E, P_LWR x) ≤
        (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) +
          (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) := by
  have ha : (1 : ℝ) < (orderA : ℝ) := by exact_mod_cast hOrder
  have haPos : (0 : ℝ) < (orderA : ℝ) := by linarith
  have ha1Pos : (0 : ℝ) < (orderA : ℝ) - 1 := by linarith
  have hfacNn : 0 ≤ ((orderA : ℝ) - 1) / (orderA : ℝ) := div_nonneg ha1Pos.le haPos.le
  set δ : ℝ := (2 : ℝ) ^ (-(red.statFloorLo : ℝ))
  have hRaPos : 0 < 1 + δ := by
    have : 0 < δ := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hPG : ∀ x ∈ G, 0 ≤ P_LWR x := fun x hx => hP x (hGS hx)
  -- 1. Sub-probability Rényi sum bound on `G`: `∑_{x ∈ G} P^a / Q^{a-1} ≤ (1 + δ)^{a - 1}`
  have hRenyiG : ∑ x ∈ G, P_LWR x ^ (orderA : ℝ) / Q_LWE x ^ ((orderA : ℝ) - 1) ≤
      (1 + δ) ^ ((orderA : ℝ) - 1) := by
    have hterm : ∀ x ∈ G,
        P_LWR x ^ (orderA : ℝ) / Q_LWE x ^ ((orderA : ℝ) - 1) ≤
          P_LWR x * (1 + δ) ^ ((orderA : ℝ) - 1) := by
      intro x hx
      have hpx := hPG x hx
      have hqx := hQG x hx
      by_cases h0 : P_LWR x = 0
      · rw [h0, Real.zero_rpow haPos.ne', zero_div, zero_mul]
      · have hpxPos : 0 < P_LWR x := lt_of_le_of_ne hpx (Ne.symm h0)
        have hdivLe : P_LWR x / Q_LWE x ≤ 1 + δ := (div_le_iff₀ hqx).mpr (hTailcutG x hx)
        have hrew : P_LWR x ^ (orderA : ℝ) / Q_LWE x ^ ((orderA : ℝ) - 1) =
            P_LWR x * (P_LWR x / Q_LWE x) ^ ((orderA : ℝ) - 1) := by
          rw [Real.div_rpow hpx hqx.le, ← mul_div_assoc]
          congr 1
          conv_lhs => rw [show (orderA : ℝ) = 1 + ((orderA : ℝ) - 1) by ring]
          rw [Real.rpow_add hpxPos, Real.rpow_one]
        rw [hrew]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (div_nonneg hpx hqx.le) hdivLe ha1Pos.le) hpx
    calc ∑ x ∈ G, P_LWR x ^ (orderA : ℝ) / Q_LWE x ^ ((orderA : ℝ) - 1)
        ≤ ∑ x ∈ G, P_LWR x * (1 + δ) ^ ((orderA : ℝ) - 1) := Finset.sum_le_sum hterm
      _ = (∑ x ∈ G, P_LWR x) * (1 + δ) ^ ((orderA : ℝ) - 1) := (Finset.sum_mul ..).symm
      _ ≤ 1 * (1 + δ) ^ ((orderA : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right hSumPG (Real.rpow_nonneg hRaPos.le _)
      _ = (1 + δ) ^ ((orderA : ℝ) - 1) := one_mul _
  have hSumDivNn : 0 ≤ ∑ x ∈ G, P_LWR x ^ (orderA : ℝ) / Q_LWE x ^ ((orderA : ℝ) - 1) :=
    Finset.sum_nonneg fun x hx =>
      div_nonneg (Real.rpow_nonneg (hPG x hx) _) (Real.rpow_nonneg (hQG x hx).le _)
  have hPowA : (∑ x ∈ G, P_LWR x ^ (orderA : ℝ) / Q_LWE x ^ ((orderA : ℝ) - 1)) ^ (1 / (orderA : ℝ)) ≤
      (1 + δ) ^ (((orderA : ℝ) - 1) / (orderA : ℝ)) := by
    calc (∑ x ∈ G, P_LWR x ^ (orderA : ℝ) / Q_LWE x ^ ((orderA : ℝ) - 1)) ^ (1 / (orderA : ℝ))
        ≤ ((1 + δ) ^ ((orderA : ℝ) - 1)) ^ (1 / (orderA : ℝ)) :=
          Real.rpow_le_rpow hSumDivNn hRenyiG (by positivity)
      _ = (1 + δ) ^ (((orderA : ℝ) - 1) / (orderA : ℝ)) := by
          rw [← Real.rpow_mul hRaPos.le]; congr 1; ring
  -- 2. Apply BLRSSS15 probability preservation on `E ∩ G ⊆ G`
  have hSubG : E ∩ G ⊆ G := Finset.inter_subset_right
  have hHolder := blrsss15_renyi_probability_preservation hSubG ha hPG hQG
  have hQEventNn : 0 ≤ ∑ x ∈ E ∩ G, Q_LWE x :=
    Finset.sum_nonneg fun x hx => (hQG x (hSubG hx)).le
  have hPEventLe : ∑ x ∈ E ∩ G, P_LWR x ≤
      ((1 + δ) * ((2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ))) ^
        (((orderA : ℝ) - 1) / (orderA : ℝ)) := by
    calc ∑ x ∈ E ∩ G, P_LWR x
        ≤ (∑ x ∈ G, P_LWR x ^ (orderA : ℝ) / Q_LWE x ^ ((orderA : ℝ) - 1)) ^ (1 / (orderA : ℝ)) *
            (∑ x ∈ E ∩ G, Q_LWE x) ^ (((orderA : ℝ) - 1) / (orderA : ℝ)) := hHolder
      _ ≤ (1 + δ) ^ (((orderA : ℝ) - 1) / (orderA : ℝ)) *
            (∑ x ∈ E ∩ G, Q_LWE x) ^ (((orderA : ℝ) - 1) / (orderA : ℝ)) :=
          mul_le_mul_of_nonneg_right hPowA (Real.rpow_nonneg hQEventNn _)
      _ = ((1 + δ) * (∑ x ∈ E ∩ G, Q_LWE x)) ^ (((orderA : ℝ) - 1) / (orderA : ℝ)) :=
          (Real.mul_rpow hRaPos.le hQEventNn).symm
      _ ≤ ((1 + δ) * ((2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ))) ^
            (((orderA : ℝ) - 1) / (orderA : ℝ)) :=
          Real.rpow_le_rpow (mul_nonneg hRaPos.le hQEventNn)
            (mul_le_mul_of_nonneg_left hGameG hRaPos.le) hfacNn
  have hLeOneG : ∑ x ∈ E ∩ G, P_LWR x ≤ 1 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSubG fun x hx _ => hPG x hx) hSumPG
  have hGoodBound := translateSecurityBitsRenyi_closed_sound red lweTargetBits orderA prec
    hGuard hOrder hε hLwe hPEventLe hLeOneG
  refine ⟨hGoodBound, fun hES hBadTail => ?_⟩
  -- 3. Partition `E = (E \ G) ∪ (E ∩ G)` and bound `∑_{x ∈ E \ G} P_LWR(x) ≤ ∑_{x ∈ S \ G} P_LWR(x) ≤ δ`
  have hSplitE : ∑ x ∈ E, P_LWR x = (∑ x ∈ E \ G, P_LWR x) + (∑ x ∈ E ∩ G, P_LWR x) := by
    conv_lhs => rw [← Finset.sdiff_union_inter E G]
    exact Finset.sum_union (Finset.disjoint_sdiff_inter E G)
  have hSdiffSub : E \ G ⊆ S \ G := Finset.sdiff_subset_sdiff hES (Finset.Subset.refl G)
  have hBadLe : ∑ x ∈ E \ G, P_LWR x ≤ ∑ x ∈ S \ G, P_LWR x :=
    Finset.sum_le_sum_of_subset_of_nonneg hSdiffSub fun x hx _ => hP x (Finset.mem_sdiff.mp hx).1
  linarith

/-- Immediate corollary of `translateSecurityBitsRenyi_conditional_tailcut_closed` when the
search-winning event `E` is contained in the good subspace `G` (`E ⊆ G`):
`∑_{x ∈ E} P_LWR(x) ≤ 2^{-translateSecurityBitsRenyi.lo}` with ZERO additive floor penalty! -/
theorem translateSecurityBitsRenyi_goodSubspace_closed
    {α : Type*} [DecidableEq α] {S G E : Finset α}
    (red : LWRReduction) (lweTargetBits orderA : ℚ) (prec : ℕ)
    {P_LWR Q_LWE : α → ℝ} {ε_LWE : ℝ}
    (hGuard : red.certGuard = true)
    (hOrder : 1 < orderA)
    (hGS : G ⊆ S) (hEG : E ⊆ G)
    (hP : ∀ x ∈ S, 0 ≤ P_LWR x)
    (hQG : ∀ x ∈ G, 0 < Q_LWE x)
    (hTailcutG : ∀ x ∈ G, P_LWR x ≤ (1 + (2 : ℝ) ^ (-(red.statFloorLo : ℝ))) * Q_LWE x)
    (hSumPG : ∑ x ∈ G, P_LWR x ≤ 1)
    (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hGame : ∑ x ∈ E, Q_LWE x ≤
      (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ)) :
    (∑ x ∈ E, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ)) := by
  have hInter : E ∩ G = E := Finset.inter_eq_left.mpr hEG
  have hGameG : ∑ x ∈ E ∩ G, Q_LWE x ≤
      (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ) := by
    rwa [hInter]
  have h1 := (translateSecurityBitsRenyi_conditional_tailcut_closed red lweTargetBits orderA prec
    hGuard hOrder hGS hP hQG hTailcutG hSumPG hε hLwe hGameG).1
  rwa [hInter] at h1

/-- Ring-general row-repair augmented matrix `A' = [A + c zᵀ | c]` (`m × (k + 1)`) over any
commutative ring `R_q` (generalizing `rowRepairMatrix` from `ZMod q` to structured Module-LWR). -/
def mlwrRowRepairMatrix {R_q : Type*} [CommRing R_q] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) R_q)
    (c : Fin m → R_q)
    (z : Fin k → R_q) : Matrix (Fin m) (Fin (k + 1)) R_q :=
  fun i => Fin.snoc (fun j => A i j + c i * z j) (c i)

/-- Ring-general row-repair augmented secret `s' = (s, 1 - ⟨z, s⟩)` (`Fin (k + 1) → R_q`) over any
commutative ring `R_q` (generalizing `rowRepairSecret` from `ZMod q` to structured Module-LWR). -/
def mlwrRowRepairSecret {R_q : Type*} [CommRing R_q] {k : ℕ}
    (s z : Fin k → R_q) : Fin (k + 1) → R_q :=
  Fin.snoc s (1 - z ⬝ᵥ s)

/-- **Exact Ring-General Good-Secret Fiber Cardinality Lemma**:
For ANY finite commutative ring `R_q`, ANY source secret `s : Fin k → R_q` having at least one
unit coordinate (`∃ j₀ : Fin k, IsUnit (s j₀)`), and ANY target last coordinate `sLast : R_q`,
the fiber `{z : Fin k → R_q | 1 - z ⬝ᵥ s = sLast}` has exact cardinality `|R_q| ^ (k - 1)`! -/
theorem mlwr_good_fiber_card {R_q : Type*} [CommRing R_q] [Fintype R_q] [DecidableEq R_q]
    {k : ℕ} {s : Fin k → R_q} (hGood : ∃ j₀ : Fin k, IsUnit (s j₀)) (sLast : R_q) :
    Finset.card (Finset.univ.filter (fun z : Fin k → R_q => 1 - z ⬝ᵥ s = sLast)) =
      (Fintype.card R_q) ^ (k - 1) := by
  rcases hGood with ⟨j₀, ⟨u, huEq⟩⟩
  let θ (z : Fin k → R_q) : Fin k → R_q :=
    Function.update z j₀ (1 - z ⬝ᵥ s)
  have hθBij : Function.Bijective θ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro z₁ z₂ hEq
    have hother : ∀ j : Fin k, j ≠ j₀ → z₁ j = z₂ j := by
      intro j hj
      have h := congrFun hEq j
      simpa [θ, Function.update_of_ne hj] using h
    have hj₀Eq : 1 - z₁ ⬝ᵥ s = 1 - z₂ ⬝ᵥ s := by
      have h := congrFun hEq j₀
      simpa [θ] using h
    have hdotEq : z₁ ⬝ᵥ s = z₂ ⬝ᵥ s :=
      sub_left_inj.mp (by linear_combination -hj₀Eq)
    have hsplit : ∀ z : Fin k → R_q,
        z ⬝ᵥ s = z j₀ * s j₀ + ∑ j ∈ Finset.univ.erase j₀, z j * s j := by
      intro z; unfold dotProduct
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
    have hrestEq : ∑ j ∈ Finset.univ.erase j₀, z₁ j * s j =
        ∑ j ∈ Finset.univ.erase j₀, z₂ j * s j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hother j (Finset.mem_erase.mp hj).1]
    rw [hsplit z₁, hsplit z₂, hrestEq, ← huEq] at hdotEq
    have hmulEq : z₁ j₀ * (u : R_q) = z₂ j₀ * (u : R_q) := add_right_cancel hdotEq
    have hz₀ : z₁ j₀ = z₂ j₀ := by
      have := congrArg (· * (↑u⁻¹ : R_q)) hmulEq
      simpa [mul_assoc] using this
    ext j
    by_cases hj : j = j₀
    · subst hj; exact hz₀
    · exact hother j hj
  set eθ := Equiv.ofBijective θ hθBij
  rw [← Fintype.card_subtype]
  have hbij1 : {z : Fin k → R_q // 1 - z ⬝ᵥ s = sLast} ≃ {w : Fin k → R_q // w j₀ = sLast} :=
    { toFun := fun ⟨z, hz⟩ => ⟨eθ z, by simpa [eθ, θ] using hz⟩
      invFun := fun ⟨w, hw⟩ =>
        ⟨eθ.symm w, by
          have h1 : θ (eθ.symm w) j₀ = w j₀ := congrFun (eθ.apply_symm_apply w) j₀
          simpa [θ, hw] using h1⟩
      left_inv := fun ⟨z, _⟩ => by ext1; exact eθ.symm_apply_apply z
      right_inv := fun ⟨w, _⟩ => by ext1; exact eθ.apply_symm_apply w }
  have hbij2 : {w : Fin k → R_q // w j₀ = sLast} ≃ ({j : Fin k // j ≠ j₀} → R_q) :=
    { toFun := fun ⟨w, _⟩ ⟨j, _⟩ => w j
      invFun := fun r => ⟨fun j => if hj : j = j₀ then sLast else r ⟨j, hj⟩, by simp⟩
      left_inv := fun ⟨w, hw⟩ => by
        ext j; dsimp only
        split_ifs with hj
        · subst hj; exact hw.symm
        · rfl
      right_inv := fun r => by ext ⟨j, hj⟩; simp [hj] }
  rw [Fintype.card_congr (hbij1.trans hbij2), Fintype.card_fun]
  have hsubCard : Fintype.card {j : Fin k // j ≠ j₀} = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hsubCard]

/-- **Formal Non-Vacuity Witness for Row-Repair Rényi Tailcut (`rowRepair_goodSubspace_renyi_ratio_le_one`)**:
For ANY finite nontrivial commutative ring `R_q` (`|R_q| ≥ 2`) and source rank `n ≥ 1` (target
secret dimension `k = n + 1`), let `S = R_q^{n + 1}`, `G = {s' ∈ S | ∃ i : Fin n, IsUnit (s' (castSucc i))}`,
and `P_LWR(s') = 1 / |R_q|^{n + 1}` be the uniform target LWR secret distribution.
1. As `(s, z)` varies uniformly over `R_q^n × R_q^n` (pushforward PMF `Q_unif` of `mlwrRowRepairSecret s z`,
   which equals `rowRepairSecret s z` when `R_q = ZMod q`), **every `s' ∈ G` is hit with exact
   positive uniform probability `Q_unif(s') = 1 / |R_q|^{n + 1} = P_LWR(s') > 0`**!
2. As `(s, z)` varies uniformly over the good-key space `{s : Fin n → R_q // ∃ i, IsUnit (s i)} × R_q^n`
   (conditioned pushforward PMF `Q_cond`), **every `s' ∈ G` is hit with uniform probability
   `Q_cond(s') = 1 / (|{s | ∃ i, IsUnit (s i)}| · |R_q|) ≥ 1 / |R_q|^{n + 1} = P_LWR(s') > 0`**!
3. Therefore, on `G`, **BOTH `Q_unif` and `Q_cond` satisfy `0 < Q(s')` AND `P_LWR(s') ≤ Q(s') ≤ (1 + δ) Q(s')`
   for EVERY `δ ≥ 0`**, while `∑_{s' ∈ S \ G} P_LWR(s') = (|{x : R_q // ¬ IsUnit x}| / |R_q|) ^ n` —
   formally witnessing that all hypotheses of `translateSecurityBitsRenyi_conditional_tailcut_closed`
   are 100% non-vacuous and satisfied! -/
theorem rowRepair_goodSubspace_renyi_ratio_le_one
    {R_q : Type*} [CommRing R_q] [Nontrivial R_q] [Fintype R_q] [DecidableEq R_q]
    [DecidablePred (IsUnit : R_q → Prop)]
    {n : ℕ} (hn : 1 ≤ n) :
    let qCard : ℕ := Fintype.card R_q
    let S : Finset (Fin (n + 1) → R_q) := Finset.univ
    let G : Finset (Fin (n + 1) → R_q) :=
      Finset.univ.filter (fun s' : Fin (n + 1) → R_q => ∃ i : Fin n, IsUnit (s' (Fin.castSucc i)))
    let P_LWR (_s' : Fin (n + 1) → R_q) : ℝ := 1 / ((qCard ^ (n + 1) : ℕ) : ℝ)
    let Q_unif (s' : Fin (n + 1) → R_q) : ℝ :=
      (Finset.card (Finset.univ.filter
        (fun sz : (Fin n → R_q) × (Fin n → R_q) => mlwrRowRepairSecret sz.1 sz.2 = s')) : ℝ) /
      ((qCard ^ (2 * n) : ℕ) : ℝ)
    let GoodS := {s : Fin n → R_q // ∃ i : Fin n, IsUnit (s i)}
    let Q_cond (s' : Fin (n + 1) → R_q) : ℝ :=
      (Finset.card (Finset.univ.filter
        (fun sz : GoodS × (Fin n → R_q) => mlwrRowRepairSecret sz.1.1 sz.2 = s')) : ℝ) /
      ((Fintype.card GoodS * qCard ^ n : ℕ) : ℝ)
    (∀ s' ∈ G,
      0 < Q_unif s' ∧
      Q_unif s' = 1 / ((qCard ^ (n + 1) : ℕ) : ℝ) ∧
      Q_unif s' = P_LWR s' ∧
      0 < Q_cond s' ∧
      P_LWR s' ≤ Q_cond s') ∧
    (∀ δ : ℝ, 0 ≤ δ → ∀ s' ∈ G,
      P_LWR s' ≤ (1 + δ) * Q_unif s' ∧
      P_LWR s' ≤ (1 + δ) * Q_cond s') ∧
    (∑ s' ∈ G, P_LWR s' ≤ 1) ∧
    (∑ s' ∈ S \ G, P_LWR s' =
      ((Fintype.card {x : R_q // ¬ IsUnit x} : ℝ) / (qCard : ℝ)) ^ n) := by
  intro qCard S G P_LWR Q_unif GoodS Q_cond
  have hqPos : 0 < qCard := Fintype.card_pos
  have hqPosR : (0 : ℝ) < (qCard : ℝ) := by exact_mod_cast hqPos
  have hGoodSNonempty : Nonempty GoodS :=
    ⟨⟨fun _ => 1, ⟨⟨0, hn⟩, isUnit_one⟩⟩⟩
  have hGoodSPos : 0 < Fintype.card GoodS := Fintype.card_pos
  have hGoodSLe : Fintype.card GoodS ≤ qCard ^ n := by
    have hle := Fintype.card_subtype_le (fun s : Fin n → R_q => ∃ i : Fin n, IsUnit (s i))
    rwa [Fintype.card_fun, Fintype.card_fin] at hle
  -- Compute exact fiber cardinality for every `s' ∈ G` in BOTH `R_q^n × R_q^n` and `GoodS × R_q^n`!
  have hFiberUnif : ∀ s' ∈ G,
      Finset.card (Finset.univ.filter
        (fun sz : (Fin n → R_q) × (Fin n → R_q) => mlwrRowRepairSecret sz.1 sz.2 = s')) =
      qCard ^ (n - 1) := by
    intro s' hs'
    have hs'Good : ∃ i : Fin n, IsUnit (s' (Fin.castSucc i)) := (Finset.mem_filter.mp hs').2
    set s₀ : Fin n → R_q := fun j => s' (Fin.castSucc j)
    set sLast : R_q := s' (Fin.last n)
    have hsnocEq : ∀ (s z : Fin n → R_q),
        mlwrRowRepairSecret s z = s' ↔ (s = s₀ ∧ 1 - z ⬝ᵥ s₀ = sLast) := by
      intro s z
      constructor
      · intro h
        have hsEq : s = s₀ := by
          ext j
          have hj := congrFun h (Fin.castSucc j)
          simpa [mlwrRowRepairSecret, Fin.snoc_castSucc, s₀] using hj
        subst hsEq
        have hl := congrFun h (Fin.last n)
        exact ⟨rfl, by simpa [mlwrRowRepairSecret, Fin.snoc_last, sLast] using hl⟩
      · rintro ⟨rfl, hl⟩
        ext l
        refine Fin.lastCases ?_ ?_ l
        · simpa [mlwrRowRepairSecret, Fin.snoc_last, sLast] using hl
        · intro j; simp [mlwrRowRepairSecret, Fin.snoc_castSucc, s₀]
    rw [← mlwr_good_fiber_card hs'Good sLast]
    refine Finset.card_nbij' (fun sz => sz.2) (fun z => (s₀, z)) ?_ ?_ ?_ ?_
    · intro sz hsz
      have h := (hsnocEq sz.1 sz.2).mp (Finset.mem_filter.mp hsz).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩
    · intro z hz
      have h := (Finset.mem_filter.mp hz).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsnocEq s₀ z).mpr ⟨rfl, h⟩⟩
    · intro sz hsz
      have h := (hsnocEq sz.1 sz.2).mp (Finset.mem_filter.mp hsz).2
      exact Prod.ext h.1.symm rfl
    · intro z _; rfl
  have hFiberCond : ∀ s' ∈ G,
      Finset.card (Finset.univ.filter
        (fun sz : GoodS × (Fin n → R_q) => mlwrRowRepairSecret sz.1.1 sz.2 = s')) =
      qCard ^ (n - 1) := by
    intro s' hs'
    have hs'Good : ∃ i : Fin n, IsUnit (s' (Fin.castSucc i)) := (Finset.mem_filter.mp hs').2
    set s₀ : GoodS := ⟨fun j => s' (Fin.castSucc j), hs'Good⟩
    set sLast : R_q := s' (Fin.last n)
    have hsnocEq : ∀ (s : GoodS) (z : Fin n → R_q),
        mlwrRowRepairSecret s.1 z = s' ↔ (s = s₀ ∧ 1 - z ⬝ᵥ s₀.1 = sLast) := by
      intro s z
      constructor
      · intro h
        have hsEq : s.1 = s₀.1 := by
          ext j
          have hj := congrFun h (Fin.castSucc j)
          simpa [mlwrRowRepairSecret, Fin.snoc_castSucc, s₀] using hj
        have hsSub : s = s₀ := Subtype.ext hsEq
        subst hsSub
        have hl := congrFun h (Fin.last n)
        exact ⟨rfl, by simpa [mlwrRowRepairSecret, Fin.snoc_last, sLast] using hl⟩
      · rintro ⟨rfl, hl⟩
        ext l
        refine Fin.lastCases ?_ ?_ l
        · simpa [mlwrRowRepairSecret, Fin.snoc_last, sLast] using hl
        · intro j; simp [mlwrRowRepairSecret, Fin.snoc_castSucc, s₀]
    rw [← mlwr_good_fiber_card hs'Good sLast]
    refine Finset.card_nbij' (fun sz => sz.2) (fun z => (s₀, z)) ?_ ?_ ?_ ?_
    · intro sz hsz
      have h := (hsnocEq sz.1 sz.2).mp (Finset.mem_filter.mp hsz).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩
    · intro z hz
      have h := (Finset.mem_filter.mp hz).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsnocEq s₀ z).mpr ⟨rfl, h⟩⟩
    · intro sz hsz
      have h := (hsnocEq sz.1 sz.2).mp (Finset.mem_filter.mp hsz).2
      exact Prod.ext h.1.symm rfl
    · intro z _; rfl
  have hQUnifEq : ∀ s' ∈ G, Q_unif s' = 1 / ((qCard ^ (n + 1) : ℕ) : ℝ) := by
    intro s' hs'
    dsimp only [Q_unif]
    rw [hFiberUnif s' hs']
    have hpow2n : qCard ^ (2 * n) = qCard ^ (n - 1) * qCard ^ (n + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow2n]
    push_cast
    have hne1 : (qCard : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hqPosR.ne'
    have hne2 : (qCard : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hqPosR.ne'
    field_simp [hne1, hne2]
  have hQCondGe : ∀ s' ∈ G, 0 < Q_cond s' ∧ P_LWR s' ≤ Q_cond s' := by
    intro s' hs'
    dsimp only [Q_cond, P_LWR]
    rw [hFiberCond s' hs']
    have hnumPos : (0 : ℝ) < ((qCard ^ (n - 1) : ℕ) : ℝ) := by exact_mod_cast (pow_pos hqPos _)
    have hdenPos : (0 : ℝ) < ((Fintype.card GoodS * qCard ^ n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos hGoodSPos (pow_pos hqPos _))
    refine ⟨div_pos hnumPos hdenPos, ?_⟩
    have hdenLe : Fintype.card GoodS * qCard ^ n ≤ qCard ^ n * qCard ^ n :=
      Nat.mul_le_mul_right (qCard ^ n) hGoodSLe
    have hpowEq : qCard ^ n * qCard ^ n = qCard ^ (n - 1) * qCard ^ (n + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hdenLeR : ((Fintype.card GoodS * qCard ^ n : ℕ) : ℝ) ≤
        ((qCard ^ (n - 1) : ℕ) : ℝ) * ((qCard ^ (n + 1) : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, ← hpowEq]
      exact_mod_cast hdenLe
    have hle1 : ((qCard ^ (n - 1) : ℕ) : ℝ) / (((qCard ^ (n - 1) : ℕ) : ℝ) * ((qCard ^ (n + 1) : ℕ) : ℝ)) ≤
        ((qCard ^ (n - 1) : ℕ) : ℝ) / ((Fintype.card GoodS * qCard ^ n : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hnumPos.le hdenPos hdenLeR
    have heq1 : ((qCard ^ (n - 1) : ℕ) : ℝ) / (((qCard ^ (n - 1) : ℕ) : ℝ) * ((qCard ^ (n + 1) : ℕ) : ℝ)) =
        1 / ((qCard ^ (n + 1) : ℕ) : ℝ) := by
      have hne2 : ((qCard ^ (n + 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_pos hqPos _).ne'
      field_simp [hnumPos.ne', hne2]
    rwa [heq1] at hle1
  have hPart1 : ∀ s' ∈ G,
      0 < Q_unif s' ∧
      Q_unif s' = 1 / ((qCard ^ (n + 1) : ℕ) : ℝ) ∧
      Q_unif s' = P_LWR s' ∧
      0 < Q_cond s' ∧
      P_LWR s' ≤ Q_cond s' := by
    intro s' hs'
    have hu := hQUnifEq s' hs'
    have ⟨hcp, hcle⟩ := hQCondGe s' hs'
    have huPos : 0 < Q_unif s' := by
      rw [hu]; exact one_div_pos.mpr (by exact_mod_cast (pow_pos hqPos _))
    exact ⟨huPos, hu, hu, hcp, hcle⟩
  refine ⟨hPart1, ?_, ?_, ?_⟩
  · intro δ hδ s' hs'
    obtain ⟨_, _, huEq, hcp, hcle⟩ := hPart1 s' hs'
    have h1 : P_LWR s' ≤ (1 + δ) * Q_unif s' := by
      rw [huEq]
      have hPlwrNn : 0 ≤ P_LWR s' := one_div_nonneg.mpr (by positivity)
      nlinarith
    have h2 : P_LWR s' ≤ (1 + δ) * Q_cond s' := by
      nlinarith
    exact ⟨h1, h2⟩
  · -- `∑_{s' ∈ G} P_LWR s' ≤ ∑_{s' ∈ S} P_LWR s' = 1`
    have hSumS : ∑ s' ∈ S, P_LWR s' = 1 := by
      dsimp only [S, P_LWR]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul]
      have hne : ((qCard ^ (n + 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_pos hqPos _).ne'
      change ((qCard ^ (n + 1) : ℕ) : ℝ) * (1 / ((qCard ^ (n + 1) : ℕ) : ℝ)) = 1
      field_simp [hne]
    rw [← hSumS]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      one_div_nonneg.mpr (by positivity)
  · -- Exact bad-key tail `∑_{s' ∈ S \ G} P_LWR s' = (|{x // ¬ IsUnit x}| / qCard)^n`
    have hSdiffEq : S \ G =
        Finset.univ.filter (fun s' : Fin (n + 1) → R_q => ¬ ∃ i : Fin n, IsUnit (s' (Fin.castSucc i))) := by
      ext s'
      simp [S, G]
    rw [hSdiffEq]
    dsimp only [P_LWR]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hBadCard : Finset.card (Finset.univ.filter
        (fun s' : Fin (n + 1) → R_q => ¬ ∃ i : Fin n, IsUnit (s' (Fin.castSucc i)))) =
        (Fintype.card {x : R_q // ¬ IsUnit x}) ^ n * qCard := by
      rw [← Fintype.card_subtype]
      have hbij : {s' : Fin (n + 1) → R_q // ¬ ∃ i : Fin n, IsUnit (s' (Fin.castSucc i))} ≃
          (Fin n → {x : R_q // ¬ IsUnit x}) × R_q :=
        { toFun := fun ⟨s', hs'⟩ =>
            (fun i => ⟨s' (Fin.castSucc i), fun hu => hs' ⟨i, hu⟩⟩, s' (Fin.last n))
          invFun := fun ⟨v, l⟩ =>
            ⟨Fin.snoc (fun i => (v i).1) l, fun ⟨i, hu⟩ =>
              (v i).2 (by simpa [Fin.snoc_castSucc] using hu)⟩
          left_inv := fun ⟨s', _⟩ => by
            ext l; refine Fin.lastCases ?_ ?_ l <;> simp
          right_inv := fun ⟨v, l⟩ => by
            apply Prod.ext
            · ext i; simp
            · simp }
      rw [Fintype.card_congr hbij, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [hBadCard]
    have hpowSucc : qCard ^ (n + 1) = qCard ^ n * qCard := pow_succ qCard n
    rw [hpowSucc]
    push_cast
    have hqPowNe : (qCard : ℝ) ^ n ≠ 0 := pow_ne_zero _ hqPosR.ne'
    rw [mul_one_div, mul_div_mul_right _ _ hqPosR.ne', ← div_pow]

/-! #### Multi-Prime (`L ≥ 2`) RNS Composite NTT Non-Unit Density (`oddPrimeFactors_spec` & `ringNonUnitFraction_multi_prime_ntt_sound`) -/

private theorem prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ {ps : List ℕ}, p ∣ ps.prod → ∃ r ∈ ps, p ∣ r
  | [], hdvd => absurd hdvd hp.not_dvd_one
  | r :: rs, hdvd => by
    simp only [List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨r, List.mem_cons_self, h1⟩
    · obtain ⟨r', hr'Mem, hr'Dvd⟩ := prime_dvd_list_prod hp h2
      exact ⟨r', List.mem_cons_of_mem r hr'Mem, hr'Dvd⟩

private theorem oddPrimeFactorsGo_sound :
    ∀ (rem prev : ℕ) (ps : List ℕ),
      LWR.oddPrimeFactorsGo rem prev = some ps →
      1 ≤ rem ∧ ps.Pairwise (· < ·) ∧
      (∀ p ∈ ps, p.Prime ∧ 2 < p ∧ prev < p) ∧ ps.prod = rem := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro prev ps hgo
    unfold LWR.oddPrimeFactorsGo at hgo
    by_cases h1 : (rem == 1) = true
    · rw [ite_eq_left h1] at hgo
      injection hgo with hps
      subst hps
      have hrem1 : rem = 1 := beq_iff_eq.mp h1
      subst hrem1
      exact ⟨le_rfl, List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil, rfl⟩
    · rw [ite_eq_right h1] at hgo
      have hremNe1 : rem ≠ 1 := fun h => h1 (beq_iff_eq.mpr h)
      by_cases hlt2 : rem < 2
      · rw [ite_eq_left hlt2] at hgo; simp at hgo
      · rw [ite_eq_right hlt2] at hgo
        dsimp only at hgo
        set p := LWR.smallestPrimeFactor rem
        by_cases hbad : p ≤ 2 ∨ p ≤ prev ∨ rem % p ≠ 0 ∨ (rem / p) % p = 0
        · rw [ite_eq_left hbad] at hgo; simp at hgo
        · rw [ite_eq_right hbad] at hgo
          push Not at hbad
          rcases hbad with ⟨hp2, hpprev, hmod0, hnotSq⟩
          cases hrec : LWR.oddPrimeFactorsGo (rem / p) p with
          | none => rw [hrec] at hgo; simp at hgo
          | some ps' =>
            rw [hrec] at hgo
            injection hgo with hpsEq
            subst hpsEq
            have hpPrime : p.Prime := (smallestPrimeFactor_prime (by omega : 2 ≤ rem)).1
            have hdivLt : rem / p < rem := Nat.div_lt_self (by omega) (by omega)
            obtain ⟨_, hpw', hall', hprod'⟩ := ih (rem / p) hdivLt p ps' hrec
            refine ⟨by omega, ?_, ?_, ?_⟩
            · exact List.pairwise_cons.mpr ⟨fun r hr => (hall' r hr).2.2, hpw'⟩
            · intro r hr
              rcases List.mem_cons.mp hr with rfl | hr'
              · exact ⟨hpPrime, hp2, hpprev⟩
              · obtain ⟨hrP, hr2, hrGtP⟩ := hall' r hr'
                exact ⟨hrP, hr2, lt_trans hpprev hrGtP⟩
            · simp only [List.prod_cons, hprod']
              exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod0)

private theorem oddPrimeFactorsGo_complete :
    ∀ (ps : List ℕ) (prev : ℕ),
      ps.Pairwise (· < ·) →
      (∀ p ∈ ps, p.Prime ∧ 2 < p ∧ prev < p) →
      LWR.oddPrimeFactorsGo ps.prod prev = some ps := by
  intro ps
  induction ps with
  | nil =>
    intro prev _ _
    unfold LWR.oddPrimeFactorsGo
    simp
  | cons p ps' ih =>
    intro prev hpw hall
    obtain ⟨hpwHead, hpwTail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hpPrime, hp2, hpprev⟩ := hall p List.mem_cons_self
    have hall' : ∀ r ∈ ps', r.Prime ∧ 2 < r ∧ p < r := fun r hr =>
      ⟨(hall r (List.mem_cons_of_mem p hr)).1,
       (hall r (List.mem_cons_of_mem p hr)).2.1,
       hpwHead r hr⟩
    have hprod'Pos : 1 ≤ ps'.prod := by
      apply List.one_le_prod_of_one_le
      intro r hr; have := (hall' r hr).2.1; omega
    set rem := (p :: ps').prod
    have hremEq : rem = p * ps'.prod := rfl
    have hremGe3 : 3 ≤ rem := by
      calc 3 ≤ 3 * 1 := by norm_num
        _ ≤ p * ps'.prod := Nat.mul_le_mul (by omega) hprod'Pos
    -- Prove `smallestPrimeFactor rem = p`!
    have hspf : LWR.smallestPrimeFactor rem = p := by
      rw [smallestPrimeFactor_eq_minFac (by omega : 2 ≤ rem)]
      have hle : rem.minFac ≤ p :=
        Nat.minFac_le_of_dvd hpPrime.two_le (by rw [hremEq]; exact dvd_mul_right p _)
      have hmfP : rem.minFac.Prime := Nat.minFac_prime (by omega)
      have hmfDvd : rem.minFac ∣ p * ps'.prod := hremEq ▸ Nat.minFac_dvd rem
      rcases hmfP.dvd_mul.mp hmfDvd with hd1 | hd2
      · exact ((Nat.dvd_prime hpPrime).mp hd1).resolve_left hmfP.ne_one
      · obtain ⟨r, hrMem, hrDvd⟩ := prime_dvd_list_prod hmfP hd2
        have hrP : r.Prime := (hall' r hrMem).1
        have hmfEqR : rem.minFac = r := ((Nat.dvd_prime hrP).mp hrDvd).resolve_left hmfP.ne_one
        have hpLtR : p < r := hpwHead r hrMem
        omega
    have hdivEq : rem / p = ps'.prod := by
      rw [hremEq, Nat.mul_div_cancel_left _ (by omega : 0 < p)]
    have hnotDvdTail : ps'.prod % p ≠ 0 := by
      intro hm0
      obtain ⟨r, hrMem, hrDvd⟩ := prime_dvd_list_prod hpPrime (Nat.dvd_of_mod_eq_zero hm0)
      have hrP : r.Prime := (hall' r hrMem).1
      have hpEqR : p = r := ((Nat.dvd_prime hrP).mp hrDvd).resolve_left hpPrime.ne_one
      have hpLtR : p < r := hpwHead r hrMem
      omega
    unfold LWR.oddPrimeFactorsGo
    rw [ite_eq_right (show ¬ (rem == 1) = true by simp [beq_iff_eq]; omega),
        ite_eq_right (show ¬ rem < 2 by omega)]
    dsimp only
    have hnotBad : ¬ (LWR.smallestPrimeFactor rem ≤ 2 ∨ LWR.smallestPrimeFactor rem ≤ prev ∨
        rem % LWR.smallestPrimeFactor rem ≠ 0 ∨
        (rem / LWR.smallestPrimeFactor rem) % LWR.smallestPrimeFactor rem = 0) := by
      rw [hspf, hdivEq]
      have hremMod : rem % p = 0 := by rw [hremEq, Nat.mul_mod_right]
      intro h; rcases h with h | h | h | h <;> omega
    rw [ite_eq_right hnotBad, hspf, hdivEq, ih p hpwTail hall']

/-- **Exact Bidirectional Specification of `LWR.oddPrimeFactors` (`oddPrimeFactors_spec`)**:
`LWR.oddPrimeFactors q = some primes` holds if and only if `primes` is a strictly increasing
list of `L ≥ 2` distinct odd primes (`2 < q_1 < ... < q_L`) whose product equals `q`! -/
theorem oddPrimeFactors_spec (q : ℕ) (primes : List ℕ) :
    LWR.oddPrimeFactors q = some primes ↔
      2 ≤ primes.length ∧
      primes.Pairwise (· < ·) ∧
      (∀ p ∈ primes, p.Prime ∧ 2 < p) ∧
      primes.prod = q := by
  constructor
  · intro h
    unfold LWR.oddPrimeFactors at h
    by_cases hbad : q < 2 ∨ q % 2 = 0
    · rw [ite_eq_left hbad] at h; simp at h
    · rw [ite_eq_right hbad] at h
      cases hgo : LWR.oddPrimeFactorsGo q 2 with
      | none => rw [hgo] at h; simp at h
      | some ps =>
        rw [hgo] at h
        dsimp only at h
        by_cases hlen : 2 ≤ ps.length
        · rw [ite_eq_left hlen] at h
          injection h with hEq
          subst hEq
          obtain ⟨_, hpw, hall, hprod⟩ := oddPrimeFactorsGo_sound q 2 ps hgo
          exact ⟨hlen, hpw, fun p hp => ⟨(hall p hp).1, (hall p hp).2.1⟩, hprod⟩
        · rw [ite_eq_right hlen] at h; simp at h
  · rintro ⟨hlen, hpw, hall, rfl⟩
    unfold LWR.oddPrimeFactors
    have hall2 : ∀ p ∈ primes, p.Prime ∧ 2 < p ∧ 2 < p := fun p hp =>
      ⟨(hall p hp).1, (hall p hp).2, (hall p hp).2⟩
    have hgo := oddPrimeFactorsGo_complete primes 2 hpw hall2
    have hprodGe3 : 3 ≤ primes.prod := by
      cases primes with
      | nil => simp at hlen
      | cons p ps' =>
        have hp3 : 3 ≤ p := (hall p List.mem_cons_self).2
        have hps1 : 1 ≤ ps'.prod :=
          List.one_le_prod_of_one_le fun r hr =>
            le_of_lt (lt_trans one_lt_two (hall r (List.mem_cons_of_mem p hr)).2)
        calc 3 = 3 * 1 := by norm_num
          _ ≤ p * ps'.prod := Nat.mul_le_mul hp3 hps1
    have hnotEven : primes.prod % 2 ≠ 0 := by
      intro hm
      obtain ⟨p, hpMem, hpDvd⟩ := prime_dvd_list_prod Nat.prime_two (Nat.dvd_of_mod_eq_zero hm)
      obtain ⟨hpP, hpGt2⟩ := hall p hpMem
      have h2eqP : 2 = p := ((Nat.dvd_prime hpP).mp hpDvd).resolve_left (by norm_num)
      omega
    have hnotBad : ¬ (primes.prod < 2 ∨ primes.prod % 2 = 0) := by omega
    rw [ite_eq_right hnotBad, hgo]
    dsimp only
    rw [ite_eq_left hlen]

private theorem list_map_prod_eq_fin_prod {α : Type*} [CommMonoid α] (f : ℕ → α) :
    ∀ (ps : List ℕ), (ps.map f).prod = ∏ i : Fin ps.length, f (ps.get i)
  | [] => by simp
  | p :: ps => by
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [Fin.prod_univ_succ, list_map_prod_eq_fin_prod f ps]
    rfl

private theorem totient_div_prod_distinct_primes :
    ∀ (ps : List ℕ),
      ps.Pairwise (· ≠ ·) →
      (∀ p ∈ ps, p.Prime) →
      (Nat.totient ps.prod : ℚ) / (ps.prod : ℚ) =
        (ps.map (fun p : ℕ => 1 - 1 / (p : ℚ))).prod
  | [], _, _ => by simp
  | p :: ps, hpw, hall => by
    obtain ⟨hpwHead, hpwTail⟩ := List.pairwise_cons.mp hpw
    have hpP : p.Prime := hall p List.mem_cons_self
    have hall' : ∀ r ∈ ps, r.Prime := fun r hr => hall r (List.mem_cons_of_mem p hr)
    have hcop : Nat.Coprime p ps.prod := by
      refine hpP.coprime_iff_not_dvd.mpr fun hdvd => ?_
      obtain ⟨r, hrMem, hrDvd⟩ := prime_dvd_list_prod hpP hdvd
      have hrP : r.Prime := hall' r hrMem
      have hpEqR : p = r := ((Nat.dvd_prime hrP).mp hrDvd).resolve_left hpP.ne_one
      exact hpwHead r hrMem hpEqR
    have hpPosQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hpP.pos
    simp only [List.prod_cons, List.map_cons, Nat.totient_mul hcop, Nat.totient_prime hpP,
      Nat.cast_mul]
    rw [mul_div_mul_comm, totient_div_prod_distinct_primes ps hpwTail hall',
        Nat.cast_sub (le_of_lt hpP.one_lt), Nat.cast_one, sub_div, div_self hpPosQ.ne']

/-- **Multi-Prime (`L ≥ 2`) RNS Composite NTT Non-Unit Density Soundness
(`ringNonUnitFraction_multi_prime_ntt_sound`)**:
Generalizes 2-prime `MLWR_RNS_FHE` to realistic BGV/BFV/CKKS FHE RNS moduli `q = q_1 ⋯ q_L`
with ANY number `L ≥ 2` of distinct odd NTT primes (`primes.Pairwise (· ≠ ·)`, `2 ≤ primes.length`,
`∀ p ∈ primes, p.Prime ∧ 2 < p`): whenever `R_q ≃+* ∀ i : Fin primes.length, (Fin N → ZMod (primes.get i))`:
1. Exact non-unit density:
   `(|{x : R_q // ¬ IsUnit x}| : ℚ) / |R_q| = 1 - (∏_{i=1}^L (1 - 1 / q_i))^N`, AND
2. Certified upper bound:
   `(|{x : R_q // ¬ IsUnit x}| : ℚ) / |R_q| ≤ LWR.ringNonUnitFraction primes.prod N`! -/
theorem ringNonUnitFraction_multi_prime_ntt_sound
    {R_q : Type*} [CommRing R_q] [Fintype R_q] [DecidablePred (IsUnit : R_q → Prop)]
    {primes : List ℕ} {N : ℕ}
    (hDistinct : primes.Pairwise (· ≠ ·))
    (hLen : 2 ≤ primes.length)
    (hPrimes : ∀ p ∈ primes, p.Prime ∧ 2 < p)
    (φ : R_q ≃+* ∀ i : Fin primes.length, (Fin N → ZMod (primes.get i))) :
    ((Fintype.card {x : R_q // ¬ IsUnit x} : ℚ) / (Fintype.card R_q : ℚ)) =
      1 - (∏ i : Fin primes.length, (1 - 1 / (primes.get i : ℚ))) ^ N ∧
    ((Fintype.card {x : R_q // ¬ IsUnit x} : ℚ) / (Fintype.card R_q : ℚ)) ≤
      LWR.ringNonUnitFraction primes.prod N := by
  have hiPrime : ∀ i : Fin primes.length, (primes.get i).Prime :=
    fun i => (hPrimes (primes.get i) (List.get_mem primes i)).1
  have _hiGt2 : ∀ i : Fin primes.length, 2 < primes.get i :=
    fun i => (hPrimes (primes.get i) (List.get_mem primes i)).2
  let _ : ∀ i : Fin primes.length, Fact (primes.get i).Prime := fun i => ⟨hiPrime i⟩
  let _ : ∀ i : Fin primes.length, NeZero (primes.get i) :=
    fun i => ⟨(hiPrime i).ne_zero⟩
  have hcardR : Fintype.card R_q = ∏ i : Fin primes.length, (primes.get i) ^ N := by
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hunitCard : Fintype.card {x : R_q // IsUnit x} =
      ∏ i : Fin primes.length, (primes.get i - 1) ^ N := by
    have hbij : {x : R_q // IsUnit x} ≃
        ∀ i : Fin primes.length, (Fin N → {z : ZMod (primes.get i) // z ≠ 0}) :=
      { toFun := fun ⟨x, hx⟩ i j =>
          ⟨φ x i j, by
            have hφu : IsUnit (φ x) := hx.map φ.toRingHom.toMonoidHom
            have hiu : IsUnit (φ x i) := Pi.isUnit_iff.mp hφu i
            have hju : IsUnit (φ x i j) := Pi.isUnit_iff.mp hiu j
            exact hju.ne_zero⟩
        invFun := fun u =>
          ⟨φ.symm (fun i j => (u i j).1), by
            have huPi : IsUnit (fun (i : Fin primes.length) (j : Fin N) => (u i j).1) :=
              Pi.isUnit_iff.mpr fun i =>
                Pi.isUnit_iff.mpr fun j => isUnit_iff_ne_zero.mpr (u i j).2
            exact huPi.map φ.symm.toRingHom.toMonoidHom⟩
        left_inv := fun ⟨x, _⟩ => by ext1; simp
        right_inv := fun u => by ext i j; simp }
    rw [Fintype.card_congr hbij, Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    have hcompl := Fintype.card_subtype_compl (fun z : ZMod (primes.get i) => z = 0)
    have h0card : Fintype.card {z : ZMod (primes.get i) // z = 0} = 1 := Fintype.card_unique
    rw [hcompl, ZMod.card, h0card]
  have hnonUnitCard : Fintype.card {x : R_q // ¬ IsUnit x} =
      (∏ i : Fin primes.length, (primes.get i) ^ N) -
      (∏ i : Fin primes.length, (primes.get i - 1) ^ N) := by
    rw [Fintype.card_subtype_compl, hcardR, hunitCard]
  have hprodLe : (∏ i : Fin primes.length, (primes.get i - 1) ^ N) ≤
      (∏ i : Fin primes.length, (primes.get i) ^ N) :=
    Finset.prod_le_prod fun _ _ => Nat.pow_le_pow_left (Nat.sub_le _ _) N
  have hdenNe : (∏ i : Fin primes.length, ((primes.get i : ℕ) : ℚ) ^ N) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero N (Nat.cast_ne_zero.mpr (hiPrime i).ne_zero)
  have hexact : ((Fintype.card {x : R_q // ¬ IsUnit x} : ℚ) / (Fintype.card R_q : ℚ)) =
      1 - (∏ i : Fin primes.length, (1 - 1 / (primes.get i : ℚ))) ^ N := by
    rw [hnonUnitCard, hcardR, Nat.cast_sub hprodLe, Nat.cast_prod, Nat.cast_prod]
    simp only [Nat.cast_pow]
    rw [sub_div, div_self hdenNe, Finset.prod_pow, Finset.prod_pow,
        ← div_pow, ← Finset.prod_div_distrib]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    have hiPosQ : (0 : ℚ) < (primes.get i : ℚ) := by exact_mod_cast (hiPrime i).pos
    rw [Nat.cast_sub (le_of_lt (hiPrime i).one_lt), Nat.cast_one, sub_div, div_self hiPosQ.ne']
  refine ⟨hexact, ?_⟩
  rw [hexact]
  have hqGe3 : 3 ≤ primes.prod := by
    cases hps : primes with
    | nil => rw [hps] at hLen; simp at hLen
    | cons p ps' =>
      have hp3 : 3 ≤ p := (hPrimes p (hps ▸ List.mem_cons_self)).2
      have hps1 : 1 ≤ ps'.prod :=
        List.one_le_prod_of_one_le fun r hr =>
          le_of_lt (lt_trans one_lt_two (hPrimes r (hps ▸ List.mem_cons_of_mem p hr)).2)
      calc 3 = 3 * 1 := by norm_num
        _ ≤ p * ps'.prod := Nat.mul_le_mul hp3 hps1
  have hqOdd : primes.prod % 2 ≠ 0 := by
    intro hm
    obtain ⟨p, hpMem, hpDvd⟩ := prime_dvd_list_prod Nat.prime_two (Nat.dvd_of_mod_eq_zero hm)
    obtain ⟨hpP, hpGt2⟩ := hPrimes p hpMem
    have h2eqP : 2 = p := ((Nat.dvd_prime hpP).mp hpDvd).resolve_left (by norm_num)
    omega
  have hpowF : LWR.isPowerOfTwo primes.prod = false := by
    unfold LWR.isPowerOfTwo
    rw [Bool.and_eq_false_iff]; right
    unfold LWR.stripFactor
    have hnot : ¬ (0 < primes.prod ∧ 2 ≤ 2 ∧ primes.prod % 2 = 0) := fun ⟨_, _, hm⟩ => hqOdd hm
    rw [ite_eq_right hnot]
    exact beq_false_of_ne (by omega)
  unfold LWR.ringNonUnitFraction
  rw [ite_eq_right (show ¬ primes.prod < 2 by omega)]
  simp only [hpowF, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    beq_false_of_ne hqOdd]
  have hnuEq : 1 - LWR.nonUnitFraction primes.prod =
      ∏ i : Fin primes.length, (1 - 1 / (primes.get i : ℚ)) := by
    unfold LWR.nonUnitFraction
    have hne0 : (primes.prod == 0) = false := beq_false_of_ne (by omega)
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, eulerPhi_eq_natTotient]
    have hqPosQ : (0 : ℚ) < (primes.prod : ℚ) := by exact_mod_cast (show 0 < primes.prod by omega)
    rw [Nat.cast_sub (Nat.totient_le primes.prod), sub_div, div_self hqPosQ.ne', sub_sub_cancel,
        totient_div_prod_distinct_primes primes hDistinct (fun p hp => (hPrimes p hp).1),
        list_map_prod_eq_fin_prod]
  rw [← hnuEq]
  have ⟨_, hnuLt1⟩ := nonUnitFraction_bounds (show 2 ≤ primes.prod by omega)
  apply le_min
  · have hnn : (0 : ℚ) ≤ (1 - LWR.nonUnitFraction primes.prod) ^ N :=
      pow_nonneg (by linarith) N
    linarith
  · have hbern : 1 + (N : ℚ) * (-LWR.nonUnitFraction primes.prod) ≤
        (1 + (-LWR.nonUnitFraction primes.prod)) ^ N :=
      one_add_mul_le_pow (by linarith) N
    have hrew : (1 + (-LWR.nonUnitFraction primes.prod)) ^ N =
        (1 - LWR.nonUnitFraction primes.prod) ^ N := by ring
    rw [hrew] at hbern
    nlinarith

/-! #### Complete Finite-PMF Game-Hybrid Reduction for Structured Module-LWR (`.moduleOneUnknown` over `R_q`) -/

/-- **Coordinatewise Ring Tiling Bijection Helper (`mlwr_coeff_tiling_bijective`)**:
For any ring `R_q` equipped with an additive equivalence `coeff : R_q ≃+ (Fin N → ZMod (mult * p))`
(`0 < mult`, `0 < p`), the lifted rounding map `roundFn x j := roundToZMod (mult * p) p o (coeff x j)`,
scaling map `scaleW w := coeff.symm (fun j => mult * (w j).val)`, and rounding-error sampler
`errMap idx := coeff.symm (fun j => lwrRoundingErrorZ p o (idx j))` satisfy the exact ring tiling
bijection and rounding recovery hypotheses of `mlwr_module_pmf_game_hybrid_reduction`! -/
theorem mlwr_coeff_tiling_bijective {R_q : Type*} [CommRing R_q]
    {N mult p : ℕ} (hmult : 0 < mult) (hp : 0 < p) (o : ℤ)
    (coeff : R_q ≃+ (Fin N → ZMod (mult * p))) :
    let roundFn (x : R_q) : Fin N → ZMod p :=
      fun j => roundToZMod (mult * p) p o (coeff x j)
    let scaleW (w : Fin N → ZMod p) : R_q :=
      coeff.symm (fun j => (mult : ZMod (mult * p)) * ((w j).val : ZMod (mult * p)))
    let errMap (idx : Fin N → Fin mult) : R_q :=
      coeff.symm (fun j => ((lwrRoundingErrorZ p o (idx j) : ℤ) : ZMod (mult * p)))
    Function.Bijective (fun wi : (Fin N → ZMod p) × (Fin N → Fin mult) =>
      scaleW wi.1 - errMap wi.2) ∧
    ∀ (w : Fin N → ZMod p) (idx : Fin N → Fin mult), roundFn (scaleW w - errMap idx) = w := by
  intro roundFn scaleW errMap
  have h1d := lwr_tiling_bijective hmult hp o
  have hsubEq : ∀ (w : Fin N → ZMod p) (idx : Fin N → Fin mult),
      scaleW w - errMap idx =
        coeff.symm (fun j => lwrTilingMap mult p o (w j, idx j)) := by
    intro w idx
    dsimp only [scaleW, errMap]
    rw [← map_sub]
    congr 1
    ext j
    simp only [Pi.sub_apply, lwrTilingMap, lwrRoundingErrorZ]
    push_cast; ring
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨w₁, i₁⟩ ⟨w₂, i₂⟩ hEq
      dsimp only at hEq
      rw [hsubEq, hsubEq] at hEq
      have hfn := coeff.symm.injective hEq
      have hpair : ∀ j : Fin N, (w₁ j, i₁ j) = (w₂ j, i₂ j) :=
        fun j => h1d.1 (congrFun hfn j)
      exact Prod.ext (funext fun j => (Prod.mk.inj (hpair j)).1)
        (funext fun j => (Prod.mk.inj (hpair j)).2)
    · intro x
      choose wiF hwf using fun j => h1d.2 (coeff x j)
      refine ⟨(fun j => (wiF j).1, fun j => (wiF j).2), ?_⟩
      dsimp only
      rw [hsubEq, funext hwf, coeff.symm_apply_apply]
  · intro w idx
    dsimp only [roundFn]
    rw [hsubEq, coeff.apply_symm_apply]
    ext j
    unfold lwrTilingMap
    apply lwr_tiling_round hmult hp o (w j) (o / (p : ℤ) - ((idx j).val : ℤ))
    · have hj : ((idx j).val : ℤ) < (mult : ℤ) := by exact_mod_cast (idx j).isLt
      linarith
    · have hj : (0 : ℤ) ≤ ((idx j).val : ℤ) := by exact_mod_cast Nat.zero_le (idx j).val
      linarith

/-- **Complete Assumption-Free Finite-PMF Game-Hybrid Reduction for Structured Module-LWR
(`mlwr_module_pmf_game_hybrid_reduction`, `.moduleOneUnknown` over any finite `CommRing R_q`)**:
For ANY finite commutative ring `R_q` (covering power-of-2 negacyclic rings `ℤ_{2^e}[X]/(X^{2^r}+1)`,
NTT-prime rings, and multi-prime RNS rings `ℤ_{q_1 ⋯ q_L}[X]/(X^N+1)`), ANY rounding map
`roundFn : R_q → R_p`, lift `scaleW : R_p → R_q`, and rounding-error map `errMap : ErrIdx → R_q`
satisfying the ring tiling bijection `(w, idx) ↦ scaleW w - errMap idx`, and ANY distinguisher
`D : (Matrix (Fin m) (Fin (k + 1)) R_q × (Fin m → R_p)) → ℝ` bounded in `[0, 1]`:
1. `Exp_MLWE_Unif = Exp_MLWR_Unif` (exact uniform simulation),
2. `|Exp_MLWR_Real - Exp_MLWE_Real| ≤ (|{x : R_q // ¬ IsUnit x}| / |R_q|) ^ k`, AND
3. `(Exp_MLWR_Real - Exp_MLWR_Unif) ≤ (Exp_MLWE_Real - Exp_MLWE_Unif) + (|{x : R_q // ¬ IsUnit x}| / |R_q|) ^ k`! -/
theorem mlwr_module_pmf_game_hybrid_reduction
    {R_q R_p ErrIdx : Type*} [CommRing R_q] [Fintype R_q] [_hDec : DecidableEq R_q]
    [DecidablePred (IsUnit : R_q → Prop)] [Fintype R_p] [Fintype ErrIdx]
    {m k : ℕ}
    (roundFn : R_q → R_p) (scaleW : R_p → R_q) (errMap : ErrIdx → R_q)
    (hTilingBij : Function.Bijective (fun wi : R_p × ErrIdx => scaleW wi.1 - errMap wi.2))
    (hTilingRound : ∀ (w : R_p) (idx : ErrIdx), roundFn (scaleW w - errMap idx) = w)
    (D : (Matrix (Fin m) (Fin (k + 1)) R_q × (Fin m → R_p)) → ℝ)
    (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∀ x, D x ≤ 1) :
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → R_q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → R_p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → ErrIdx) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin k → R_q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (k + 1) → R_q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin k) R_q) (b : Fin m → R_q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
        D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w)
    let Exp_MLWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ s' : Fin (k + 1) → R_q,
        D (A', fun i => roundFn ((A' *ᵥ s') i))
    let Exp_MLWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ w : Fin m → R_p,
        D (A', w)
    let Exp_MLWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ s : Fin k → R_q,
        ∑ idx : Fin m → ErrIdx,
          D_red A (A *ᵥ s + fun i => errMap (idx i))
    let Exp_MLWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ b : Fin m → R_q,
        D_red A b
    Exp_MLWE_Unif = Exp_MLWR_Unif ∧
    |Exp_MLWR_Real - Exp_MLWE_Real| ≤
      (((Fintype.card {x : R_q // ¬ IsUnit x} : ℝ) / (Fintype.card R_q : ℝ)) ^ k) ∧
    (Exp_MLWR_Real - Exp_MLWR_Unif) ≤
      (Exp_MLWE_Real - Exp_MLWE_Unif) +
        (((Fintype.card {x : R_q // ¬ IsUnit x} : ℝ) / (Fintype.card R_q : ℝ)) ^ k) := by
  intro N_A N_A' N_b N_w N_e N_s N_s' D_red Exp_MLWR_Real Exp_MLWR_Unif Exp_MLWE_Real Exp_MLWE_Unif
  set qCard : ℕ := Fintype.card R_q
  set pCard : ℕ := Fintype.card R_p
  set eCard : ℕ := Fintype.card ErrIdx
  have hqPos : 0 < qCard := Fintype.card_pos
  obtain ⟨⟨w₀, idx₀⟩, _⟩ := hTilingBij.2 (0 : R_q)
  have _ : Nonempty R_p := ⟨w₀⟩
  have _ : Nonempty ErrIdx := ⟨idx₀⟩
  have hpPos : 0 < pCard := Fintype.card_pos
  have hePos : 0 < eCard := Fintype.card_pos
  have hpeCard : pCard * eCard = qCard := by
    rw [← Fintype.card_prod]
    exact Fintype.card_of_bijective hTilingBij
  have hcardMat : ∀ a b : ℕ, Fintype.card (Matrix (Fin a) (Fin b) R_q) = qCard ^ (a * b) := by
    intro a b
    rw [← Fintype.card_congr Matrix.of, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  have hNA : N_A = ((qCard ^ (m * k) : ℕ) : ℝ) := by dsimp only [N_A]; rw [hcardMat]
  have hNA' : N_A' = ((qCard ^ (m * (k + 1)) : ℕ) : ℝ) := by dsimp only [N_A']; rw [hcardMat]
  have hNb : N_b = ((qCard ^ m : ℕ) : ℝ) := by
    dsimp only [N_b]; rw [Fintype.card_fun, Fintype.card_fin]
  have hNw : N_w = ((pCard ^ m : ℕ) : ℝ) := by
    dsimp only [N_w]; rw [Fintype.card_fun, Fintype.card_fin]
  have hNe : N_e = ((eCard ^ m : ℕ) : ℝ) := by
    dsimp only [N_e]; rw [Fintype.card_fun, Fintype.card_fin]
  have hNs : N_s = ((qCard ^ k : ℕ) : ℝ) := by
    dsimp only [N_s]; rw [Fintype.card_fun, Fintype.card_fin]
  have hNs' : N_s' = ((qCard ^ (k + 1) : ℕ) : ℝ) := by
    dsimp only [N_s']; rw [Fintype.card_fun, Fintype.card_fin]
  have hqRPos : (0 : ℝ) < (qCard : ℝ) := by exact_mod_cast hqPos
  have hNAPos : 0 < N_A := by rw [hNA]; exact_mod_cast (pow_pos hqPos _)
  have hNA'Pos : 0 < N_A' := by rw [hNA']; exact_mod_cast (pow_pos hqPos _)
  have hNbPos : 0 < N_b := by rw [hNb]; exact_mod_cast (pow_pos hqPos _)
  have hNwPos : 0 < N_w := by rw [hNw]; exact_mod_cast (pow_pos hpPos _)
  have hNePos : 0 < N_e := by rw [hNe]; exact_mod_cast (pow_pos hePos _)
  have hNsPos : 0 < N_s := by rw [hNs]; exact_mod_cast (pow_pos hqPos _)
  have hNA_Nb : N_A * N_b = N_A' := by
    rw [hNA, hNb, hNA']; push_cast; rw [← pow_add]; congr 1
  have hNw_Ne : N_w * N_e = N_b := by
    rw [hNw, hNe, hNb, ← Nat.cast_mul, ← mul_pow, hpeCard]
  have hNs_q : N_s * (qCard : ℝ) = N_s' := by
    rw [hNs, hNs']; push_cast; rw [pow_succ]
  -- Part 1: Exact Uniform Equivalence (`Exp_MLWE_Unif = Exp_MLWR_Unif`)
  have hunifBij : ∀ (w : Fin m → R_p) (z : Fin k → R_q),
      ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ b : Fin m → R_q,
        D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w) =
      ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, D (A', w) := by
    intro w z
    set kw : Fin m → R_q := fun i => scaleW (w i)
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_bijective
      (fun ab : Matrix (Fin m) (Fin k) R_q × (Fin m → R_q) =>
        mlwrRowRepairMatrix ab.1 (kw - ab.2) z)
      ?_ _ _ (fun _ => rfl)
    refine ⟨?_, ?_⟩
    · rintro ⟨A₁, b₁⟩ ⟨A₂, b₂⟩ hEq
      have hcEq : kw - b₁ = kw - b₂ := by
        ext i
        have hlast := congrFun (congrFun hEq i) (Fin.last k)
        simpa [mlwrRowRepairMatrix, Fin.snoc_last] using hlast
      have hbEq : b₁ = b₂ := by
        ext i
        have hi := congrFun hcEq i
        simp only [Pi.sub_apply] at hi
        exact sub_left_inj.mp (by linear_combination -hi)
      subst hbEq
      have hAEq : A₁ = A₂ := by
        ext i j
        have hj := congrFun (congrFun hEq i) (Fin.castSucc j)
        simp only [mlwrRowRepairMatrix, Fin.snoc_castSucc] at hj
        exact add_right_cancel hj
      exact Prod.ext hAEq rfl
    · intro A'
      let c : Fin m → R_q := fun i => A' i (Fin.last k)
      let b : Fin m → R_q := kw - c
      let A : Matrix (Fin m) (Fin k) R_q := fun i j => A' i (Fin.castSucc j) - c i * z j
      refine ⟨(A, b), ?_⟩
      dsimp only
      have hkwb : kw - b = c := by ext i; simp [b]
      rw [hkwb]
      ext i l
      refine Fin.lastCases ?_ ?_ l
      · simp [mlwrRowRepairMatrix, c]
      · intro j; simp [mlwrRowRepairMatrix, A]
  have hUnifEq : Exp_MLWE_Unif = Exp_MLWR_Unif := by
    dsimp only [Exp_MLWE_Unif, Exp_MLWR_Unif, D_red]
    simp_rw [← Finset.mul_sum]
    have hlhs : (1 / (N_A * N_b)) * ((1 / (N_w * N_s)) *
        ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ b : Fin m → R_q,
          ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
            D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w)) =
        (1 / (N_A * N_b * N_w * N_s)) *
          ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
            ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ b : Fin m → R_q,
              D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w) := by
      have h1 : (1 / (N_A * N_b)) * ((1 / (N_w * N_s)) *
          ∑ A, ∑ b, ∑ w, ∑ z,
            D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w)) =
          (1 / (N_A * N_b * N_w * N_s)) *
            ∑ A, ∑ b, ∑ w, ∑ z,
              D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w) := by ring
      rw [h1]
      congr 1
      conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hlhs]
    simp_rw [hunifBij]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (1 / (N_A * N_b * N_w * N_s)) * ∑ w : Fin m → R_p, (N_s * ∑ A', D (A', w)) = _
    rw [← Finset.mul_sum, Finset.sum_comm, hNA_Nb]
    field_simp [hNA'Pos.ne', hNwPos.ne', hNsPos.ne']
  -- Part 2: Exact Conditional Match on Good Secrets `∃ j₀ : Fin k, IsUnit (s j₀)`
  let isGood (s : Fin k → R_q) : Prop := ∃ j : Fin k, IsUnit (s j)
  let _ : DecidablePred isGood := Classical.decPred isGood
  have hMlwrByS : Exp_MLWR_Real =
      (1 / N_s) * ∑ s : Fin k → R_q,
        ((1 / (N_A' * (qCard : ℝ))) * ∑ sLast : R_q, ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q,
          D (A', fun i => roundFn ((A' *ᵥ Fin.snoc s sLast) i))) := by
    dsimp only [Exp_MLWR_Real]
    rw [Finset.sum_comm]
    have hsnocBij : ∑ s' : Fin (k + 1) → R_q,
        ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q,
          D (A', fun i => roundFn ((A' *ᵥ s') i)) =
        ∑ s : Fin k → R_q, ∑ sLast : R_q,
          ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q,
            D (A', fun i => roundFn ((A' *ᵥ Fin.snoc s sLast) i)) := by
      conv_rhs => rw [← Fintype.sum_prod_type']
      symm
      refine Fintype.sum_bijective
        (fun pr : (Fin k → R_q) × R_q => Fin.snoc (α := fun _ => R_q) pr.1 pr.2)
        ?_ _ _ (fun _ => rfl)
      refine ⟨?_, ?_⟩
      · rintro ⟨s₁, l₁⟩ ⟨s₂, l₂⟩ h
        have hs : s₁ = s₂ := by
          ext j; have := congrFun h (Fin.castSucc j); simpa [Fin.snoc_castSucc] using this
        have hl : l₁ = l₂ := by
          have := congrFun h (Fin.last k); simpa [Fin.snoc_last] using this
        exact Prod.ext hs hl
      · intro s'
        refine ⟨(fun j => s' (Fin.castSucc j), s' (Fin.last k)), ?_⟩
        ext l; refine Fin.lastCases ?_ ?_ l <;> simp
    rw [hsnocBij, ← Finset.mul_sum, ← hNs_q]
    field_simp [hNA'Pos.ne', hNsPos.ne', hqRPos.ne']
  have hMlweByS : Exp_MLWE_Real =
      (1 / N_s) * ∑ s : Fin k → R_q,
        ((1 / (N_A * N_e * N_w * N_s)) *
          ∑ z : Fin k → R_q, ∑ w : Fin m → R_p, ∑ idx : Fin m → ErrIdx,
            ∑ A : Matrix (Fin m) (Fin k) R_q,
              D (mlwrRowRepairMatrix A
                  ((fun i => scaleW (w i)) - (A *ᵥ s + fun i => errMap (idx i))) z, w)) := by
    dsimp only [Exp_MLWE_Real, D_red]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hconst : (1 / (N_A * N_s * N_e)) * ((1 / (N_w * N_s)) *
        ∑ s : Fin k → R_q, ∑ A : Matrix (Fin m) (Fin k) R_q,
          ∑ idx : Fin m → ErrIdx, ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
            D (mlwrRowRepairMatrix A
                ((fun i => scaleW (w i)) - (A *ᵥ s + fun i => errMap (idx i))) z, w)) =
        (1 / N_s) * ((1 / (N_A * N_e * N_w * N_s)) *
          ∑ s : Fin k → R_q, ∑ A : Matrix (Fin m) (Fin k) R_q,
            ∑ idx : Fin m → ErrIdx, ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
              D (mlwrRowRepairMatrix A
                  ((fun i => scaleW (w i)) - (A *ᵥ s + fun i => errMap (idx i))) z, w)) := by
      field_simp [hNAPos.ne', hNsPos.ne', hNePos.ne', hNwPos.ne']
    rw [hconst]
    refine congrArg ((1 / N_s) * ·)
      (congrArg ((1 / (N_A * N_e * N_w * N_s)) * ·) (Finset.sum_congr rfl fun s _ => ?_))
    conv_lhs => arg 2; ext A; arg 2; ext idx; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
  let termMLWR (s : Fin k → R_q) : ℝ :=
    (1 / (N_A' * (qCard : ℝ))) * ∑ sLast : R_q, ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q,
      D (A', fun i => roundFn ((A' *ᵥ Fin.snoc s sLast) i))
  let termMLWE (s : Fin k → R_q) : ℝ :=
    (1 / (N_A * N_e * N_w * N_s)) *
      ∑ z : Fin k → R_q, ∑ w : Fin m → R_p, ∑ idx : Fin m → ErrIdx,
        ∑ A : Matrix (Fin m) (Fin k) R_q,
          D (mlwrRowRepairMatrix A
              ((fun i => scaleW (w i)) - (A *ᵥ s + fun i => errMap (idx i))) z, w)
  have htermMLWR_bounds : ∀ s, 0 ≤ termMLWR s ∧ termMLWR s ≤ 1 := by
    intro s
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hD0 _), ?_⟩
    have hle : ∑ sLast : R_q, ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q,
        D (A', fun i => roundFn ((A' *ᵥ Fin.snoc s sLast) i)) ≤
        ∑ _sLast : R_q, ∑ _A' : Matrix (Fin m) (Fin (k + 1)) R_q, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hD1 _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle
    dsimp only [termMLWR]
    have hcardEq : (Fintype.card R_q : ℝ) * (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ) =
        N_A' * (qCard : ℝ) := by
      dsimp only [N_A', qCard]; ring
    rw [hcardEq] at hle
    calc (1 / (N_A' * (qCard : ℝ))) * _ ≤ (1 / (N_A' * (qCard : ℝ))) * (N_A' * (qCard : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by field_simp [hNA'Pos.ne', hqRPos.ne']
  have htermMLWE_bounds : ∀ s, 0 ≤ termMLWE s ∧ termMLWE s ≤ 1 := by
    intro s
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hD0 _), ?_⟩
    have hle : ∑ z : Fin k → R_q, ∑ w : Fin m → R_p, ∑ idx : Fin m → ErrIdx,
        ∑ A : Matrix (Fin m) (Fin k) R_q,
          D (mlwrRowRepairMatrix A
              ((fun i => scaleW (w i)) - (A *ᵥ s + fun i => errMap (idx i))) z, w) ≤
        ∑ _z : Fin k → R_q, ∑ _w : Fin m → R_p, ∑ _idx : Fin m → ErrIdx,
          ∑ _A : Matrix (Fin m) (Fin k) R_q, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hD1 _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle
    dsimp only [termMLWE]
    have hcardEq : (Fintype.card (Fin k → R_q) : ℝ) *
        ((Fintype.card (Fin m → R_p) : ℝ) *
          ((Fintype.card (Fin m → ErrIdx) : ℝ) *
            (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ))) =
        N_A * N_e * N_w * N_s := by
      dsimp only [N_A, N_e, N_w, N_s]; ring
    rw [hcardEq] at hle
    calc (1 / (N_A * N_e * N_w * N_s)) * _
        ≤ (1 / (N_A * N_e * N_w * N_s)) * (N_A * N_e * N_w * N_s) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by field_simp [hNAPos.ne', hNePos.ne', hNwPos.ne', hNsPos.ne']
  have hGoodEq : ∀ s : Fin k → R_q, isGood s → termMLWE s = termMLWR s := by
    intro s hsGood
    rcases hsGood with ⟨j₀, hj₀Unit⟩
    have htileVec : Function.Bijective
        (fun wi : (Fin m → R_p) × (Fin m → ErrIdx) =>
          fun i : Fin m => scaleW (wi.1 i) - errMap (wi.2 i)) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨w₁, i₁⟩ ⟨w₂, i₂⟩ hEq
        have hpair : ∀ l : Fin m, (w₁ l, i₁ l) = (w₂ l, i₂ l) :=
          fun l => hTilingBij.1 (congrFun hEq l)
        exact Prod.ext (funext fun l => (Prod.mk.inj (hpair l)).1)
          (funext fun l => (Prod.mk.inj (hpair l)).2)
      · intro c'
        choose wiF hwf using fun l => hTilingBij.2 (c' l)
        exact ⟨(fun l => (wiF l).1, fun l => (wiF l).2), funext hwf⟩
    have hStepA : ∀ z : Fin k → R_q,
        ∑ w : Fin m → R_p, ∑ idx : Fin m → ErrIdx, ∑ A : Matrix (Fin m) (Fin k) R_q,
          D (mlwrRowRepairMatrix A
              ((fun i => scaleW (w i)) - (A *ᵥ s + fun i => errMap (idx i))) z, w) =
        ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q,
          D (A', fun i => roundFn ((A' *ᵥ mlwrRowRepairSecret s z) i)) := by
      intro z
      have h1 : ∑ w : Fin m → R_p, ∑ idx : Fin m → ErrIdx, ∑ A : Matrix (Fin m) (Fin k) R_q,
          D (mlwrRowRepairMatrix A
              ((fun i => scaleW (w i)) - (A *ᵥ s + fun i => errMap (idx i))) z, w) =
          ∑ c' : Fin m → R_q, ∑ A : Matrix (Fin m) (Fin k) R_q,
            D (mlwrRowRepairMatrix A (c' - A *ᵥ s) z, fun i => roundFn (c' i)) := by
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_bijective
          (fun wi : (Fin m → R_p) × (Fin m → ErrIdx) =>
            fun i : Fin m => scaleW (wi.1 i) - errMap (wi.2 i))
          htileVec _ _ fun ⟨w, idx⟩ => ?_
        refine Finset.sum_congr rfl fun A _ => ?_
        have hdiff : ((fun i => scaleW (w i)) - (A *ᵥ s + fun i => errMap (idx i))) =
            (fun i => scaleW (w i) - errMap (idx i)) - A *ᵥ s := by
          ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
        have hwEq : w = fun i => roundFn (scaleW (w i) - errMap (idx i)) :=
          funext fun i => (hTilingRound (w i) (idx i)).symm
        dsimp only
        rw [hdiff]
        conv_lhs => arg 1; arg 2; rw [hwEq]
      rw [h1, ← Fintype.sum_prod_type']
      have hPsiId : ∀ (c' : Fin m → R_q) (A : Matrix (Fin m) (Fin k) R_q),
          mlwrRowRepairMatrix A (c' - A *ᵥ s) z *ᵥ mlwrRowRepairSecret s z = c' := by
        intro c' A
        have hid : mlwrRowRepairMatrix A (c' - (A *ᵥ s + 0)) z *ᵥ mlwrRowRepairSecret s z = c' - 0 :=
          mlwr_ring_row_repair_identity A s z 0 c'
        simpa only [add_zero, sub_zero] using hid
      refine Fintype.sum_bijective
        (fun cA : (Fin m → R_q) × Matrix (Fin m) (Fin k) R_q =>
          mlwrRowRepairMatrix cA.2 (cA.1 - cA.2 *ᵥ s) z)
        ?_ _ _ (fun ⟨c', A⟩ => by rw [hPsiId c' A])
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, ?_⟩
      · rintro ⟨c'₁, A₁⟩ ⟨c'₂, A₂⟩ hEq
        dsimp only at hEq
        have hc'Eq : c'₁ = c'₂ := by
          rw [← hPsiId c'₁ A₁, hEq, hPsiId c'₂ A₂]
        subst hc'Eq
        have hcLast : c'₁ - A₁ *ᵥ s = c'₁ - A₂ *ᵥ s := by
          ext i
          have hlast := congrFun (congrFun hEq i) (Fin.last k)
          simpa [mlwrRowRepairMatrix, Fin.snoc_last] using hlast
        have hAEq : A₁ = A₂ := by
          ext i j
          have hj := congrFun (congrFun hEq i) (Fin.castSucc j)
          simp only [mlwrRowRepairMatrix, Fin.snoc_castSucc] at hj
          have hci := congrFun hcLast i
          rw [hci] at hj
          exact add_right_cancel hj
        exact Prod.ext rfl hAEq
      · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
            hcardMat m k, hcardMat m (k + 1), ← pow_add]
        congr 1; ring
    let F (sLast : R_q) : ℝ :=
      ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q,
        D (A', fun i => roundFn ((A' *ᵥ Fin.snoc s sLast) i))
    have hStepB : ∑ z : Fin k → R_q, F (1 - z ⬝ᵥ s) =
        ((qCard ^ (k - 1) : ℕ) : ℝ) * ∑ sLast : R_q, F sLast := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : Fin k → R_q => 1 - z ⬝ᵥ s)
        (fun _ _ => Finset.mem_univ _)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun sLast _ => ?_
      have hconstF : ∑ z ∈ Finset.univ.filter (fun z : Fin k → R_q => 1 - z ⬝ᵥ s = sLast),
          F (1 - z ⬝ᵥ s) =
          (Finset.card (Finset.univ.filter (fun z : Fin k → R_q => 1 - z ⬝ᵥ s = sLast)) : ℝ) *
            F sLast := by
        trans (∑ _z ∈ Finset.univ.filter (fun z : Fin k → R_q => 1 - z ⬝ᵥ s = sLast), F sLast)
        · refine Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
        · simp [nsmul_eq_mul]
      rw [hconstF, mlwr_good_fiber_card ⟨j₀, hj₀Unit⟩ sLast]
    dsimp only [termMLWE, termMLWR]
    simp_rw [hStepA]
    change (1 / (N_A * N_e * N_w * N_s)) * ∑ z : Fin k → R_q, F (1 - z ⬝ᵥ s) =
      (1 / (N_A' * (qCard : ℝ))) * ∑ sLast : R_q, F sLast
    rw [hStepB]
    have hkPos : 1 ≤ k := by have := j₀.isLt; omega
    have hqPowSplit : (qCard : ℝ) * ((qCard ^ (k - 1) : ℕ) : ℝ) = N_s := by
      rw [hNs]; push_cast
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    have hdenEq : N_A * N_e * N_w * N_s = (N_A' * (qCard : ℝ)) * ((qCard ^ (k - 1) : ℕ) : ℝ) := by
      calc N_A * N_e * N_w * N_s = N_A * (N_w * N_e) * ((qCard : ℝ) * ((qCard ^ (k - 1) : ℕ) : ℝ)) := by
            rw [hqPowSplit]; ring
        _ = (N_A * N_b) * (qCard : ℝ) * ((qCard ^ (k - 1) : ℕ) : ℝ) := by rw [hNw_Ne]; ring
        _ = (N_A' * (qCard : ℝ)) * ((qCard ^ (k - 1) : ℕ) : ℝ) := by rw [hNA_Nb]
    have hpowPos : (0 : ℝ) < ((qCard ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast (pow_pos hqPos _)
    rw [hdenEq]
    field_simp [hNA'Pos.ne', hqRPos.ne', hpowPos.ne']
  -- Part 3: Bound `|Exp_MLWR_Real - Exp_MLWE_Real|` by `(|{x : R_q // ¬ IsUnit x}| / |R_q|) ^ k`
  have hbadCard : Finset.card (Finset.univ.filter (fun s : Fin k → R_q => ¬ isGood s)) =
      (Fintype.card {x : R_q // ¬ IsUnit x}) ^ k := by
    rw [← Fintype.card_subtype]
    have hbijBad : {s : Fin k → R_q // ¬ isGood s} ≃ (Fin k → {x : R_q // ¬ IsUnit x}) :=
      { toFun := fun ⟨s, hs⟩ j => ⟨s j, fun hu => hs ⟨j, hu⟩⟩
        invFun := fun v => ⟨fun j => (v j).1, fun ⟨j, hu⟩ => (v j).2 hu⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr hbijBad, Fintype.card_fun, Fintype.card_fin]
  have hRealDiff : |Exp_MLWR_Real - Exp_MLWE_Real| ≤
      (((Fintype.card {x : R_q // ¬ IsUnit x} : ℝ) / (Fintype.card R_q : ℝ)) ^ k) := by
    rw [hMlwrByS, hMlweByS]
    change |(1 / N_s) * (∑ s, termMLWR s) - (1 / N_s) * (∑ s, termMLWE s)| ≤ _
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hNsPos)]
    have htri : |∑ s : Fin k → R_q, (termMLWR s - termMLWE s)| ≤
        ∑ s : Fin k → R_q, |termMLWR s - termMLWE s| := Finset.abs_sum_le_sum_abs _ _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isGood
        (fun s => |termMLWR s - termMLWE s|)] at htri
    have hgoodZero : ∑ s ∈ Finset.univ.filter isGood, |termMLWR s - termMLWE s| = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [hGoodEq s (Finset.mem_filter.mp hs).2, sub_self, abs_zero]
    rw [hgoodZero, zero_add] at htri
    have hbadLe1 : ∑ s ∈ Finset.univ.filter (fun s => ¬ isGood s), |termMLWR s - termMLWE s| ≤
        (Finset.card (Finset.univ.filter (fun s => ¬ isGood s)) : ℝ) := by
      calc ∑ s ∈ Finset.univ.filter (fun s => ¬ isGood s), |termMLWR s - termMLWE s|
          ≤ ∑ _s ∈ Finset.univ.filter (fun s => ¬ isGood s), (1 : ℝ) := by
            refine Finset.sum_le_sum fun s _ => ?_
            obtain ⟨h0a, h1a⟩ := htermMLWR_bounds s
            obtain ⟨h0b, h1b⟩ := htermMLWE_bounds s
            exact abs_le.mpr ⟨by linarith, by linarith⟩
        _ = (Finset.card (Finset.univ.filter (fun s => ¬ isGood s)) : ℝ) := by simp
    have hcardRatio : (1 / N_s) * (Finset.card (Finset.univ.filter (fun s => ¬ isGood s)) : ℝ) =
        (((Fintype.card {x : R_q // ¬ IsUnit x} : ℝ) / (Fintype.card R_q : ℝ)) ^ k) := by
      rw [hbadCard, hNs, Nat.cast_pow, Nat.cast_pow, one_div_mul_eq_div, ← div_pow]
    calc (1 / N_s) * |∑ s, (termMLWR s - termMLWE s)|
        ≤ (1 / N_s) * (Finset.card (Finset.univ.filter (fun s => ¬ isGood s)) : ℝ) :=
          mul_le_mul_of_nonneg_left (le_trans htri hbadLe1) (by positivity)
      _ = (((Fintype.card {x : R_q // ¬ IsUnit x} : ℝ) / (Fintype.card R_q : ℝ)) ^ k) := hcardRatio
  refine ⟨hUnifEq, hRealDiff, ?_⟩
  have hle := (abs_le.mp hRealDiff).2
  linarith

/-! #### Assumption-Free Composed PMF Transfer, Auto-`J` Transfer, & Centered-Binomial Non-Unit Bound -/

/-- **Complete Assumption-Free Finite-PMF LWR Security Transfer (`reduceLWR_oneUnknown_pmf_transfer_closed`)**:
Composes `lwr_pmf_game_hybrid_reduction` directly with `reduceLWR_oneUnknown_transfer_closed` so
that for ANY `[0, 1]`-valued LWR distinguisher `D`, the target LWR distinguishing advantage
`Exp_LWR_Real(D) - Exp_LWR_Unif(D)` is bounded by
`(2 : ℝ) ^ (-((LWR.translateSecurityBits (LWR.reduceLWR lwr .oneUnknown prec) (Interval.point lweTargetBits) prec).lo : ℝ))`
**with ZERO external `hThm34` or `hLeOne` hypotheses** (only the reduced LWE advantage bound
`Exp_LWE_Real(D_red) - Exp_LWE_Unif(D_red) ≤ 2^{-lweTargetBits}`)! -/
theorem reduceLWR_oneUnknown_pmf_transfer_closed
    {lwr : LWRParams} {m prec : ℕ} {lweTargetBits : ℚ}
    [NeZero ((lwr.q / lwr.p) * lwr.p)] [NeZero lwr.p]
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hn2 : 2 ≤ lwr.n)
    (D : Matrix (Fin m) (Fin ((lwr.n - 1) + 1)) (ZMod ((lwr.q / lwr.p) * lwr.p)) →
      (Fin m → ZMod lwr.p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let n := lwr.n - 1
    let k := lwr.q / lwr.p
    let q := k * lwr.p
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → ZMod q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → ZMod lwr.p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → Fin k) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin n → ZMod q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (n + 1) → ZMod q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin n) (ZMod q)) (b : Fin m → ZMod q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → ZMod lwr.p, ∑ z : Fin n → ZMod q,
        D (rowRepairMatrix A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z) w
    let Exp_LWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ s' : Fin (n + 1) → ZMod q,
        D A' (fun i => roundToZMod q lwr.p lwr.offset ((A' *ᵥ s') i))
    let Exp_LWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ w : Fin m → ZMod lwr.p,
        D A' w
    let Exp_LWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ s : Fin n → ZMod q,
        ∑ idx : Fin m → Fin k,
          D_red A (A *ᵥ s + fun i => ((lwrRoundingErrorZ lwr.p lwr.offset (idx i) : ℤ) : ZMod q))
    let Exp_LWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ b : Fin m → ZMod q,
        D_red A b
    (|Exp_LWE_Real - Exp_LWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Real - Exp_LWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits (LWR.reduceLWR lwr .oneUnknown prec)
        (Interval.point lweTargetBits) prec).lo : ℝ))) := by
  intro n k q N_A N_A' N_b N_w N_e N_s N_s' D_red Exp_LWR_Real Exp_LWR_Unif Exp_LWE_Real Exp_LWE_Unif hLwe
  have hpPos : 0 < lwr.p := by omega
  have hkPos : 0 < k := Nat.div_pos hpq hpPos
  have hqEq : q = lwr.q := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)
  have hPmfAll := lwr_pmf_game_hybrid_reduction hkPos hpPos lwr.offset D hD0 hD1
  have hUnifEq : Exp_LWE_Unif = Exp_LWR_Unif := hPmfAll.1
  have hRealAbs : |Exp_LWR_Real - Exp_LWE_Real| ≤ (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ n := hPmfAll.2.1
  have hThm34 : |Exp_LWR_Real - Exp_LWR_Unif| ≤
      |Exp_LWE_Real - Exp_LWE_Unif| + (1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)) ^ (lwr.n - 1) := by
    have htri : |Exp_LWR_Real - Exp_LWR_Unif| ≤ |Exp_LWR_Real - Exp_LWE_Real| + |Exp_LWE_Real - Exp_LWE_Unif| := by
      rw [← hUnifEq]; exact abs_sub_le Exp_LWR_Real Exp_LWE_Real Exp_LWE_Unif
    have hRealAbs' : |Exp_LWR_Real - Exp_LWE_Real| ≤ (1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)) ^ (lwr.n - 1) := by
      simpa only [hqEq] using hRealAbs
    linarith
  have hNA'Pos : 0 < N_A' := by
    dsimp only [N_A']; exact_mod_cast (Fintype.card_pos (α := Matrix (Fin m) (Fin (n + 1)) (ZMod q)))
  have hNs'Pos : 0 < N_s' := by
    dsimp only [N_s']; exact_mod_cast (Fintype.card_pos (α := Fin (n + 1) → ZMod q))
  have hNwPos : 0 < N_w := by
    dsimp only [N_w]; exact_mod_cast (Fintype.card_pos (α := Fin m → ZMod lwr.p))
  have hRealNn : 0 ≤ Exp_LWR_Real :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hD0 _ _)
  have hRealLe1 : Exp_LWR_Real ≤ 1 := by
    dsimp only [Exp_LWR_Real]
    have hle : ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ s' : Fin (n + 1) → ZMod q,
        D A' (fun i => roundToZMod q lwr.p lwr.offset ((A' *ᵥ s') i)) ≤
        ∑ _A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ _s' : Fin (n + 1) → ZMod q, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hD1 _ _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle
    calc (1 / (N_A' * N_s')) * _ ≤ (1 / (N_A' * N_s')) * (N_A' * N_s') :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by field_simp [hNA'Pos.ne', hNs'Pos.ne']
  have hUnifNn : 0 ≤ Exp_LWR_Unif :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hD0 _ _)
  have hUnifLe1 : Exp_LWR_Unif ≤ 1 := by
    dsimp only [Exp_LWR_Unif]
    have hle : ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ w : Fin m → ZMod lwr.p, D A' w ≤
        ∑ _A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ _w : Fin m → ZMod lwr.p, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hD1 _ _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle
    calc (1 / (N_A' * N_w)) * _ ≤ (1 / (N_A' * N_w)) * (N_A' * N_w) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by field_simp [hNA'Pos.ne', hNwPos.ne']
  have hLeOne : |Exp_LWR_Real - Exp_LWR_Unif| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact reduceLWR_oneUnknown_transfer_closed hp2 hpq hdvd hn2 hLwe hThm34 hLeOne

/-- **End-to-End Composed Default Auto-`J` Proposition 6.1 LWR Security Transfer
(`reduceLWR_fewMoreUnknowns_auto_transfer_closed`)**:
Closed transfer theorem for `.fewMoreUnknowns psi none` (`J := LWR.pickFewMoreJ ...`), matching
`reduceLWR_fewMoreUnknowns_transfer_closed` and `reduceLWR_fewMoreUnknowns_auto_stat_bound` so
`Certificate.lean` can emit `lwr_concrete_advantage_transfer` in default auto-`J` `few-more` mode! -/
theorem reduceLWR_fewMoreUnknowns_auto_transfer_closed {lwr : LWRParams} {psi : NoiseDist}
    {mVal eta prec : ℕ} {lweTargetBits : ℚ} {ε_LWE ε_LWR : ℝ}
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0)
    (hm : lwr.m = some mVal)
    (hnarrow : LWR.narrowBound psi = some eta)
    (hetaPos : 1 ≤ eta)
    (h2eta : 2 * eta < lwr.q / lwr.p)
    (hJ1 : 1 ≤ LWR.pickFewMoreJ lwr.n mVal
      (((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)) prec)
    (hJn : LWR.pickFewMoreJ lwr.n mVal
      (((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)) prec + 2 ≤ lwr.n)
    (hJnLwe :
      let J := LWR.pickFewMoreJ lwr.n mVal
        (((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)) prec
      J ≤ lwr.n - J - 1)
    (hJm : LWR.pickFewMoreJ lwr.n mVal
      (((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)) prec < mVal)
    (hratio :
      let pCorner : ℚ := ((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)
      let J := LWR.pickFewMoreJ lwr.n mVal pCorner prec
      (((mVal - (J + 1) : ℕ) : ℚ) / ((J + 2 : ℕ) : ℚ)) * (pCorner / (1 - pCorner)) < 1)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hProp61 :
      let pCorner : ℚ := ((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)
      let J := LWR.pickFewMoreJ lwr.n mVal pCorner prec
      let pCornerR : ℝ := ((2 * eta : ℕ) : ℝ) / ((lwr.q / lwr.p : ℕ) : ℝ)
      let nuR : ℝ := 1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)
      ε_LWR ≤ ε_LWE + (∑ j ∈ Finset.Icc (J + 1) mVal, binomPmfReal mVal pCornerR j) +
        ((2 * J + 1 : ℕ) : ℝ) * nuR ^ ((lwr.n - J - 1) - J + 1))
    (hLeOne : ε_LWR ≤ 1) :
    let red := LWR.reduceLWR lwr (.fewMoreUnknowns psi none) prec
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits red (Interval.point lweTargetBits) prec).lo : ℝ)) := by
  intro red
  rcases reduceLWR_fewMoreUnknowns_auto_stat_bound (prec := prec) hp2 hpq hdvd hm hnarrow hetaPos h2eta
    hJ1 hJn hJnLwe hJm hratio with ⟨_, hcg, hexp, hmult, _, _, hstat⟩
  have hRed : ε_LWR ≤ (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE +
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
    rw [hmult]; simp only [Interval.point, Rat.cast_zero, Real.rpow_zero, one_mul]
    dsimp only at hProp61; linarith
  exact translateSecurityBits_closed_linear red lweTargetBits hcg hexp hLwe hRed hLeOne

/-- **Exact Centered-Binomial Multiple Probability Soundness for `LWR.shortSecretNonUnitUpper`
(`shortSecretNonUnitUpper_centeredBinomial_sound`)**:
For any `q ≥ 2` (`r = LWR.smallestPrimeFactor q`, `2 ≤ r`) and `η ≥ 1`, the exact probability
`Pr_{x ← B_η}[r ∣ x] = (∑_{j : r ∣ (j - η)} C(2η, j)) / 4^η` is soundly bounded above by
`LWR.shortSecretNonUnitUpper q n k (some (.centeredBinomial η))` (with exact equality `= 1/2`
when `r = 2`, and unimodal neighbor-injection bound `≤ 1/2 + C(2η, η) / (2 · 4^η) < 1` when `r ≥ 3`)! -/
theorem shortSecretNonUnitUpper_centeredBinomial_sound {q n k η : ℕ}
    (hq : 2 ≤ q) (hη : 1 ≤ η) :
    let r := LWR.smallestPrimeFactor q
    (∑ j ∈ (Finset.range (2 * η + 1)).filter (fun j : ℕ => (r : ℤ) ∣ ((j : ℤ) - (η : ℤ))),
      (Nat.choose (2 * η) j : ℚ)) / ((4 ^ η : ℕ) : ℚ) ≤
    LWR.shortSecretNonUnitUpper q n k (some (.centeredBinomial η)) := by
  intro r
  have hr2 : 2 ≤ r := smallestPrimeFactor_ge_two hq
  have hsumAll : ∑ j ∈ Finset.range (2 * η + 1), Nat.choose (2 * η) j = 4 ^ η := by
    rw [Nat.sum_range_choose, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h4PosQ : (0 : ℚ) < ((4 ^ η : ℕ) : ℚ) := by
    exact_mod_cast Nat.pow_pos (by norm_num : 0 < 4)
  unfold LWR.shortSecretNonUnitUpper
  have hrDef : LWR.smallestPrimeFactor q = r := rfl
  rw [hrDef, ite_eq_right (show ¬ r < 2 by omega)]
  dsimp only
  rw [ite_eq_right (show ¬ (η == 0) = true by simp [beq_iff_eq]; omega)]
  set S : Finset ℕ := Finset.range (2 * η + 1)
  set M : Finset ℕ := S.filter (fun j : ℕ => (r : ℤ) ∣ ((j : ℤ) - (η : ℤ)))
  set Mc : Finset ℕ := S.filter (fun j : ℕ => ¬ (r : ℤ) ∣ ((j : ℤ) - (η : ℤ)))
  by_cases hrEq2 : r = 2
  · -- Case `r = 2`: alternating binomial sum `(1 + (-1))^{2η} = 0` proves `2 * ∑_{j ∈ M} C(2η, j) = 4^η`!
    rw [ite_eq_left (beq_iff_eq.mpr hrEq2)]
    have halt0 : ∑ j ∈ S, (-1 : ℤ) ^ (2 * η - j) * (Nat.choose (2 * η) j : ℤ) = 0 := by
      have h0 := add_pow (1 : ℤ) (-1 : ℤ) (2 * η)
      rw [add_neg_cancel, zero_pow (by omega : 2 * η ≠ 0)] at h0
      rw [h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [one_pow]
    have hsplitAll : (∑ j ∈ M, (Nat.choose (2 * η) j : ℤ)) +
        (∑ j ∈ Mc, (Nat.choose (2 * η) j : ℤ)) = ((4 ^ η : ℕ) : ℤ) := by
      dsimp only [M, Mc]
      rw [Finset.sum_filter_add_sum_filter_not S (fun j : ℕ => (r : ℤ) ∣ ((j : ℤ) - (η : ℤ)))]
      exact_mod_cast hsumAll
    have hsplitAlt : (∑ j ∈ M, (-1 : ℤ) ^ (2 * η - j) * (Nat.choose (2 * η) j : ℤ)) +
        (∑ j ∈ Mc, (-1 : ℤ) ^ (2 * η - j) * (Nat.choose (2 * η) j : ℤ)) = 0 := by
      rw [← halt0]
      dsimp only [M, Mc]
      exact Finset.sum_filter_add_sum_filter_not S
        (fun j : ℕ => (r : ℤ) ∣ ((j : ℤ) - (η : ℤ)))
        (fun j => (-1 : ℤ) ^ (2 * η - j) * (Nat.choose (2 * η) j : ℤ))
    have hsignEq : ∀ j ∈ S,
        ((-1 : ℤ) ^ (2 * η - j) = (if j % 2 = 0 then (1 : ℤ) else -1)) := by
      intro j hj
      have _hjLe : j ≤ 2 * η := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      by_cases hje : j % 2 = 0
      · rw [ite_eq_left hje]
        have hev : Even (2 * η - j) := ⟨(2 * η - j) / 2, by omega⟩
        exact hev.neg_one_pow
      · rw [ite_eq_right hje]
        have hod : Odd (2 * η - j) := ⟨(2 * η - j) / 2, by omega⟩
        exact hod.neg_one_pow
    have hdvd2Iff : ∀ j : ℕ, (r : ℤ) ∣ ((j : ℤ) - (η : ℤ)) ↔ j % 2 = η % 2 := by
      intro j
      rw [hrEq2]
      constructor
      · rintro ⟨c, hc⟩; omega
      · intro hmod
        refine ⟨((j : ℤ) - (η : ℤ)) / 2, ?_⟩
        omega
    have hMeqMc : ∑ j ∈ M, (Nat.choose (2 * η) j : ℤ) =
        ∑ j ∈ Mc, (Nat.choose (2 * η) j : ℤ) := by
      by_cases hηe : η % 2 = 0
      · have h1 : ∑ j ∈ M, (-1 : ℤ) ^ (2 * η - j) * (Nat.choose (2 * η) j : ℤ) =
            ∑ j ∈ M, (Nat.choose (2 * η) j : ℤ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          obtain ⟨hjS, hjd⟩ := Finset.mem_filter.mp hj
          have hjm : j % 2 = 0 := ((hdvd2Iff j).mp hjd).trans hηe
          rw [hsignEq j hjS, ite_eq_left hjm, one_mul]
        have h2 : ∑ j ∈ Mc, (-1 : ℤ) ^ (2 * η - j) * (Nat.choose (2 * η) j : ℤ) =
            -∑ j ∈ Mc, (Nat.choose (2 * η) j : ℤ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          obtain ⟨hjS, hjnd⟩ := Finset.mem_filter.mp hj
          have hjm : ¬ j % 2 = 0 := fun h => hjnd ((hdvd2Iff j).mpr (h.trans hηe.symm))
          rw [hsignEq j hjS, ite_eq_right hjm, neg_one_mul]
        rw [h1, h2] at hsplitAlt
        linarith
      · have h1 : ∑ j ∈ M, (-1 : ℤ) ^ (2 * η - j) * (Nat.choose (2 * η) j : ℤ) =
            -∑ j ∈ M, (Nat.choose (2 * η) j : ℤ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          obtain ⟨hjS, hjd⟩ := Finset.mem_filter.mp hj
          have hjm : ¬ j % 2 = 0 := by
            have := (hdvd2Iff j).mp hjd; omega
          rw [hsignEq j hjS, ite_eq_right hjm, neg_one_mul]
        have h2 : ∑ j ∈ Mc, (-1 : ℤ) ^ (2 * η - j) * (Nat.choose (2 * η) j : ℤ) =
            ∑ j ∈ Mc, (Nat.choose (2 * η) j : ℤ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          obtain ⟨hjS, hjnd⟩ := Finset.mem_filter.mp hj
          have hjm : j % 2 = 0 := by
            have hnot : j % 2 ≠ η % 2 := fun h => hjnd ((hdvd2Iff j).mpr h)
            omega
          rw [hsignEq j hjS, ite_eq_left hjm, one_mul]
        rw [h1, h2] at hsplitAlt
        linarith
    have h2MulZ : 2 * (∑ j ∈ M, (Nat.choose (2 * η) j : ℤ)) = ((4 ^ η : ℕ) : ℤ) := by linarith
    have h2MulQ : 2 * (∑ j ∈ M, (Nat.choose (2 * η) j : ℚ)) = ((4 ^ η : ℕ) : ℚ) := by
      exact_mod_cast h2MulZ
    rw [div_le_iff₀ h4PosQ]
    linarith
  · -- Case `r ≥ 3`: unimodal neighbor injection `φ(j) = if j < η then j + 1 else j - 1` on `M \ {η}`!
    rw [ite_eq_right (show ¬ (r == 2) = true by simp [beq_iff_eq, hrEq2]), choose_eq_natChoose]
    have hr3 : 3 ≤ r := by omega
    have hηMemM : η ∈ M :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨0, by simp⟩⟩
    set M' : Finset ℕ := M.erase η
    let φ (j : ℕ) : ℕ := if j < η then j + 1 else j - 1
    have hGap : ∀ j ∈ M', r ≤ if j < η then η - j else j - η := by
      intro j hj
      obtain ⟨hjNe, hjM⟩ := Finset.mem_erase.mp hj
      obtain ⟨_, ⟨c, hc⟩⟩ := Finset.mem_filter.mp hjM
      have hcNe0 : c ≠ 0 := by
        intro hc0; rw [hc0, mul_zero] at hc; omega
      by_cases hlt : j < η
      · rw [ite_eq_left hlt]
        have hcNeg : c ≤ -1 := by
          by_contra hge
          have hcPos : 1 ≤ c := by omega
          have h1 : (0 : ℤ) < (r : ℤ) * c := mul_pos (by omega) (by omega)
          omega
        have hgeZ : (r : ℤ) ≤ (η : ℤ) - (j : ℤ) := by
          have : (r : ℤ) * 1 ≤ (r : ℤ) * (-c) :=
            mul_le_mul_of_nonneg_left (by omega) (by omega)
          linarith
        omega
      · rw [ite_eq_right hlt]
        have hcPos : 1 ≤ c := by
          by_contra hle
          have hcNeg : c ≤ -1 := by omega
          have h1 : (r : ℤ) * c < 0 := mul_neg_of_pos_of_neg (by omega) (by omega)
          omega
        have hgeZ : (r : ℤ) ≤ (j : ℤ) - (η : ℤ) := by
          have : (r : ℤ) * 1 ≤ (r : ℤ) * c :=
            mul_le_mul_of_nonneg_left hcPos (by omega)
          linarith
        omega
    have hφDest : ∀ j ∈ M', φ j ∈ S.erase η ∧ φ j ∉ M' := by
      intro j hj
      have hgap := hGap j hj
      obtain ⟨_, hjM⟩ := Finset.mem_erase.mp hj
      obtain ⟨hjS, hjd⟩ := Finset.mem_filter.mp hjM
      have _hjLt : j < 2 * η + 1 := Finset.mem_range.mp hjS
      by_cases hlt : j < η
      · rw [ite_eq_left hlt] at hgap
        have hφEq : φ j = j + 1 := ite_eq_left hlt
        rw [hφEq]
        refine ⟨Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, fun hmem => ?_⟩
        obtain ⟨_, hj1M⟩ := Finset.mem_erase.mp hmem
        have hjd1 := (Finset.mem_filter.mp hj1M).2
        have hdvd1 : (r : ℤ) ∣ 1 := by
          have hsub := dvd_sub hjd1 hjd
          have heq1 : (((j + 1 : ℕ) : ℤ) - (η : ℤ)) - ((j : ℤ) - (η : ℤ)) = 1 := by push_cast; ring
          rwa [heq1] at hsub
        have hrLe1 : (r : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd1
        omega
      · rw [ite_eq_right hlt] at hgap
        have hφEq : φ j = j - 1 := ite_eq_right hlt
        rw [hφEq]
        refine ⟨Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, fun hmem => ?_⟩
        obtain ⟨_, hj1M⟩ := Finset.mem_erase.mp hmem
        have hjd1 := (Finset.mem_filter.mp hj1M).2
        have hdvd1 : (r : ℤ) ∣ 1 := by
          have hsub := dvd_sub hjd hjd1
          have hjPos : 1 ≤ j := by omega
          have heq1 : ((j : ℤ) - (η : ℤ)) - (((j - 1 : ℕ) : ℤ) - (η : ℤ)) = 1 := by
            rw [Nat.cast_sub hjPos, Nat.cast_one]; ring
          rwa [heq1] at hsub
        have hrLe1 : (r : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd1
        omega
    have hφInj : Set.InjOn φ M' := by
      intro j₁ hj₁ j₂ hj₂ hEq
      have hg₁ := hGap j₁ hj₁
      have hg₂ := hGap j₂ hj₂
      by_cases h1 : j₁ < η <;> by_cases h2 : j₂ < η
      · simp only [φ, h1, h2, ↓reduceIte] at hEq; omega
      · rw [ite_eq_left h1] at hg₁; rw [ite_eq_right h2] at hg₂
        simp only [φ, h1, h2, ↓reduceIte] at hEq; omega
      · rw [ite_eq_right h1] at hg₁; rw [ite_eq_left h2] at hg₂
        simp only [φ, h1, h2, ↓reduceIte] at hEq; omega
      · rw [ite_eq_right h1] at hg₁; rw [ite_eq_right h2] at hg₂
        simp only [φ, h1, h2, ↓reduceIte] at hEq; omega
    have hφChooseLe : ∀ j ∈ M', Nat.choose (2 * η) j ≤ Nat.choose (2 * η) (φ j) := by
      intro j hj
      have hgap := hGap j hj
      have hjLt : j < 2 * η + 1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).1
      by_cases hlt : j < η
      · simp only [φ, hlt, ↓reduceIte]
        have hrec := Nat.choose_succ_right_eq (2 * η) j
        have hmulLe : Nat.choose (2 * η) j * (j + 1) ≤ Nat.choose (2 * η) (j + 1) * (j + 1) := by
          rw [hrec]
          exact Nat.mul_le_mul_left _ (by omega)
        exact Nat.le_of_mul_le_mul_right hmulLe (Nat.succ_pos j)
      · rw [ite_eq_right hlt] at hgap
        simp only [φ, hlt, ↓reduceIte]
        have hjPos : 1 ≤ j := by omega
        have hrec := Nat.choose_succ_right_eq (2 * η) (j - 1)
        rw [Nat.sub_add_cancel hjPos] at hrec
        have hmulLe : Nat.choose (2 * η) j * j ≤ Nat.choose (2 * η) (j - 1) * j := by
          rw [hrec]
          exact Nat.mul_le_mul_left _ (by omega)
        exact Nat.le_of_mul_le_mul_right hmulLe (by omega : 0 < j)
    have hDisj : Disjoint M' (M'.image φ) := by
      rw [Finset.disjoint_right]
      intro x hxImg hxM'
      obtain ⟨j, hjM', rfl⟩ := Finset.mem_image.mp hxImg
      exact (hφDest j hjM').2 hxM'
    have hSubErase : M' ∪ M'.image φ ⊆ S.erase η := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxM' | hxImg
      · obtain ⟨hxNe, hxM⟩ := Finset.mem_erase.mp hxM'
        exact Finset.mem_erase.mpr ⟨hxNe, (Finset.mem_filter.mp hxM).1⟩
      · obtain ⟨j, hjM', rfl⟩ := Finset.mem_image.mp hxImg
        exact (hφDest j hjM').1
    have hSumM'Le : 2 * (∑ j ∈ M', Nat.choose (2 * η) j) ≤
        4 ^ η - Nat.choose (2 * η) η := by
      have h1 : ∑ j ∈ M', Nat.choose (2 * η) j ≤ ∑ j ∈ M', Nat.choose (2 * η) (φ j) :=
        Finset.sum_le_sum hφChooseLe
      have h2 : ∑ j ∈ M', Nat.choose (2 * η) (φ j) = ∑ x ∈ M'.image φ, Nat.choose (2 * η) x :=
        (Finset.sum_image hφInj).symm
      have h3 : (∑ x ∈ M', Nat.choose (2 * η) x) + (∑ x ∈ M'.image φ, Nat.choose (2 * η) x) ≤
          ∑ x ∈ S.erase η, Nat.choose (2 * η) x := by
        rw [← Finset.sum_union hDisj]
        exact Finset.sum_le_sum_of_subset hSubErase
      have h4 : Nat.choose (2 * η) η + ∑ x ∈ S.erase η, Nat.choose (2 * η) x = 4 ^ η := by
        rw [Finset.add_sum_erase S _ (Finset.mem_range.mpr (by omega)), hsumAll]
      omega
    have hSumMLe : 2 * (∑ j ∈ M, Nat.choose (2 * η) j) ≤ 4 ^ η + Nat.choose (2 * η) η := by
      have hsplitM : ∑ j ∈ M, Nat.choose (2 * η) j =
          Nat.choose (2 * η) η + ∑ j ∈ M', Nat.choose (2 * η) j :=
        (Finset.add_sum_erase M _ hηMemM).symm
      have hchLe4 : Nat.choose (2 * η) η ≤ 4 ^ η := by
        rw [← hsumAll]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      omega
    have hSumMQ : 2 * (∑ j ∈ M, (Nat.choose (2 * η) j : ℚ)) ≤
        ((4 ^ η : ℕ) : ℚ) + (Nat.choose (2 * η) η : ℚ) := by
      exact_mod_cast hSumMLe
    have hrhsEq : (1 / 2 : ℚ) + (Nat.choose (2 * η) η : ℚ) / (2 * ((4 ^ η : ℕ) : ℚ)) =
        (((4 ^ η : ℕ) : ℚ) + (Nat.choose (2 * η) η : ℚ)) / (2 * ((4 ^ η : ℕ) : ℚ)) := by
      field_simp [h4PosQ.ne']
    rw [hrhsEq, div_le_div_iff₀ h4PosQ (mul_pos two_pos h4PosQ)]
    nlinarith

/-! ### Wave 24 — Concrete Composed Finite-PMF Rényi LWR & Structured Module-LWR Transfer
    (Zero Abstract `P_LWR` / `Q_LWE` / `hTailcutG` / `hBadTail` Hypotheses!) -/

/-- **Concrete Ring-General Row-Repair Finite-PMF Rényi Transfer (`mlwr_rowRepair_concrete_pmf_renyi_transfer_closed`)**:
Defines the actual concrete uniform real LWR PMF `P_LWR` and concrete row-repair simulated LWE PMF
`Q_sim` on the finite secret-and-matrix state space `Ω = (Fin (k + 1) → R_q) × Matrix (Fin m) (Fin (k + 1)) R_q`,
proves **identically** that `∀ x ∈ G, Q_sim x = P_LWR x > 0` (via `mlwr_good_fiber_card` and the
exact tiling + row-repair bijection) and `∑_{x ∉ G} P_LWR(x) = (|{r : R_q // ¬ IsUnit r}| / |R_q|)^k`,
and composes directly with `translateSecurityBitsRenyi_conditional_tailcut_closed`! -/
theorem mlwr_rowRepair_concrete_pmf_renyi_transfer_closed
    {R_q R_p ErrIdx : Type*} [CommRing R_q] [Fintype R_q] [DecidableEq R_q]
    [DecidablePred (IsUnit : R_q → Prop)]
    [Fintype R_p] [DecidableEq R_p] [Fintype ErrIdx] [DecidableEq ErrIdx]
    [Nonempty R_q] [Nonempty R_p] [Nonempty ErrIdx]
    {m k : ℕ} (hk : 1 ≤ k)
    (roundFn : R_q → R_p) (scaleW : R_p → R_q) (errMap : ErrIdx → R_q)
    (hTilingBij : Function.Bijective (fun wi : R_p × ErrIdx => scaleW wi.1 - errMap wi.2))
    (_hTilingRound : ∀ w idx, roundFn (scaleW w - errMap idx) = w)
    (red : LWRReduction) (lweTargetBits orderA : ℚ) (prec : ℕ)
    {ε_LWE : ℝ}
    (hGuard : red.certGuard = true)
    (hOrder : 1 < orderA)
    (hNonUnitStat :
      ((Fintype.card {r : R_q // ¬ IsUnit r} : ℝ) / (Fintype.card R_q : ℝ)) ^ k ≤
        (2 : ℝ) ^ (-(red.statFloorLo : ℝ)))
    (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset ((Fin (k + 1) → R_q) × Matrix (Fin m) (Fin (k + 1)) R_q)) :
    let Ω := (Fin (k + 1) → R_q) × Matrix (Fin m) (Fin (k + 1)) R_q
    let S : Finset Ω := Finset.univ
    let G : Finset Ω := S.filter (fun x => ∃ j : Fin k, IsUnit (x.1 (Fin.castSucc j)))
    let P_LWR : Ω → ℝ := fun _ =>
      1 / ((Fintype.card (Fin (k + 1) → R_q) : ℝ) *
        (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ))
    let simMap :
        (Fin k → R_q) × Matrix (Fin m) (Fin k) R_q × (Fin m → ErrIdx) ×
          (Fin m → R_p) × (Fin k → R_q) → Ω :=
      fun t =>
        (mlwrRowRepairSecret t.1 t.2.2.2.2,
         mlwrRowRepairMatrix t.2.1
           ((fun i => scaleW (t.2.2.2.1 i)) - (t.2.1 *ᵥ t.1 + fun i => errMap (t.2.2.1 i)))
           t.2.2.2.2)
    let Q_sim : Ω → ℝ := fun x =>
      ((Finset.univ.filter (fun t => simMap t = x)).card : ℝ) /
        ((Fintype.card (Fin k → R_q) : ℝ) *
         (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ) *
         (Fintype.card (Fin m → ErrIdx) : ℝ) *
         (Fintype.card (Fin m → R_p) : ℝ) *
         (Fintype.card (Fin k → R_q) : ℝ))
    (∀ x ∈ G, Q_sim x = P_LWR x) ∧
    (∑ x ∈ S \ G, P_LWR x) =
      ((Fintype.card {r : R_q // ¬ IsUnit r} : ℝ) / (Fintype.card R_q : ℝ)) ^ k ∧
    ((∑ x ∈ E ∩ G, Q_sim x ≤
        (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ)) →
      ((∑ x ∈ E ∩ G, P_LWR x) ≤
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) ∧
      ((∑ x ∈ E, P_LWR x) ≤
        (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) +
          (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ)))) := by
  intro Ω S G P_LWR simMap Q_sim
  set qCard : ℕ := Fintype.card R_q
  have hqPos : 0 < qCard := Fintype.card_pos
  have hqRPos : (0 : ℝ) < (qCard : ℝ) := by exact_mod_cast hqPos
  have hCardTile : Fintype.card R_p * Fintype.card ErrIdx = qCard := by
    rw [← Fintype.card_prod]
    exact Fintype.card_of_bijective hTilingBij
  have hcardMat : ∀ a b : ℕ, Fintype.card (Matrix (Fin a) (Fin b) R_q) = qCard ^ (a * b) := by
    intro a b
    change Fintype.card (Fin a → Fin b → R_q) = qCard ^ (a * b)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
  have hNs : (Fintype.card (Fin k → R_q) : ℝ) = (qCard : ℝ) ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have hNs' : (Fintype.card (Fin (k + 1) → R_q) : ℝ) = (qCard : ℝ) ^ (k + 1) := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have hNA : (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ) = (qCard : ℝ) ^ (m * k) := by
    rw [hcardMat m k]; push_cast; rfl
  have hNA' : (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ) = (qCard : ℝ) ^ (m * (k + 1)) := by
    rw [hcardMat m (k + 1)]; push_cast; rfl
  have hNeNw : (Fintype.card (Fin m → ErrIdx) : ℝ) * (Fintype.card (Fin m → R_p) : ℝ) = (qCard : ℝ) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
    have : (Fintype.card ErrIdx) ^ m * (Fintype.card R_p) ^ m = qCard ^ m := by
      rw [← mul_pow, mul_comm, hCardTile]
    exact_mod_cast this
  -- 1. Prove exact pointwise equality `Q_sim x = P_LWR x` on EVERY good state `x ∈ G`!
  have hQeqP : ∀ x ∈ G, Q_sim x = P_LWR x := by
    intro x hx
    obtain ⟨_, hGood⟩ := Finset.mem_filter.mp hx
    set s0 : Fin k → R_q := fun j => x.1 (Fin.castSucc j)
    set sLast : R_q := x.1 (Fin.last k)
    have hx1Snoc : x.1 = Fin.snoc s0 sLast := by
      ext l; refine Fin.lastCases ?_ ?_ l <;> simp [s0, sLast]
    -- Bijection between `{t | simMap t = x}` and `{z : Fin k → R_q | 1 - z ⬝ᵥ s0 = sLast}`!
    have htileVec : Function.Bijective
        (fun wi : (Fin m → R_p) × (Fin m → ErrIdx) =>
          fun i : Fin m => scaleW (wi.1 i) - errMap (wi.2 i)) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨w₁, i₁⟩ ⟨w₂, i₂⟩ hEq
        have hpair : ∀ l : Fin m, (w₁ l, i₁ l) = (w₂ l, i₂ l) :=
          fun l => hTilingBij.1 (congrFun hEq l)
        exact Prod.ext (funext fun l => (Prod.mk.inj (hpair l)).1)
          (funext fun l => (Prod.mk.inj (hpair l)).2)
      · intro c'
        choose wiF hwf using fun l => hTilingBij.2 (c' l)
        exact ⟨(fun l => (wiF l).1, fun l => (wiF l).2), funext hwf⟩
    have hfiberEq : (Finset.univ.filter (fun t => simMap t = x)).card =
        (Finset.univ.filter (fun z : Fin k → R_q => 1 - z ⬝ᵥ s0 = sLast)).card := by
      refine Finset.card_bij (fun t _ => t.2.2.2.2) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        have hsec : mlwrRowRepairSecret t.1 t.2.2.2.2 = x.1 := congrArg Prod.fst ht
        have hsEq : t.1 = s0 := by
          ext j; have := congrFun hsec (Fin.castSucc j)
          simpa [mlwrRowRepairSecret, s0] using this
        have hlastEq : 1 - t.2.2.2.2 ⬝ᵥ t.1 = sLast := by
          have := congrFun hsec (Fin.last k)
          simpa [mlwrRowRepairSecret, sLast] using this
        rwa [hsEq] at hlastEq
      · intro t₁ ht₁ t₂ ht₂ hzEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        have hs1 : t₁.1 = s0 := by
          ext j; have := congrFun (congrArg Prod.fst ht₁) (Fin.castSucc j)
          simpa [simMap, mlwrRowRepairSecret, s0] using this
        have hs2 : t₂.1 = s0 := by
          ext j; have := congrFun (congrArg Prod.fst ht₂) (Fin.castSucc j)
          simpa [simMap, mlwrRowRepairSecret, s0] using this
        have hmat1 : mlwrRowRepairMatrix t₁.2.1
            ((fun i => scaleW (t₁.2.2.2.1 i)) - (t₁.2.1 *ᵥ s0 + fun i => errMap (t₁.2.2.1 i))) t₁.2.2.2.2 = x.2 := by
          rw [← hs1]; exact congrArg Prod.snd ht₁
        have hmat2 : mlwrRowRepairMatrix t₂.2.1
            ((fun i => scaleW (t₂.2.2.2.1 i)) - (t₂.2.1 *ᵥ s0 + fun i => errMap (t₂.2.2.1 i))) t₁.2.2.2.2 = x.2 := by
          rw [← hs2, hzEq]; exact congrArg Prod.snd ht₂
        -- Uniqueness of `(w, idx)` from `A' *ᵥ s' = scaleW w - errMap idx`!
        have hc1 : (fun i => scaleW (t₁.2.2.2.1 i) - errMap (t₁.2.2.1 i)) = x.2 *ᵥ mlwrRowRepairSecret s0 t₁.2.2.2.2 := by
          have hid := mlwr_ring_row_repair_identity t₁.2.1 s0 t₁.2.2.2.2
            (fun i => errMap (t₁.2.2.1 i)) (fun i => scaleW (t₁.2.2.2.1 i))
          dsimp only at hid
          change mlwrRowRepairMatrix t₁.2.1
              ((fun i => scaleW (t₁.2.2.2.1 i)) - (t₁.2.1 *ᵥ s0 + fun i => errMap (t₁.2.2.1 i)))
              t₁.2.2.2.2 *ᵥ mlwrRowRepairSecret s0 t₁.2.2.2.2 =
            (fun i => scaleW (t₁.2.2.2.1 i)) - (fun i => errMap (t₁.2.2.1 i)) at hid
          rw [hmat1] at hid
          exact hid.symm
        have hc2 : (fun i => scaleW (t₂.2.2.2.1 i) - errMap (t₂.2.2.1 i)) = x.2 *ᵥ mlwrRowRepairSecret s0 t₁.2.2.2.2 := by
          have hid := mlwr_ring_row_repair_identity t₂.2.1 s0 t₁.2.2.2.2
            (fun i => errMap (t₂.2.2.1 i)) (fun i => scaleW (t₂.2.2.2.1 i))
          dsimp only at hid
          change mlwrRowRepairMatrix t₂.2.1
              ((fun i => scaleW (t₂.2.2.2.1 i)) - (t₂.2.1 *ᵥ s0 + fun i => errMap (t₂.2.2.1 i)))
              t₁.2.2.2.2 *ᵥ mlwrRowRepairSecret s0 t₁.2.2.2.2 =
            (fun i => scaleW (t₂.2.2.2.1 i)) - (fun i => errMap (t₂.2.2.1 i)) at hid
          rw [hmat2] at hid
          exact hid.symm
        have hwiEq : ((t₁.2.2.2.1, t₁.2.2.1) : (Fin m → R_p) × (Fin m → ErrIdx)) = (t₂.2.2.2.1, t₂.2.2.1) :=
          htileVec.1 (hc1.trans hc2.symm)
        have hwEq : t₁.2.2.2.1 = t₂.2.2.2.1 := (Prod.mk.inj hwiEq).1
        have hiEq : t₁.2.2.1 = t₂.2.2.1 := (Prod.mk.inj hwiEq).2
        have hcColEq :
            (fun i => scaleW (t₁.2.2.2.1 i)) - (t₁.2.1 *ᵥ s0 + fun i => errMap (t₁.2.2.1 i)) =
            (fun i => scaleW (t₂.2.2.2.1 i)) - (t₂.2.1 *ᵥ s0 + fun i => errMap (t₂.2.2.1 i)) := by
          ext i
          have h1 := congrFun (congrFun hmat1 i) (Fin.last k)
          have h2 := congrFun (congrFun hmat2 i) (Fin.last k)
          simp only [mlwrRowRepairMatrix, Fin.snoc_last] at h1 h2
          exact h1.trans h2.symm
        have hAEq : t₁.2.1 = t₂.2.1 := by
          ext i j
          have h1 := congrFun (congrFun hmat1 i) (Fin.castSucc j)
          have h2 := congrFun (congrFun hmat2 i) (Fin.castSucc j)
          simp only [mlwrRowRepairMatrix, Fin.snoc_castSucc] at h1 h2
          have hci := congrFun hcColEq i
          rw [hci] at h1
          exact add_right_cancel (h1.trans h2.symm)
        rcases t₁ with ⟨a₁, b₁, c₁, d₁, e₁⟩
        rcases t₂ with ⟨a₂, b₂, c₂, d₂, e₂⟩
        dsimp only at hs1 hs2 hAEq hiEq hwEq hzEq
        rw [hs1, hs2, hAEq, hiEq, hwEq, hzEq]
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        -- Construct unique preimage `(s0, A, idx, w, z)` from `x.2`!
        let cCol : Fin m → R_q := fun i => x.2 i (Fin.last k)
        let A0 : Matrix (Fin m) (Fin k) R_q := fun i j => x.2 i (Fin.castSucc j) - cCol i * z j
        let c' : Fin m → R_q := x.2 *ᵥ x.1
        obtain ⟨⟨w0, idx0⟩, hwi0⟩ := htileVec.2 c'
        refine ⟨(s0, A0, idx0, w0, z), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsecEq : mlwrRowRepairSecret s0 z = x.1 := by
          rw [hx1Snoc]; unfold mlwrRowRepairSecret; rw [hz]
        have hcColId : (fun i => scaleW (w0 i)) - (A0 *ᵥ s0 + fun i => errMap (idx0 i)) = cCol := by
          ext i
          have hwiI : scaleW (w0 i) - errMap (idx0 i) = (x.2 *ᵥ x.1) i := congrFun hwi0 i
          have hdotA0 : (A0 *ᵥ s0) i = (x.2 *ᵥ x.1) i - cCol i := by
            have hA0mat : mlwrRowRepairMatrix A0 cCol z = x.2 := by
              ext r l
              refine Fin.lastCases ?_ ?_ l
              · simp [mlwrRowRepairMatrix, cCol]
              · intro j; simp [mlwrRowRepairMatrix, A0]
            have hprod : (x.2 *ᵥ x.1) i = (A0 *ᵥ s0) i + cCol i := by
              rw [← hA0mat, ← hsecEq]
              have hid := mlwr_ring_row_repair_identity A0 s0 z 0 (A0 *ᵥ s0 + cCol)
              dsimp only at hid
              change mlwrRowRepairMatrix A0 (A0 *ᵥ s0 + cCol - (A0 *ᵥ s0 + 0)) z *ᵥ
                mlwrRowRepairSecret s0 z = A0 *ᵥ s0 + cCol - 0 at hid
              have hsub : A0 *ᵥ s0 + cCol - (A0 *ᵥ s0 + 0) = cCol := by ext r; simp
              rw [hsub, sub_zero] at hid
              exact congrFun hid i
            rw [hprod]; ring
          simp only [Pi.sub_apply, Pi.add_apply]
          rw [hdotA0]
          have : scaleW (w0 i) - ((x.2 *ᵥ x.1) i - cCol i + errMap (idx0 i)) =
              (scaleW (w0 i) - errMap (idx0 i)) - (x.2 *ᵥ x.1) i + cCol i := by ring
          rw [this, hwiI]; ring
        have hmatEq : mlwrRowRepairMatrix A0
            ((fun i => scaleW (w0 i)) - (A0 *ᵥ s0 + fun i => errMap (idx0 i))) z = x.2 := by
          rw [hcColId]
          ext r l
          refine Fin.lastCases ?_ ?_ l
          · simp [mlwrRowRepairMatrix, cCol]
          · intro j; simp [mlwrRowRepairMatrix, A0]
        exact Prod.ext hsecEq hmatEq
    dsimp only [Q_sim, P_LWR]
    rw [hfiberEq, mlwr_good_fiber_card hGood sLast, hNs, hNs', hNA, hNA']
    have hmul : (qCard : ℝ) ^ k * (qCard : ℝ) ^ (m * k) *
        (Fintype.card (Fin m → ErrIdx) : ℝ) * (Fintype.card (Fin m → R_p) : ℝ) * (qCard : ℝ) ^ k =
        (qCard : ℝ) ^ (k - 1) * ((qCard : ℝ) ^ (k + 1) * (qCard : ℝ) ^ (m * (k + 1))) := by
      have h1 : (qCard : ℝ) ^ k * (qCard : ℝ) ^ (m * k) *
          (Fintype.card (Fin m → ErrIdx) : ℝ) * (Fintype.card (Fin m → R_p) : ℝ) * (qCard : ℝ) ^ k =
          ((Fintype.card (Fin m → ErrIdx) : ℝ) * (Fintype.card (Fin m → R_p) : ℝ)) *
            ((qCard : ℝ) ^ k * (qCard : ℝ) ^ k * (qCard : ℝ) ^ (m * k)) := by ring
      rw [h1, hNeNw]
      simp only [← pow_add]
      congr 1
      have : m + (k + k + m * k) = (k - 1) + ((k + 1) + m * (k + 1)) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      exact this
    rw [hmul, Nat.cast_pow]
    have hpowPos1 : (0 : ℝ) < (qCard : ℝ) ^ (k - 1) := pow_pos hqRPos _
    have hpowPos2 : (0 : ℝ) < (qCard : ℝ) ^ (k + 1) := pow_pos hqRPos _
    have hpowPos3 : (0 : ℝ) < (qCard : ℝ) ^ (m * (k + 1)) := pow_pos hqRPos _
    field_simp [hpowPos1.ne', hpowPos2.ne', hpowPos3.ne']
    rfl
  -- 2. Compute exact bad-key probability `∑_{x ∈ S \ G} P_LWR(x) = (|{r // ¬ IsUnit r}| / |R_q|)^k`!
  have hBadSum : ∑ x ∈ S \ G, P_LWR x =
      ((Fintype.card {r : R_q // ¬ IsUnit r} : ℝ) / (Fintype.card R_q : ℝ)) ^ k := by
    have hcardBad : (S \ G).card =
        (Fintype.card {r : R_q // ¬ IsUnit r}) ^ k * qCard *
          Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) := by
      have hsdiffEq : S \ G =
          Finset.univ.filter (fun x : Ω => ∀ j : Fin k, ¬ IsUnit (x.1 (Fin.castSucc j))) := by
        ext x; simp [S, G]
      rw [hsdiffEq, ← Fintype.card_subtype]
      have hbij : {x : Ω // ∀ j : Fin k, ¬ IsUnit (x.1 (Fin.castSucc j))} ≃
          ((Fin k → {r : R_q // ¬ IsUnit r}) × R_q) × Matrix (Fin m) (Fin (k + 1)) R_q :=
        { toFun := fun ⟨x, hx⟩ => ((fun j => ⟨x.1 (Fin.castSucc j), hx j⟩, x.1 (Fin.last k)), x.2)
          invFun := fun ⟨⟨sBad, sLast⟩, A'⟩ =>
            ⟨(Fin.snoc (fun j => (sBad j).1) sLast, A'), fun j => by simp [(sBad j).2]⟩
          left_inv := fun ⟨⟨s', A'⟩, _⟩ => by
            dsimp only
            apply Subtype.ext
            refine Prod.ext ?_ rfl
            funext l; refine Fin.lastCases ?_ ?_ l <;> simp
          right_inv := fun ⟨⟨sBad, sLast⟩, A'⟩ => by
            dsimp only
            refine Prod.ext (Prod.ext ?_ (by simp)) rfl
            funext j; apply Subtype.ext; simp }
      rw [Fintype.card_congr hbij, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    dsimp only [P_LWR]
    rw [Finset.sum_const, nsmul_eq_mul, hcardBad, hNs', hNA']
    rw [hcardMat m (k + 1)]
    push_cast
    have hpowPosA : (0 : ℝ) < (qCard : ℝ) ^ (m * (k + 1)) := pow_pos hqRPos _
    have hpowPosK : (0 : ℝ) < (qCard : ℝ) ^ k := pow_pos hqRPos _
    have hpowSplit : (qCard : ℝ) ^ (k + 1) = (qCard : ℝ) ^ k * (qCard : ℝ) := pow_succ (qCard : ℝ) k
    rw [hpowSplit, div_pow]
    field_simp [hqRPos.ne', hpowPosA.ne', hpowPosK.ne']
    rfl
  -- 3. Compose directly with `translateSecurityBitsRenyi_conditional_tailcut_closed`!
  refine ⟨hQeqP, hBadSum, fun hGameG => ?_⟩
  have hPpos : ∀ x : Ω, 0 < P_LWR x := fun _ => by
    dsimp only [P_LWR]; rw [hNs', hNA']; positivity
  have hSumPAll : ∑ x ∈ S, P_LWR x = 1 := by
    dsimp only [S, P_LWR]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    have hpos1 : (0 : ℝ) < (Fintype.card (Fin (k + 1) → R_q) : ℝ) := by rw [hNs']; positivity
    have hpos2 : (0 : ℝ) < (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ) := by rw [hNA']; positivity
    field_simp [hpos1.ne', hpos2.ne']
  have hSumPG : ∑ x ∈ G, P_LWR x ≤ 1 := by
    rw [← hSumPAll]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => (hPpos x).le)
  have hres := translateSecurityBitsRenyi_conditional_tailcut_closed (S := S) (G := G) (E := E)
    red lweTargetBits orderA prec (P_LWR := P_LWR) (Q_LWE := Q_sim) (ε_LWE := ε_LWE)
    hGuard hOrder (Finset.filter_subset _ _)
    (fun x _ => (hPpos x).le)
    (fun x hx => by rw [hQeqP x hx]; exact hPpos x)
    (fun x hx => by
      rw [hQeqP x hx]
      have hposδ : 0 ≤ (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by positivity
      nlinarith [hPpos x])
    hSumPG hε hLwe hGameG
  exact ⟨hres.1, hres.2 (Finset.subset_univ E) (hBadSum.symm ▸ hNonUnitStat)⟩

/-- **Concrete Zero-Hypothesis Finite-PMF Rényi Plain-LWR Transfer
(`reduceLWR_oneUnknown_renyi_pmf_transfer_closed`)**:
Composes `mlwr_rowRepair_concrete_pmf_renyi_transfer_closed` with `reduceLWR_oneUnknown_stat_bound`
over `ZMod q` (`q = (lwr.q / lwr.p) * lwr.p`) so ZERO abstract distribution hypotheses (`P_LWR`,
`Q_LWE`, `hQG`, `hTailcutG`, `hSumPG`, `hBadTail`) remain! -/
theorem reduceLWR_oneUnknown_renyi_pmf_transfer_closed
    {lwr : LWRParams} {m prec : ℕ} {lweTargetBits orderA : ℚ}
    [NeZero ((lwr.q / lwr.p) * lwr.p)] [NeZero lwr.p]
    [DecidablePred (IsUnit : ZMod ((lwr.q / lwr.p) * lwr.p) → Prop)]
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hn2 : 2 ≤ lwr.n)
    (hOrder : 1 < orderA)
    {ε_LWE : ℝ} (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset ((Fin ((lwr.n - 1) + 1) → ZMod ((lwr.q / lwr.p) * lwr.p)) ×
      Matrix (Fin m) (Fin ((lwr.n - 1) + 1)) (ZMod ((lwr.q / lwr.p) * lwr.p)))) :
    let n := lwr.n - 1
    let k := lwr.q / lwr.p
    let q := k * lwr.p
    let red := LWR.reduceLWR lwr .oneUnknown prec
    let Ω := (Fin (n + 1) → ZMod q) × Matrix (Fin m) (Fin (n + 1)) (ZMod q)
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin n, IsUnit (x.1 (Fin.castSucc j)))
    let P_LWR : Ω → ℝ := fun _ =>
      1 / ((Fintype.card (Fin (n + 1) → ZMod q) : ℝ) *
        (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ))
    let simMap :
        (Fin n → ZMod q) × Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → Fin k) ×
          (Fin m → ZMod lwr.p) × (Fin n → ZMod q) → Ω :=
      fun t =>
        (mlwrRowRepairSecret t.1 t.2.2.2.2,
         mlwrRowRepairMatrix t.2.1
           ((fun i => (k : ZMod q) * ((t.2.2.2.1 i).val : ZMod q)) -
             (t.2.1 *ᵥ t.1 + fun i => ((lwrRoundingErrorZ lwr.p lwr.offset (t.2.2.1 i) : ℤ) : ZMod q)))
           t.2.2.2.2)
    let Q_sim : Ω → ℝ := fun x =>
      ((Finset.univ.filter (fun t => simMap t = x)).card : ℝ) /
        ((Fintype.card (Fin n → ZMod q) : ℝ) *
         (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ) *
         (Fintype.card (Fin m → Fin k) : ℝ) *
         (Fintype.card (Fin m → ZMod lwr.p) : ℝ) *
         (Fintype.card (Fin n → ZMod q) : ℝ))
    (∑ x ∈ E ∩ G, Q_sim x ≤
      (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ)) →
    ((∑ x ∈ E ∩ G, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) ∧
    ((∑ x ∈ E, P_LWR x) ≤
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) +
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) := by
  intro n k q red Ω G P_LWR simMap Q_sim hGameG
  have hpPos : 0 < lwr.p := by omega
  have hkPos : 0 < k := Nat.div_pos hpq hpPos
  have hqEq : q = lwr.q := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)
  have hqPos : 0 < q := Nat.mul_pos hkPos hpPos
  have : Nonempty (Fin k) := ⟨⟨0, hkPos⟩⟩
  have ⟨_, hGuard, _, _, _, _, hStat⟩ := reduceLWR_oneUnknown_stat_bound (prec := prec) hp2 hpq hdvd hn2
  -- Prove exact tiling bijection & round identity on `ZMod q` via `lwr_tiling_bijective` & `lwr_tiling_round`!
  have hTilingBij : Function.Bijective (fun wi : ZMod lwr.p × Fin k =>
      (k : ZMod q) * ((wi.1).val : ZMod q) - ((lwrRoundingErrorZ lwr.p lwr.offset wi.2 : ℤ) : ZMod q)) := by
    have hEq : (fun wi : ZMod lwr.p × Fin k =>
        (k : ZMod q) * ((wi.1).val : ZMod q) - ((lwrRoundingErrorZ lwr.p lwr.offset wi.2 : ℤ) : ZMod q)) =
        lwrTilingMap k lwr.p lwr.offset := by
      funext wi
      unfold lwrTilingMap lwrRoundingErrorZ
      push_cast; ring
    rw [hEq]; exact lwr_tiling_bijective hkPos hpPos lwr.offset
  have hTilingRound : ∀ (w : ZMod lwr.p) (idx : Fin k),
      roundToZMod q lwr.p lwr.offset
        ((k : ZMod q) * ((w.val : ℕ) : ZMod q) -
          ((lwrRoundingErrorZ lwr.p lwr.offset idx : ℤ) : ZMod q)) = w := by
    intro w idx
    have hEq : (k : ZMod q) * ((w.val : ℕ) : ZMod q) -
        ((lwrRoundingErrorZ lwr.p lwr.offset idx : ℤ) : ZMod q) =
        (((k : ℤ) * (w.val : ℤ) - (lwr.offset / (lwr.p : ℤ) - (idx.val : ℤ)) : ℤ) : ZMod (k * lwr.p)) := by
      unfold lwrRoundingErrorZ; push_cast; ring
    rw [hEq]
    apply lwr_tiling_round hkPos hpPos lwr.offset w (lwr.offset / (lwr.p : ℤ) - (idx.val : ℤ))
    · have hi : (idx.val : ℤ) < (k : ℤ) := by exact_mod_cast idx.isLt
      linarith
    · have hi : (0 : ℤ) ≤ (idx.val : ℤ) := by exact_mod_cast Nat.zero_le idx.val
      linarith
  -- Non-unit fraction in `ZMod q` equals `1 - φ(q) / q`!
  have hNonUnitEq : (Fintype.card {r : ZMod q // ¬ IsUnit r} : ℝ) / (Fintype.card (ZMod q) : ℝ) =
      1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ) := by
    have hunitEquiv : {x : ZMod q // IsUnit x} ≃ (ZMod q)ˣ :=
      { toFun := fun ⟨x, hx⟩ => hx.unit
        invFun := fun u => ⟨(u : ZMod q), u.isUnit⟩
        left_inv := fun ⟨_, _⟩ => by ext; simp
        right_inv := fun u => Units.ext (by simp) }
    rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_congr hunitEquiv, ZMod.card_units_eq_totient,
        hqEq, Nat.cast_sub (Nat.totient_le lwr.q), sub_div,
        div_self (Nat.cast_ne_zero.mpr (by omega))]
  have hNonUnitStat :
      ((Fintype.card {r : ZMod q // ¬ IsUnit r} : ℝ) / (Fintype.card (ZMod q) : ℝ)) ^ n ≤
        (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
    rw [hNonUnitEq]; exact hStat
  exact (mlwr_rowRepair_concrete_pmf_renyi_transfer_closed (R_q := ZMod q) (R_p := ZMod lwr.p) (ErrIdx := Fin k)
    (m := m) (k := n) (by omega)
    (roundToZMod q lwr.p lwr.offset) (fun w => (k : ZMod q) * ((w.val : ℕ) : ZMod q))
    (fun idx => ((lwrRoundingErrorZ lwr.p lwr.offset idx : ℤ) : ZMod q))
    hTilingBij hTilingRound red lweTargetBits orderA prec hGuard hOrder hNonUnitStat hε hLwe E).2.2 hGameG

/-- **Concrete Zero-Hypothesis Finite-PMF Rényi Structured Module-LWR Transfer
(`reduceLWR_moduleOneUnknown_renyi_pmf_transfer_closed`)**:
Instantiates `mlwr_rowRepair_concrete_pmf_renyi_transfer_closed` on `.moduleOneUnknown` over ANY
finite commutative quotient ring `R_q` (e.g. `LWRNegacyclicRing lwr.q lwr.ringDegree`), composing
directly with `reduceLWR_moduleOneUnknown_stat_bound` and any of the ring non-unit density
theorems (`ringNonUnitFraction_two_pow_exact_nonunit_density`, `ringNonUnitFraction_ntt_prime_sound`,
`ringNonUnitFraction_coprime_ntt_sound`, `ringNonUnitFraction_multi_prime_ntt_sound`)! -/
theorem reduceLWR_moduleOneUnknown_renyi_pmf_transfer_closed
    {R_q R_p ErrIdx : Type*} [CommRing R_q] [Fintype R_q] [DecidableEq R_q]
    [DecidablePred (IsUnit : R_q → Prop)]
    [Fintype R_p] [DecidableEq R_p] [Fintype ErrIdx] [DecidableEq ErrIdx]
    [Nonempty R_q] [Nonempty R_p] [Nonempty ErrIdx]
    {lwr : LWRParams} {m prec : ℕ} {lweTargetBits orderA : ℚ}
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hN : 1 < lwr.ringDegree) (hk : 2 ≤ lwr.moduleRank)
    (hnEq : lwr.moduleRank * lwr.ringDegree = lwr.n)
    (hOrder : 1 < orderA)
    (roundFn : R_q → R_p) (scaleW : R_p → R_q) (errMap : ErrIdx → R_q)
    (hTilingBij : Function.Bijective (fun wi : R_p × ErrIdx => scaleW wi.1 - errMap wi.2))
    (hTilingRound : ∀ w idx, roundFn (scaleW w - errMap idx) = w)
    (hRingNonUnit :
      (Fintype.card {r : R_q // ¬ IsUnit r} : ℝ) / (Fintype.card R_q : ℝ) ≤
        (LWR.ringNonUnitFraction lwr.q lwr.ringDegree : ℝ))
    {ε_LWE : ℝ} (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset ((Fin ((lwr.moduleRank - 1) + 1) → R_q) ×
      Matrix (Fin m) (Fin ((lwr.moduleRank - 1) + 1)) R_q)) :
    let k := lwr.moduleRank - 1
    let red := LWR.reduceLWR lwr .moduleOneUnknown prec
    let Ω := (Fin (k + 1) → R_q) × Matrix (Fin m) (Fin (k + 1)) R_q
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin k, IsUnit (x.1 (Fin.castSucc j)))
    let P_LWR : Ω → ℝ := fun _ =>
      1 / ((Fintype.card (Fin (k + 1) → R_q) : ℝ) *
        (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ))
    let simMap :
        (Fin k → R_q) × Matrix (Fin m) (Fin k) R_q × (Fin m → ErrIdx) ×
          (Fin m → R_p) × (Fin k → R_q) → Ω :=
      fun t =>
        (mlwrRowRepairSecret t.1 t.2.2.2.2,
         mlwrRowRepairMatrix t.2.1
           ((fun i => scaleW (t.2.2.2.1 i)) - (t.2.1 *ᵥ t.1 + fun i => errMap (t.2.2.1 i)))
           t.2.2.2.2)
    let Q_sim : Ω → ℝ := fun x =>
      ((Finset.univ.filter (fun t => simMap t = x)).card : ℝ) /
        ((Fintype.card (Fin k → R_q) : ℝ) *
         (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ) *
         (Fintype.card (Fin m → ErrIdx) : ℝ) *
         (Fintype.card (Fin m → R_p) : ℝ) *
         (Fintype.card (Fin k → R_q) : ℝ))
    (∑ x ∈ E ∩ G, Q_sim x ≤
      (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ)) →
    ((∑ x ∈ E ∩ G, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) ∧
    ((∑ x ∈ E, P_LWR x) ≤
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) +
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) := by
  intro k red Ω G P_LWR simMap Q_sim hGameG
  have ⟨_, hGuard, _, _, _, _, _, hStat⟩ :=
    reduceLWR_moduleOneUnknown_stat_bound (prec := prec) hp2 hpq hdvd hN hk hnEq
  have hNonUnitStat :
      ((Fintype.card {r : R_q // ¬ IsUnit r} : ℝ) / (Fintype.card R_q : ℝ)) ^ k ≤
        (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
    have hpow := pow_le_pow_left₀ (by positivity) hRingNonUnit k
    exact le_trans hpow hStat
  exact (mlwr_rowRepair_concrete_pmf_renyi_transfer_closed (R_q := R_q) (R_p := R_p) (ErrIdx := ErrIdx)
    (m := m) (k := k) (by omega)
    roundFn scaleW errMap hTilingBij hTilingRound red lweTargetBits orderA prec
    hGuard hOrder hNonUnitStat hε hLwe E).2.2 hGameG

/-! ### Wave 25 — Concrete `LWRNegacyclicRing`, Theorem 5.1, Proposition 4.1, and Complete PMF Soundness -/

/-! #### 1. Concrete Negacyclic Quotient Ring `LWRNegacyclicRing q N` (`ℤ_q[X] / (X^N + 1)`) -/

/-- Concrete wrapper type packaging `(Fin N → ZMod q)` with negacyclic convolution multiplication
`lwrNegacyclicMul` as a bona fide `CommRing` representing `ℤ_q[X] / (X^N + 1)`. -/
@[ext]
structure LWRNegacyclicRing (q N : ℕ) where
  coeffs : Fin N → ZMod q

instance (q N : ℕ) : DecidableEq (LWRNegacyclicRing q N) := fun a b =>
  decidable_of_iff (a.coeffs = b.coeffs) ⟨fun h => LWRNegacyclicRing.ext h, fun h => congrArg LWRNegacyclicRing.coeffs h⟩

instance (q N : ℕ) [NeZero q] : Fintype (LWRNegacyclicRing q N) :=
  Fintype.ofEquiv (Fin N → ZMod q)
    { toFun := LWRNegacyclicRing.mk
      invFun := LWRNegacyclicRing.coeffs
      left_inv := fun _ => rfl
      right_inv := fun ⟨_⟩ => rfl }

instance (q N : ℕ) : Nonempty (LWRNegacyclicRing q N) := ⟨⟨0⟩⟩

instance (q N : ℕ) : Zero (LWRNegacyclicRing q N) := ⟨⟨0⟩⟩
instance (q N : ℕ) : One (LWRNegacyclicRing q N) := ⟨⟨lwrNegacyclicId (ZMod q) N⟩⟩
instance (q N : ℕ) : Add (LWRNegacyclicRing q N) := ⟨fun a b => ⟨a.coeffs + b.coeffs⟩⟩
instance (q N : ℕ) : Neg (LWRNegacyclicRing q N) := ⟨fun a => ⟨-a.coeffs⟩⟩
instance (q N : ℕ) : Sub (LWRNegacyclicRing q N) := ⟨fun a b => ⟨a.coeffs - b.coeffs⟩⟩
instance (q N : ℕ) : Mul (LWRNegacyclicRing q N) := ⟨fun a b => ⟨lwrNegacyclicMul a.coeffs b.coeffs⟩⟩

instance (q N : ℕ) : CommRing (LWRNegacyclicRing q N) where
  add := (· + ·)
  add_assoc a b c := LWRNegacyclicRing.ext (add_assoc a.coeffs b.coeffs c.coeffs)
  zero := 0
  zero_add a := LWRNegacyclicRing.ext (zero_add a.coeffs)
  add_zero a := LWRNegacyclicRing.ext (add_zero a.coeffs)
  nsmul := fun n a => ⟨n • a.coeffs⟩
  nsmul_zero a := LWRNegacyclicRing.ext (zero_nsmul a.coeffs)
  nsmul_succ n a := LWRNegacyclicRing.ext (succ_nsmul a.coeffs n)
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := LWRNegacyclicRing.ext (sub_eq_add_neg a.coeffs b.coeffs)
  zsmul := zsmulRec
  neg_add_cancel a := LWRNegacyclicRing.ext (neg_add_cancel a.coeffs)
  add_comm a b := LWRNegacyclicRing.ext (add_comm a.coeffs b.coeffs)
  mul := (· * ·)
  mul_assoc a b c := LWRNegacyclicRing.ext (lwrNegacyclicMul_assoc a.coeffs b.coeffs c.coeffs)
  one := 1
  one_mul a := LWRNegacyclicRing.ext (id_lwrNegacyclicMul a.coeffs)
  mul_one a := LWRNegacyclicRing.ext (lwrNegacyclicMul_id a.coeffs)
  left_distrib a b c := LWRNegacyclicRing.ext (lwrNegacyclicMul_add a.coeffs b.coeffs c.coeffs)
  right_distrib a b c := LWRNegacyclicRing.ext (add_lwrNegacyclicMul a.coeffs b.coeffs c.coeffs)
  zero_mul a := LWRNegacyclicRing.ext (by
    change lwrNegacyclicMul 0 a.coeffs = 0
    rw [lwrNegacyclicMul_comm, lwrNegacyclicMul_zero])
  mul_zero a := LWRNegacyclicRing.ext (lwrNegacyclicMul_zero a.coeffs)
  mul_comm a b := LWRNegacyclicRing.ext (lwrNegacyclicMul_comm a.coeffs b.coeffs)

/-- Additive isomorphism `LWRNegacyclicRing q N ≃+ (Fin N → ZMod q)`. -/
def LWRNegacyclicRing.coeffEquiv (q N : ℕ) : LWRNegacyclicRing q N ≃+ (Fin N → ZMod q) where
  toFun := LWRNegacyclicRing.coeffs
  invFun := LWRNegacyclicRing.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl

/-- Unit characterization in `LWRNegacyclicRing q N` matches `lwrNegacyclicMul`. -/
theorem LWRNegacyclicRing.isUnit_iff {q N : ℕ} (x : LWRNegacyclicRing q N) :
    IsUnit x ↔ ∃ g : Fin N → ZMod q, lwrNegacyclicMul x.coeffs g = lwrNegacyclicId (ZMod q) N := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨(u⁻¹ : (LWRNegacyclicRing q N)ˣ).val.coeffs, ?_⟩
    exact congrArg LWRNegacyclicRing.coeffs u.mul_inv
  · rintro ⟨g, hfg⟩
    have hgf : lwrNegacyclicMul g x.coeffs = lwrNegacyclicId (ZMod q) N := by
      rwa [lwrNegacyclicMul_comm]
    exact ⟨⟨x, ⟨g⟩, LWRNegacyclicRing.ext hfg, LWRNegacyclicRing.ext hgf⟩, rfl⟩

/-- Exact non-unit density of `LWRNegacyclicRing (2 ^ e) (2 ^ r)` (`e ≥ 1, r ≥ 1`):
`(|{x : LWRNegacyclicRing (2^e) (2^r) // ¬ IsUnit x}| : ℝ) / |LWRNegacyclicRing (2^e) (2^r)| = LWR.ringNonUnitFraction (2^e) (2^r)`! -/
theorem LWRNegacyclicRing.nonunit_density_two_pow {e r : ℕ} (he : 1 ≤ e) (hr : 1 ≤ r)
    [NeZero (2 ^ e)] [DecidablePred (IsUnit : LWRNegacyclicRing (2 ^ e) (2 ^ r) → Prop)] :
    (Fintype.card {x : LWRNegacyclicRing (2 ^ e) (2 ^ r) // ¬ IsUnit x} : ℝ) /
      (Fintype.card (LWRNegacyclicRing (2 ^ e) (2 ^ r)) : ℝ) =
    (LWR.ringNonUnitFraction (2 ^ e) (2 ^ r) : ℝ) := by
  have hQ := (ringNonUnitFraction_two_pow_exact_nonunit_density he hr).2
  have hcardAll : Fintype.card (LWRNegacyclicRing (2 ^ e) (2 ^ r)) =
      Fintype.card (Fin (2 ^ r) → ZMod (2 ^ e)) :=
    Fintype.card_congr (LWRNegacyclicRing.coeffEquiv (2 ^ e) (2 ^ r)).toEquiv
  have hcardNonUnit : Fintype.card {x : LWRNegacyclicRing (2 ^ e) (2 ^ r) // ¬ IsUnit x} =
      Nat.card {f : Fin (2 ^ r) → ZMod (2 ^ e) //
        ¬ ∃ g : Fin (2 ^ r) → ZMod (2 ^ e), lwrNegacyclicMul f g = lwrNegacyclicId (ZMod (2 ^ e)) (2 ^ r)} := by
    classical
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨x.coeffs, fun h => hx ((LWRNegacyclicRing.isUnit_iff x).mpr h)⟩
        invFun := fun ⟨f, hf⟩ => ⟨⟨f⟩, fun h => hf ((LWRNegacyclicRing.isUnit_iff ⟨f⟩).mp h)⟩
        left_inv := fun ⟨⟨_⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hcardNonUnit, hcardAll]
  have hR : (((Nat.card {f : Fin (2 ^ r) → ZMod (2 ^ e) //
      ¬ ∃ g : Fin (2 ^ r) → ZMod (2 ^ e), lwrNegacyclicMul f g = lwrNegacyclicId (ZMod (2 ^ e)) (2 ^ r)} : ℚ) /
      (Fintype.card (Fin (2 ^ r) → ZMod (2 ^ e)) : ℚ) : ℚ) : ℝ) =
      (LWR.ringNonUnitFraction (2 ^ e) (2 ^ r) : ℝ) := by
    exact_mod_cast hQ
  simpa only [Rat.cast_div, Rat.cast_natCast] using hR

/-- Exact coefficient-wise tiling bijection and rounding recovery on `LWRNegacyclicRing q N`
whenever `q = mult * p` (`0 < mult`, `0 < p`). -/
theorem LWRNegacyclicRing.tiling_bijective {q mult p N : ℕ}
    (hq : q = mult * p) (hmult : 0 < mult) (hp : 0 < p) (o : ℤ) :
    let roundFn (x : LWRNegacyclicRing q N) : Fin N → ZMod p :=
      fun j => roundToZMod q p o (x.coeffs j)
    let scaleW (w : Fin N → ZMod p) : LWRNegacyclicRing q N :=
      ⟨fun j => (mult : ZMod q) * ((w j).val : ZMod q)⟩
    let errMap (idx : Fin N → Fin mult) : LWRNegacyclicRing q N :=
      ⟨fun j => ((lwrRoundingErrorZ p o (idx j) : ℤ) : ZMod q)⟩
    Function.Bijective (fun wi : (Fin N → ZMod p) × (Fin N → Fin mult) =>
      scaleW wi.1 - errMap wi.2) ∧
    ∀ (w : Fin N → ZMod p) (idx : Fin N → Fin mult), roundFn (scaleW w - errMap idx) = w := by
  subst hq
  exact mlwr_coeff_tiling_bijective hmult hp o (LWRNegacyclicRing.coeffEquiv (mult * p) N)

/-- **Complete Assumption-Free Finite-PMF Module-LWR Security Transfer
(`reduceLWR_moduleOneUnknown_pmf_transfer_closed`)**:
Composes `mlwr_module_pmf_game_hybrid_reduction` directly with `reduceLWR_moduleOneUnknown_transfer_closed`
(eliminating `hModRed` and `hLeOne`) over ANY finite commutative ring `R_q`! -/
theorem reduceLWR_moduleOneUnknown_pmf_transfer_closed
    {R_q R_p ErrIdx : Type*} [CommRing R_q] [Fintype R_q] [DecidableEq R_q]
    [DecidablePred (IsUnit : R_q → Prop)] [Fintype R_p] [Fintype ErrIdx]
    {lwr : LWRParams} {m prec : ℕ} {lweTargetBits : ℚ}
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hN : 1 < lwr.ringDegree) (hk : 2 ≤ lwr.moduleRank)
    (hnEq : lwr.moduleRank * lwr.ringDegree = lwr.n)
    (roundFn : R_q → R_p) (scaleW : R_p → R_q) (errMap : ErrIdx → R_q)
    (hTilingBij : Function.Bijective (fun wi : R_p × ErrIdx => scaleW wi.1 - errMap wi.2))
    (hTilingRound : ∀ w idx, roundFn (scaleW w - errMap idx) = w)
    (hRingNonUnit :
      (Fintype.card {r : R_q // ¬ IsUnit r} : ℝ) / (Fintype.card R_q : ℝ) ≤
        (LWR.ringNonUnitFraction lwr.q lwr.ringDegree : ℝ))
    (D : (Matrix (Fin m) (Fin ((lwr.moduleRank - 1) + 1)) R_q × (Fin m → R_p)) → ℝ)
    (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∀ x, D x ≤ 1) :
    let k := lwr.moduleRank - 1
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → R_q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → R_p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → ErrIdx) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin k → R_q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (k + 1) → R_q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin k) R_q) (b : Fin m → R_q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
        D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w)
    let Exp_MLWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ s' : Fin (k + 1) → R_q,
        D (A', fun i => roundFn ((A' *ᵥ s') i))
    let Exp_MLWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ w : Fin m → R_p,
        D (A', w)
    let Exp_MLWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ s : Fin k → R_q,
        ∑ idx : Fin m → ErrIdx,
          D_red A (A *ᵥ s + fun i => errMap (idx i))
    let Exp_MLWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ b : Fin m → R_q,
        D_red A b
    (|Exp_MLWE_Real - Exp_MLWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_MLWR_Real - Exp_MLWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits (LWR.reduceLWR lwr .moduleOneUnknown prec)
        (Interval.point lweTargetBits) prec).lo : ℝ))) := by
  intro k N_A N_A' N_b N_w N_e N_s N_s' D_red Exp_MLWR_Real Exp_MLWR_Unif Exp_MLWE_Real Exp_MLWE_Unif hLwe
  have hPmfAll := mlwr_module_pmf_game_hybrid_reduction
    roundFn scaleW errMap hTilingBij hTilingRound D hD0 hD1
  have hUnifEq : Exp_MLWE_Unif = Exp_MLWR_Unif := hPmfAll.1
  have hRealAbs : |Exp_MLWR_Real - Exp_MLWE_Real| ≤
      (((Fintype.card {x : R_q // ¬ IsUnit x} : ℝ) / (Fintype.card R_q : ℝ)) ^ k) := hPmfAll.2.1
  have hPow : ((Fintype.card {x : R_q // ¬ IsUnit x} : ℝ) / (Fintype.card R_q : ℝ)) ^ k ≤
      ((LWR.ringNonUnitFraction lwr.q lwr.ringDegree : ℚ) : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) hRingNonUnit k
  have hModRed : |Exp_MLWR_Real - Exp_MLWR_Unif| ≤
      |Exp_MLWE_Real - Exp_MLWE_Unif| +
        ((LWR.ringNonUnitFraction lwr.q lwr.ringDegree : ℚ) : ℝ) ^ (lwr.moduleRank - 1) := by
    have htri : |Exp_MLWR_Real - Exp_MLWR_Unif| ≤ |Exp_MLWR_Real - Exp_MLWE_Real| + |Exp_MLWE_Real - Exp_MLWE_Unif| := by
      rw [← hUnifEq]; exact abs_sub_le Exp_MLWR_Real Exp_MLWE_Real Exp_MLWE_Unif
    linarith [hRealAbs, hPow]
  have _ : Nonempty R_q := ⟨0⟩
  obtain ⟨⟨w₀, _⟩, _⟩ := hTilingBij.2 (0 : R_q)
  have _ : Nonempty R_p := ⟨w₀⟩
  have hNA'Pos : 0 < N_A' := by
    dsimp only [N_A']; exact_mod_cast (Fintype.card_pos (α := Matrix (Fin m) (Fin (k + 1)) R_q))
  have hNs'Pos : 0 < N_s' := by
    dsimp only [N_s']; exact_mod_cast (Fintype.card_pos (α := Fin (k + 1) → R_q))
  have hNwPos : 0 < N_w := by
    dsimp only [N_w]; exact_mod_cast (Fintype.card_pos (α := Fin m → R_p))
  have hRealNn : 0 ≤ Exp_MLWR_Real :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hD0 _)
  have hRealLe1 : Exp_MLWR_Real ≤ 1 := by
    dsimp only [Exp_MLWR_Real]
    have hle : ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ s' : Fin (k + 1) → R_q,
        D (A', fun i => roundFn ((A' *ᵥ s') i)) ≤
        ∑ _A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ _s' : Fin (k + 1) → R_q, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hD1 _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle
    calc (1 / (N_A' * N_s')) * _ ≤ (1 / (N_A' * N_s')) * (N_A' * N_s') :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by field_simp [hNA'Pos.ne', hNs'Pos.ne']
  have hUnifNn : 0 ≤ Exp_MLWR_Unif :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hD0 _)
  have hUnifLe1 : Exp_MLWR_Unif ≤ 1 := by
    dsimp only [Exp_MLWR_Unif]
    have hle : ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ w : Fin m → R_p, D (A', w) ≤
        ∑ _A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ _w : Fin m → R_p, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hD1 _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle
    calc (1 / (N_A' * N_w)) * _ ≤ (1 / (N_A' * N_w)) * (N_A' * N_w) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by field_simp [hNA'Pos.ne', hNwPos.ne']
  have hLeOne : |Exp_MLWR_Real - Exp_MLWR_Unif| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact reduceLWR_moduleOneUnknown_transfer_closed hp2 hpq hdvd hN hk hnEq hLwe hModRed hLeOne

/-- **Concrete Negacyclic Module-LWR PMF Transfer on `LWRNegacyclicRing lwr.q lwr.ringDegree`**
(general `q = mult * p`, discharging `hTilingBij` and `hTilingRound` automatically). -/
theorem reduceLWR_moduleOneUnknown_negacyclic_pmf_transfer_closed
    {lwr : LWRParams} {m prec : ℕ} {lweTargetBits : ℚ}
    [NeZero lwr.q] [NeZero lwr.p]
    [DecidablePred (IsUnit : LWRNegacyclicRing lwr.q lwr.ringDegree → Prop)]
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hN : 1 < lwr.ringDegree) (hk : 2 ≤ lwr.moduleRank)
    (hnEq : lwr.moduleRank * lwr.ringDegree = lwr.n)
    (hRingNonUnit :
      (Fintype.card {r : LWRNegacyclicRing lwr.q lwr.ringDegree // ¬ IsUnit r} : ℝ) /
        (Fintype.card (LWRNegacyclicRing lwr.q lwr.ringDegree) : ℝ) ≤
        (LWR.ringNonUnitFraction lwr.q lwr.ringDegree : ℝ))
    (D : (Matrix (Fin m) (Fin ((lwr.moduleRank - 1) + 1)) (LWRNegacyclicRing lwr.q lwr.ringDegree) ×
      (Fin m → Fin lwr.ringDegree → ZMod lwr.p)) → ℝ)
    (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∀ x, D x ≤ 1) :
    let R_q := LWRNegacyclicRing lwr.q lwr.ringDegree
    let R_p := Fin lwr.ringDegree → ZMod lwr.p
    let mult := lwr.q / lwr.p
    let ErrIdx := Fin lwr.ringDegree → Fin mult
    let k := lwr.moduleRank - 1
    let roundFn (x : R_q) : R_p := fun j => roundToZMod lwr.q lwr.p lwr.offset (x.coeffs j)
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod lwr.q) * ((w j).val : ZMod lwr.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ lwr.p lwr.offset (idx j) : ℤ) : ZMod lwr.q)⟩
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → R_q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → R_p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → ErrIdx) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin k → R_q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (k + 1) → R_q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin k) R_q) (b : Fin m → R_q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
        D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w)
    let Exp_MLWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ s' : Fin (k + 1) → R_q,
        D (A', fun i => roundFn ((A' *ᵥ s') i))
    let Exp_MLWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ w : Fin m → R_p,
        D (A', w)
    let Exp_MLWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ s : Fin k → R_q,
        ∑ idx : Fin m → ErrIdx,
          D_red A (A *ᵥ s + fun i => errMap (idx i))
    let Exp_MLWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ b : Fin m → R_q,
        D_red A b
    (|Exp_MLWE_Real - Exp_MLWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_MLWR_Real - Exp_MLWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits (LWR.reduceLWR lwr .moduleOneUnknown prec)
        (Interval.point lweTargetBits) prec).lo : ℝ))) := by
  intro R_q R_p mult ErrIdx k roundFn scaleW errMap N_A N_A' N_b N_w N_e N_s N_s'
    D_red Exp_MLWR_Real Exp_MLWR_Unif Exp_MLWE_Real Exp_MLWE_Unif hLwe
  have hpPos : 0 < lwr.p := by omega
  have hmultPos : 0 < mult := Nat.div_pos hpq hpPos
  have hqEq : lwr.q = mult * lwr.p :=
    (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)).symm
  obtain ⟨hTilingBij, hTilingRound⟩ :=
    LWRNegacyclicRing.tiling_bijective (N := lwr.ringDegree) hqEq hmultPos hpPos lwr.offset
  exact reduceLWR_moduleOneUnknown_pmf_transfer_closed
    hp2 hpq hdvd hN hk hnEq roundFn scaleW errMap hTilingBij hTilingRound hRingNonUnit D hD0 hD1 hLwe

/-- **Zero-Hypothesis Concrete Power-of-2 Module-LWR PMF Transfer
(`reduceLWR_moduleOneUnknown_two_pow_pmf_transfer_closed`)**:
Instantiates `.moduleOneUnknown` on `LWRNegacyclicRing (2 ^ e) (2 ^ r)` (e.g. Saber, LightSaber,
FireSaber, power-of-2 FHE), discharging BOTH the ring tiling bijection AND the exact `1/2`
ring non-unit density directly from `ringNonUnitFraction_two_pow_exact_nonunit_density`! -/
theorem reduceLWR_moduleOneUnknown_two_pow_pmf_transfer_closed
    {lwr : LWRParams} {e r m prec : ℕ} {lweTargetBits : ℚ}
    (he : 1 ≤ e) (hr : 1 ≤ r)
    (hqPow : lwr.q = 2 ^ e) (hNPow : lwr.ringDegree = 2 ^ r)
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hk : 2 ≤ lwr.moduleRank)
    (hnEq : lwr.moduleRank * lwr.ringDegree = lwr.n)
    [NeZero lwr.q] [NeZero lwr.p]
    [DecidablePred (IsUnit : LWRNegacyclicRing lwr.q lwr.ringDegree → Prop)]
    (D : (Matrix (Fin m) (Fin ((lwr.moduleRank - 1) + 1)) (LWRNegacyclicRing lwr.q lwr.ringDegree) ×
      (Fin m → Fin lwr.ringDegree → ZMod lwr.p)) → ℝ)
    (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∀ x, D x ≤ 1) :
    let R_q := LWRNegacyclicRing lwr.q lwr.ringDegree
    let R_p := Fin lwr.ringDegree → ZMod lwr.p
    let mult := lwr.q / lwr.p
    let ErrIdx := Fin lwr.ringDegree → Fin mult
    let k := lwr.moduleRank - 1
    let roundFn (x : R_q) : R_p := fun j => roundToZMod lwr.q lwr.p lwr.offset (x.coeffs j)
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod lwr.q) * ((w j).val : ZMod lwr.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ lwr.p lwr.offset (idx j) : ℤ) : ZMod lwr.q)⟩
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → R_q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → R_p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → ErrIdx) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin k → R_q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (k + 1) → R_q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin k) R_q) (b : Fin m → R_q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
        D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w)
    let Exp_MLWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ s' : Fin (k + 1) → R_q,
        D (A', fun i => roundFn ((A' *ᵥ s') i))
    let Exp_MLWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ w : Fin m → R_p,
        D (A', w)
    let Exp_MLWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ s : Fin k → R_q,
        ∑ idx : Fin m → ErrIdx,
          D_red A (A *ᵥ s + fun i => errMap (idx i))
    let Exp_MLWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ b : Fin m → R_q,
        D_red A b
    (|Exp_MLWE_Real - Exp_MLWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_MLWR_Real - Exp_MLWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits (LWR.reduceLWR lwr .moduleOneUnknown prec)
        (Interval.point lweTargetBits) prec).lo : ℝ))) := by
  have hN : 1 < lwr.ringDegree := by
    rw [hNPow]
    have : 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hr
    omega
  have hRingNonUnit :
      (Fintype.card {x : LWRNegacyclicRing lwr.q lwr.ringDegree // ¬ IsUnit x} : ℝ) /
        (Fintype.card (LWRNegacyclicRing lwr.q lwr.ringDegree) : ℝ) ≤
        (LWR.ringNonUnitFraction lwr.q lwr.ringDegree : ℝ) := by
    cases lwr with
    | mk n q p m_opt offset xs addedNoise ringDegree moduleRank tag =>
      dsimp only at hqPow hNPow ⊢
      subst hqPow; subst hNPow
      exact (LWRNegacyclicRing.nonunit_density_two_pow he hr).le
  exact reduceLWR_moduleOneUnknown_negacyclic_pmf_transfer_closed
    hp2 hpq hdvd hN hk hnEq hRingNonUnit D hD0 hD1

/-- **Concrete General-Modulus Negacyclic Module-LWR Rényi PMF Transfer
(`reduceLWR_moduleOneUnknown_negacyclic_renyi_pmf_transfer_closed`)**:
Instantiates `reduceLWR_moduleOneUnknown_renyi_pmf_transfer_closed` on
`LWRNegacyclicRing lwr.q lwr.ringDegree` for arbitrary `q = mult * p` (including single NTT primes
and multi-prime RNS moduli such as `MLWR_RNS_FHE`), discharging BOTH `hTilingBij` and `hTilingRound`
automatically and leaving only `hRingNonUnit`! -/
theorem reduceLWR_moduleOneUnknown_negacyclic_renyi_pmf_transfer_closed
    {lwr : LWRParams} {m prec : ℕ} {lweTargetBits orderA : ℚ}
    [NeZero lwr.q] [NeZero lwr.p]
    [DecidablePred (IsUnit : LWRNegacyclicRing lwr.q lwr.ringDegree → Prop)]
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hN : 1 < lwr.ringDegree) (hk : 2 ≤ lwr.moduleRank)
    (hnEq : lwr.moduleRank * lwr.ringDegree = lwr.n)
    (hOrder : 1 < orderA)
    (hRingNonUnit :
      (Fintype.card {r : LWRNegacyclicRing lwr.q lwr.ringDegree // ¬ IsUnit r} : ℝ) /
        (Fintype.card (LWRNegacyclicRing lwr.q lwr.ringDegree) : ℝ) ≤
        (LWR.ringNonUnitFraction lwr.q lwr.ringDegree : ℝ))
    {ε_LWE : ℝ} (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset ((Fin ((lwr.moduleRank - 1) + 1) → LWRNegacyclicRing lwr.q lwr.ringDegree) ×
      Matrix (Fin m) (Fin ((lwr.moduleRank - 1) + 1)) (LWRNegacyclicRing lwr.q lwr.ringDegree))) :
    let R_q := LWRNegacyclicRing lwr.q lwr.ringDegree
    let R_p := Fin lwr.ringDegree → ZMod lwr.p
    let mult := lwr.q / lwr.p
    let ErrIdx := Fin lwr.ringDegree → Fin mult
    let k := lwr.moduleRank - 1
    let red := LWR.reduceLWR lwr .moduleOneUnknown prec
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod lwr.q) * ((w j).val : ZMod lwr.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ lwr.p lwr.offset (idx j) : ℤ) : ZMod lwr.q)⟩
    let Ω := (Fin (k + 1) → R_q) × Matrix (Fin m) (Fin (k + 1)) R_q
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin k, IsUnit (x.1 (Fin.castSucc j)))
    let P_LWR : Ω → ℝ := fun _ =>
      1 / ((Fintype.card (Fin (k + 1) → R_q) : ℝ) *
        (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ))
    let simMap :
        (Fin k → R_q) × Matrix (Fin m) (Fin k) R_q × (Fin m → ErrIdx) ×
          (Fin m → R_p) × (Fin k → R_q) → Ω :=
      fun t =>
        (mlwrRowRepairSecret t.1 t.2.2.2.2,
         mlwrRowRepairMatrix t.2.1
           ((fun i => scaleW (t.2.2.2.1 i)) - (t.2.1 *ᵥ t.1 + fun i => errMap (t.2.2.1 i)))
           t.2.2.2.2)
    let Q_sim : Ω → ℝ := fun x =>
      ((Finset.univ.filter (fun t => simMap t = x)).card : ℝ) /
        ((Fintype.card (Fin k → R_q) : ℝ) *
         (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ) *
         (Fintype.card (Fin m → ErrIdx) : ℝ) *
         (Fintype.card (Fin m → R_p) : ℝ) *
         (Fintype.card (Fin k → R_q) : ℝ))
    (∑ x ∈ E ∩ G, Q_sim x ≤
      (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ)) →
    ((∑ x ∈ E ∩ G, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) ∧
    ((∑ x ∈ E, P_LWR x) ≤
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) +
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) := by
  have hpPos : 0 < lwr.p := by omega
  have hmultPos : 0 < lwr.q / lwr.p := Nat.div_pos hpq hpPos
  have _ : Nonempty (Fin lwr.ringDegree → Fin (lwr.q / lwr.p)) := ⟨fun _ => ⟨0, hmultPos⟩⟩
  have hqEq : lwr.q = (lwr.q / lwr.p) * lwr.p :=
    (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)).symm
  obtain ⟨hTilingBij, hTilingRound⟩ :=
    LWRNegacyclicRing.tiling_bijective (N := lwr.ringDegree) hqEq hmultPos hpPos lwr.offset
  exact reduceLWR_moduleOneUnknown_renyi_pmf_transfer_closed
    hp2 hpq hdvd hN hk hnEq hOrder
    (fun x : LWRNegacyclicRing lwr.q lwr.ringDegree =>
      fun j => roundToZMod lwr.q lwr.p lwr.offset (x.coeffs j))
    (fun w : Fin lwr.ringDegree → ZMod lwr.p =>
      ⟨fun j => ((lwr.q / lwr.p : ℕ) : ZMod lwr.q) * ((w j).val : ZMod lwr.q)⟩)
    (fun idx : Fin lwr.ringDegree → Fin (lwr.q / lwr.p) =>
      ⟨fun j => ((lwrRoundingErrorZ lwr.p lwr.offset (idx j) : ℤ) : ZMod lwr.q)⟩)
    hTilingBij hTilingRound hRingNonUnit hε hLwe E

/-- **Zero-Hypothesis Concrete Power-of-2 Module-LWR Rényi PMF Transfer
(`reduceLWR_moduleOneUnknown_two_pow_renyi_pmf_transfer_closed`)**:
Instantiates `reduceLWR_moduleOneUnknown_negacyclic_renyi_pmf_transfer_closed` on
`LWRNegacyclicRing (2 ^ e) (2 ^ r)` with ZERO tiling and ZERO `hRingNonUnit` hypotheses! -/
theorem reduceLWR_moduleOneUnknown_two_pow_renyi_pmf_transfer_closed
    {lwr : LWRParams} {e r m prec : ℕ} {lweTargetBits orderA : ℚ}
    (he : 1 ≤ e) (hr : 1 ≤ r)
    (hqPow : lwr.q = 2 ^ e) (hNPow : lwr.ringDegree = 2 ^ r)
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hk : 2 ≤ lwr.moduleRank)
    (hnEq : lwr.moduleRank * lwr.ringDegree = lwr.n)
    (hOrder : 1 < orderA)
    [NeZero lwr.q] [NeZero lwr.p]
    [DecidablePred (IsUnit : LWRNegacyclicRing lwr.q lwr.ringDegree → Prop)]
    {ε_LWE : ℝ} (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset ((Fin ((lwr.moduleRank - 1) + 1) → LWRNegacyclicRing lwr.q lwr.ringDegree) ×
      Matrix (Fin m) (Fin ((lwr.moduleRank - 1) + 1)) (LWRNegacyclicRing lwr.q lwr.ringDegree))) :
    let R_q := LWRNegacyclicRing lwr.q lwr.ringDegree
    let R_p := Fin lwr.ringDegree → ZMod lwr.p
    let mult := lwr.q / lwr.p
    let ErrIdx := Fin lwr.ringDegree → Fin mult
    let k := lwr.moduleRank - 1
    let red := LWR.reduceLWR lwr .moduleOneUnknown prec
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod lwr.q) * ((w j).val : ZMod lwr.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ lwr.p lwr.offset (idx j) : ℤ) : ZMod lwr.q)⟩
    let Ω := (Fin (k + 1) → R_q) × Matrix (Fin m) (Fin (k + 1)) R_q
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin k, IsUnit (x.1 (Fin.castSucc j)))
    let P_LWR : Ω → ℝ := fun _ =>
      1 / ((Fintype.card (Fin (k + 1) → R_q) : ℝ) *
        (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ))
    let simMap :
        (Fin k → R_q) × Matrix (Fin m) (Fin k) R_q × (Fin m → ErrIdx) ×
          (Fin m → R_p) × (Fin k → R_q) → Ω :=
      fun t =>
        (mlwrRowRepairSecret t.1 t.2.2.2.2,
         mlwrRowRepairMatrix t.2.1
           ((fun i => scaleW (t.2.2.2.1 i)) - (t.2.1 *ᵥ t.1 + fun i => errMap (t.2.2.1 i)))
           t.2.2.2.2)
    let Q_sim : Ω → ℝ := fun x =>
      ((Finset.univ.filter (fun t => simMap t = x)).card : ℝ) /
        ((Fintype.card (Fin k → R_q) : ℝ) *
         (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ) *
         (Fintype.card (Fin m → ErrIdx) : ℝ) *
         (Fintype.card (Fin m → R_p) : ℝ) *
         (Fintype.card (Fin k → R_q) : ℝ))
    (∑ x ∈ E ∩ G, Q_sim x ≤
      (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ)) →
    ((∑ x ∈ E ∩ G, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) ∧
    ((∑ x ∈ E, P_LWR x) ≤
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) +
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) := by
  have hN : 1 < lwr.ringDegree := by
    rw [hNPow]
    have : 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hr
    omega
  have hRingNonUnit :
      (Fintype.card {x : LWRNegacyclicRing lwr.q lwr.ringDegree // ¬ IsUnit x} : ℝ) /
        (Fintype.card (LWRNegacyclicRing lwr.q lwr.ringDegree) : ℝ) ≤
        (LWR.ringNonUnitFraction lwr.q lwr.ringDegree : ℝ) := by
    cases lwr with
    | mk n q p m_opt offset xs addedNoise ringDegree moduleRank tag =>
      dsimp only at hqPow hNPow ⊢
      subst hqPow; subst hNPow
      exact (LWRNegacyclicRing.nonunit_density_two_pow he hr).le
  exact reduceLWR_moduleOneUnknown_negacyclic_renyi_pmf_transfer_closed
    hp2 hpq hdvd hN hk hnEq hOrder hRingNonUnit hε hLwe E

/-! ##### 1b. Concrete NTT Prime & Multi-Prime RNS `LWRNegacyclicRing` Ring Isomorphisms & Zero-`hRingNonUnit` Transfers -/

/-- **Concrete Negacyclic NTT Ring Isomorphism (`LWRNegacyclicRing.nttRingEquiv`)**:
For any prime modulus `q` (`Nat.Prime q`) and ring degree `N ≥ 1` with `2 * N ∣ q - 1`
(every NTT-friendly prime in Kyber/ML-KEM, Dilithium, and BFV/BGV/CKKS FHE), constructs the
explicit ring isomorphism `LWRNegacyclicRing q N ≃+* (Fin N → ZMod q)` via evaluation at the `N`
odd powers `ψ^{2j + 1}` of a primitive `2N`-th root of unity `ψ ∈ (ZMod q)ˣ`! -/
noncomputable def LWRNegacyclicRing.nttRingEquiv {q N : ℕ}
    (hqPrime : q.Prime) (hN : 1 ≤ N) (hntt : 2 * N ∣ q - 1) :
    LWRNegacyclicRing q N ≃+* (Fin N → ZMod q) := by
  classical
  haveI : Fact q.Prime := ⟨hqPrime⟩
  have hNpos : 0 < N := by omega
  have h2Npos : 0 < 2 * N := by omega
  have hqSubPos : 0 < q - 1 := Nat.sub_pos_of_lt hqPrime.one_lt
  let hgen := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  let g : (ZMod q)ˣ := Classical.choose hgen
  have hg : ∀ x : (ZMod q)ˣ, x ∈ Subgroup.zpowers g := Classical.choose_spec hgen
  have hcardU : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hqPrime]
  have hordG : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardU]
  let d : ℕ := (q - 1) / (2 * N)
  have hdMul : 2 * N * d = q - 1 := Nat.mul_div_cancel' hntt
  have hdPos : 0 < d :=
    Nat.pos_of_ne_zero fun hd0 => by rw [hd0, mul_zero] at hdMul; omega
  let ψ : (ZMod q)ˣ := g ^ d
  have hordPsi : orderOf ψ = 2 * N := by
    dsimp only [ψ]
    rw [orderOf_pow, hordG]
    have hdDvd : d ∣ q - 1 := ⟨2 * N, by rw [← hdMul, mul_comm]⟩
    rw [Nat.gcd_eq_right hdDvd]
    have hdiv : (q - 1) / d = 2 * N := by
      rw [← hdMul, Nat.mul_div_cancel _ hdPos]
    exact hdiv
  have hpsi2N : ψ ^ (2 * N) = 1 := by
    rw [← hordPsi]; exact pow_orderOf_eq_one ψ
  have hpsiN_ne_one : ψ ^ N ≠ 1 := by
    intro h1
    have hdvd := orderOf_dvd_of_pow_eq_one h1
    rw [hordPsi] at hdvd
    have hle := Nat.le_of_dvd hNpos hdvd
    omega
  have hpsiN_val : ((ψ : ZMod q) ^ N) = -1 := by
    have hsq : ((ψ : ZMod q) ^ N) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm N 2]
      have hcast : ((ψ ^ (2 * N) : (ZMod q)ˣ) : ZMod q) = 1 := by rw [hpsi2N]; rfl
      simpa [Units.val_pow_eq_pow_val] using hcast
    have hfac : ((ψ : ZMod q) ^ N - 1) * ((ψ : ZMod q) ^ N + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exfalso
      apply hpsiN_ne_one
      apply Units.ext
      have : (ψ : ZMod q) ^ N = 1 := sub_eq_zero.mp hsub
      simpa [Units.val_pow_eq_pow_val] using this
    · exact eq_neg_of_add_eq_zero_left hadd
  let ζ : Fin N → ZMod q := fun j => (ψ : ZMod q) ^ (2 * j.val + 1)
  have hzetaPowN : ∀ j : Fin N, (ζ j) ^ N = -1 := by
    intro j
    dsimp only [ζ]
    rw [← pow_mul, mul_comm (2 * j.val + 1) N, pow_mul, hpsiN_val]
    exact Odd.neg_one_pow ⟨j.val, rfl⟩
  have hzetaInj : Function.Injective ζ := by
    intro j₁ j₂ hEq
    have hU : ψ ^ (2 * j₁.val + 1) = ψ ^ (2 * j₂.val + 1) := by
      apply Units.ext
      simpa [ζ, Units.val_pow_eq_pow_val] using hEq
    suffices hle : ∀ a b : Fin N, a.val ≤ b.val → ψ ^ (2 * a.val + 1) = ψ ^ (2 * b.val + 1) → a = b by
      rcases le_total j₁.val j₂.val with h | h
      · exact hle j₁ j₂ h hU
      · exact (hle j₂ j₁ h hU.symm).symm
    intro a b hab hpow
    have hdiff : ψ ^ (2 * (b.val - a.val)) = 1 := by
      have hmul : ψ ^ (2 * a.val + 1) * ψ ^ (2 * (b.val - a.val)) = ψ ^ (2 * a.val + 1) * 1 := by
        rw [← pow_add, show 2 * a.val + 1 + 2 * (b.val - a.val) = 2 * b.val + 1 by omega,
            mul_one, hpow]
      exact mul_left_cancel hmul
    have hdvd := orderOf_dvd_of_pow_eq_one hdiff
    rw [hordPsi] at hdvd
    have hlt : 2 * (b.val - a.val) < 2 * N := by omega
    have h0 : 2 * (b.val - a.val) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact Fin.ext (by omega)
  let ev : LWRNegacyclicRing q N →+* (Fin N → ZMod q) :=
    { toFun := fun a j => ∑ i : Fin N, a.coeffs i * (ζ j) ^ i.val
      map_one' := by
        ext j
        change ∑ i : Fin N, lwrNegacyclicId (ZMod q) N i * (ζ j) ^ i.val = 1
        rw [Finset.sum_eq_single (⟨0, hNpos⟩ : Fin N)]
        · simp [lwrNegacyclicId]
        · intro i _ hiNe
          have hi0 : i.val ≠ 0 := fun h => hiNe (Fin.ext h)
          simp [lwrNegacyclicId, hi0]
        · intro h; exact absurd (Finset.mem_univ _) h
      map_mul' := by
        intro a b
        ext j
        change ∑ k : Fin N, lwrNegacyclicMul a.coeffs b.coeffs k * (ζ j) ^ k.val =
          (∑ i : Fin N, a.coeffs i * (ζ j) ^ i.val) * (∑ l : Fin N, b.coeffs l * (ζ j) ^ l.val)
        have hstep1 : ∑ k : Fin N, lwrNegacyclicMul a.coeffs b.coeffs k * (ζ j) ^ k.val =
            ∑ k : Fin N, ∑ i : Fin N, ∑ l : Fin N,
              if (i.val + l.val) % N = k.val then
                negacyclicSign (ZMod q) N (i.val + l.val) * (a.coeffs i * b.coeffs l) * (ζ j) ^ k.val
              else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [lwrNegacyclicMul_eq_double_sum a.coeffs b.coeffs k, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> ring
        rw [hstep1, Finset.sum_comm]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        set k₀ : Fin N := ⟨(i.val + l.val) % N, Nat.mod_lt _ hNpos⟩
        rw [Finset.sum_eq_single k₀]
        · rw [ite_eq_left rfl]
          by_cases hlt : i.val + l.val < N
          · have hdiv0 : ((i.val + l.val) / N) % 2 = 0 := by rw [Nat.div_eq_of_lt hlt]
            have hmod : k₀.val = i.val + l.val := Nat.mod_eq_of_lt hlt
            unfold negacyclicSign
            rw [ite_eq_left hdiv0, hmod, pow_add]; ring
          · have hge : N ≤ i.val + l.val := not_lt.mp hlt
            have hlt2N : i.val + l.val < 2 * N := by omega
            have hdiv1 : (i.val + l.val) / N = 1 := by
              have hsub : i.val + l.val = (i.val + l.val - N) + N := by omega
              rw [hsub, Nat.add_div_right _ hNpos, Nat.div_eq_of_lt (by omega)]
            have hmod : k₀.val = i.val + l.val - N := by
              dsimp only [k₀]
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
            have hpowSub : (ζ j) ^ (i.val + l.val) = -(ζ j) ^ (i.val + l.val - N) := by
              have hadd : i.val + l.val = N + (i.val + l.val - N) := by omega
              conv_lhs => rw [hadd, pow_add, hzetaPowN j]
              ring
            have hpowMul : -(ζ j) ^ (i.val + l.val - N) = (ζ j) ^ i.val * (ζ j) ^ l.val := by
              rw [← hpowSub, pow_add]
            unfold negacyclicSign
            rw [hdiv1, ite_eq_right (by omega), hmod]
            linear_combination (a.coeffs i * b.coeffs l) * hpowMul
        · intro k _ hkNe
          exact ite_eq_right (fun h => hkNe (Fin.ext h.symm))
        · intro h; exact absurd (Finset.mem_univ k₀) h
      map_zero' := by
        ext j
        change ∑ i : Fin N, (0 : ZMod q) * (ζ j) ^ i.val = 0
        simp
      map_add' := by
        intro a b
        ext j
        change ∑ i : Fin N, (a.coeffs i + b.coeffs i) * (ζ j) ^ i.val =
          (∑ i : Fin N, a.coeffs i * (ζ j) ^ i.val) + (∑ i : Fin N, b.coeffs i * (ζ j) ^ i.val)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hevInj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    let P : Polynomial (ZMod q) := ∑ i : Fin N, Polynomial.C (a.coeffs i) * Polynomial.X ^ i.val
    have hPcoeff : ∀ i : Fin N, P.coeff i.val = a.coeffs i := by
      intro i
      change (Polynomial.lcoeff (ZMod q) i.val) P = a.coeffs i
      dsimp only [P]
      rw [map_sum]
      rw [Finset.sum_eq_single i]
      · simp [Polynomial.lcoeff_apply]
      · intro l _ hlNe
        have hvalNe : i.val ≠ l.val := fun h => hlNe (Fin.ext h.symm)
        simp [Polynomial.lcoeff_apply, hvalNe]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hP0 : P = 0 := by
      by_contra hPne
      have hsub : Finset.univ.image ζ ⊆ P.roots.toFinset := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
        show P.eval (ζ j) = 0
        have heval : P.eval (ζ j) = ev a j := by
          change (Polynomial.evalRingHom (ζ j)) P = ∑ i : Fin N, a.coeffs i * (ζ j) ^ i.val
          dsimp only [P]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [map_mul, map_pow]
        rw [heval, ha]; rfl
      have hcardImg : (Finset.univ.image ζ).card = N := by
        rw [Finset.card_image_of_injective _ hzetaInj, Finset.card_univ, Fintype.card_fin]
      have hcardLe : N ≤ P.roots.card := by
        calc N = (Finset.univ.image ζ).card := hcardImg.symm
          _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      have hdegLt : P.degree < (N : WithBot ℕ) := by
        refine lt_of_le_of_lt (Polynomial.degree_sum_le Finset.univ _) ?_
        exact (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun i _ =>
          lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i.val (a.coeffs i))
            (WithBot.coe_lt_coe.mpr i.isLt)
      have hrootsLe : (P.roots.card : WithBot ℕ) ≤ P.degree := Polynomial.card_roots hPne
      have hNlt : (N : WithBot ℕ) < (N : WithBot ℕ) :=
        lt_of_le_of_lt (le_trans (WithBot.coe_le_coe.mpr hcardLe) hrootsLe) hdegLt
      exact lt_irrefl _ hNlt
    ext i
    rw [← hPcoeff i, hP0, Polynomial.coeff_zero]; rfl
  have hevBij : Function.Bijective ev := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hevInj, ?_⟩
    rw [Fintype.card_congr (LWRNegacyclicRing.coeffEquiv q N).toEquiv]
  exact RingEquiv.ofBijective ev hevBij

/-- **Concrete Single NTT-Prime Non-Unit Density Soundness (`LWRNegacyclicRing.nonunit_density_ntt_prime`)**:
Discharges `hRingNonUnit` automatically for `LWRNegacyclicRing q N` whenever `q` is prime,
`1 ≤ N`, and `2 * N ∣ q - 1`! -/
theorem LWRNegacyclicRing.nonunit_density_ntt_prime {q N : ℕ}
    (hqPrime : q.Prime) (hN : 1 ≤ N) (hntt : 2 * N ∣ q - 1)
    [NeZero q] [DecidablePred (IsUnit : LWRNegacyclicRing q N → Prop)] :
    (Fintype.card {x : LWRNegacyclicRing q N // ¬ IsUnit x} : ℝ) /
      (Fintype.card (LWRNegacyclicRing q N) : ℝ) ≤
    (LWR.ringNonUnitFraction q N : ℝ) := by
  have hqOdd : q % 2 = 1 := by
    have h2 : 2 ∣ q - 1 := dvd_trans (dvd_mul_right 2 N) hntt
    have hq2 := hqPrime.two_le
    omega
  have hnotPow2 : ¬ (LWR.isPowerOfTwo q = true ∧ LWR.isPowerOfTwo N = true) := by
    rintro ⟨hqPow, _⟩
    unfold LWR.isPowerOfTwo at hqPow
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hqPow
    have hstrip : (LWR.stripFactor q 2).1 = q := by
      unfold LWR.stripFactor
      rw [ite_eq_right (by omega)]
    rw [hstrip] at hqPow
    omega
  have hQ := (ringNonUnitFraction_ntt_prime_sound hqPrime hN hnotPow2
    (LWRNegacyclicRing.nttRingEquiv hqPrime hN hntt)).2
  have hR : (((Fintype.card {x : LWRNegacyclicRing q N // ¬ IsUnit x} : ℚ) /
      (Fintype.card (LWRNegacyclicRing q N) : ℚ) : ℚ) : ℝ) ≤
      (LWR.ringNonUnitFraction q N : ℝ) := by exact_mod_cast hQ
  simpa only [Rat.cast_div, Rat.cast_natCast] using hR

/-- Coordinatewise ring reduction homomorphism `LWRNegacyclicRing q₁ N →+* LWRNegacyclicRing q₂ N`
whenever `q₂ ∣ q₁`. -/
def LWRNegacyclicRing.castHom {q₁ q₂ N : ℕ} (hdvd : q₂ ∣ q₁) :
    LWRNegacyclicRing q₁ N →+* LWRNegacyclicRing q₂ N where
  toFun a := ⟨fun i => ZMod.castHom hdvd (ZMod q₂) (a.coeffs i)⟩
  map_one' := by
    ext i
    change ZMod.castHom hdvd (ZMod q₂) (lwrNegacyclicId (ZMod q₁) N i) = lwrNegacyclicId (ZMod q₂) N i
    unfold lwrNegacyclicId
    split_ifs
    · exact map_one (ZMod.castHom hdvd (ZMod q₂))
    · exact map_zero (ZMod.castHom hdvd (ZMod q₂))
  map_mul' a b := by
    ext k
    change ZMod.castHom hdvd (ZMod q₂) (lwrNegacyclicMul a.coeffs b.coeffs k) =
      lwrNegacyclicMul (fun i => ZMod.castHom hdvd (ZMod q₂) (a.coeffs i))
        (fun i => ZMod.castHom hdvd (ZMod q₂) (b.coeffs i)) k
    unfold lwrNegacyclicMul
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · exact map_mul (ZMod.castHom hdvd (ZMod q₂)) _ _
    · rw [map_neg, map_mul]
  map_zero' := by
    ext i
    exact map_zero (ZMod.castHom hdvd (ZMod q₂))
  map_add' a b := by
    ext i
    exact map_add (ZMod.castHom hdvd (ZMod q₂)) (a.coeffs i) (b.coeffs i)

/-- **Concrete Multi-Prime CRT Ring Isomorphism for `LWRNegacyclicRing` (`LWRNegacyclicRing.crtRingEquiv`)**:
For any list of distinct primes `primes`, constructs the exact coordinatewise CRT ring isomorphism
`LWRNegacyclicRing primes.prod N ≃+* ∀ i : Fin primes.length, LWRNegacyclicRing (primes.get i) N`! -/
noncomputable def LWRNegacyclicRing.crtRingEquiv {primes : List ℕ} {N : ℕ}
    (hDistinct : primes.Pairwise (· ≠ ·))
    (hPrimes : ∀ p ∈ primes, p.Prime) :
    LWRNegacyclicRing primes.prod N ≃+*
      ∀ i : Fin primes.length, LWRNegacyclicRing (primes.get i) N := by
  have hprodPos : 0 < primes.prod :=
    List.prod_pos fun p hp => (hPrimes p hp).pos
  haveI : NeZero primes.prod := ⟨hprodPos.ne'⟩
  haveI : ∀ i : Fin primes.length, NeZero (primes.get i) :=
    fun i => ⟨(hPrimes (primes.get i) (List.get_mem primes i)).ne_zero⟩
  let crtHom : LWRNegacyclicRing primes.prod N →+*
      ∀ i : Fin primes.length, LWRNegacyclicRing (primes.get i) N :=
    RingHom.pi fun i => LWRNegacyclicRing.castHom (List.dvd_prod (List.get_mem primes i))
  have hprodDvd : ∀ (ps : List ℕ) (v : ℕ),
      ps.Pairwise (· ≠ ·) → (∀ p ∈ ps, p.Prime) → (∀ p ∈ ps, p ∣ v) → ps.prod ∣ v := by
    intro ps
    induction ps with
    | nil => intro _ _ _ _; simp
    | cons p ps ih =>
      intro v hpw hall hdvd
      obtain ⟨hpwHead, hpwTail⟩ := List.pairwise_cons.mp hpw
      have hpP : p.Prime := hall p List.mem_cons_self
      have hall' : ∀ r ∈ ps, r.Prime := fun r hr => hall r (List.mem_cons_of_mem p hr)
      have hpsDvd : ps.prod ∣ v :=
        ih v hpwTail hall' (fun r hr => hdvd r (List.mem_cons_of_mem p hr))
      have hcop : Nat.Coprime p ps.prod := by
        refine hpP.coprime_iff_not_dvd.mpr fun h => ?_
        have hprimeDvd : ∀ (l : List ℕ), p ∣ l.prod → ∃ r ∈ l, p ∣ r := by
          intro l
          induction l with
          | nil => intro h1; exact absurd (Nat.dvd_one.mp h1) hpP.ne_one
          | cons q qs ihq =>
            intro hq
            rw [List.prod_cons] at hq
            rcases hpP.dvd_mul.mp hq with h1 | h2
            · exact ⟨q, List.mem_cons_self, h1⟩
            · obtain ⟨r, hr, hdr⟩ := ihq h2
              exact ⟨r, List.mem_cons_of_mem q hr, hdr⟩
        obtain ⟨r, hrMem, hrDvd⟩ := hprimeDvd ps h
        have hpEqR : p = r := ((Nat.dvd_prime (hall' r hrMem)).mp hrDvd).resolve_left hpP.ne_one
        exact hpwHead r hrMem hpEqR
      exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p List.mem_cons_self) hpsDvd
  have hInj : Function.Injective crtHom := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    ext j
    change a.coeffs j = 0
    have hdvdAll : ∀ p ∈ primes, p ∣ (a.coeffs j).val := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
      have hi : crtHom a i = 0 := congrFun ha i
      have hij : ZMod.castHom (List.dvd_prod (List.get_mem primes i)) (ZMod (primes.get i)) (a.coeffs j) = 0 :=
        congrFun (congrArg LWRNegacyclicRing.coeffs hi) j
      have hcast : ((a.coeffs j).val : ZMod (primes.get i)) = 0 := by
        rw [← map_natCast (ZMod.castHom (List.dvd_prod (List.get_mem primes i)) (ZMod (primes.get i))),
            ZMod.natCast_zmod_val]
        exact hij
      exact (ZMod.natCast_eq_zero_iff (a.coeffs j).val (primes.get i)).mp hcast
    have hdvdProd : primes.prod ∣ (a.coeffs j).val :=
      hprodDvd primes (a.coeffs j).val hDistinct hPrimes hdvdAll
    rw [← ZMod.natCast_zmod_val (a.coeffs j)]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvdProd
  have hBij : Function.Bijective crtHom := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hInj, ?_⟩
    rw [Fintype.card_congr (LWRNegacyclicRing.coeffEquiv primes.prod N).toEquiv,
        Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_pi]
    have hpi : ∏ i : Fin primes.length, Fintype.card (LWRNegacyclicRing (primes.get i) N) =
        ∏ i : Fin primes.length, (primes.get i) ^ N := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.card_congr (LWRNegacyclicRing.coeffEquiv (primes.get i) N).toEquiv,
          Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hlistProd : ∀ (ps : List ℕ), ps.prod = ∏ i : Fin ps.length, ps.get i := by
      intro ps
      induction ps with
      | nil => simp
      | cons p ps ih =>
        simp only [List.prod_cons, List.length_cons, Fin.prod_univ_succ, List.get_eq_getElem]
        rw [ih]
        rfl
    rw [hpi, hlistProd primes, Finset.prod_pow]
  exact RingEquiv.ofBijective crtHom hBij

/-- **Concrete Multi-Prime RNS NTT Ring Isomorphism (`LWRNegacyclicRing.multiPrimeNttRingEquiv`)**:
Composes `crtRingEquiv` with `nttRingEquiv` on every prime factor `p ∈ primes` to construct
`LWRNegacyclicRing primes.prod N ≃+* ∀ i : Fin primes.length, (Fin N → ZMod (primes.get i))`! -/
noncomputable def LWRNegacyclicRing.multiPrimeNttRingEquiv {primes : List ℕ} {N : ℕ}
    (hDistinct : primes.Pairwise (· ≠ ·))
    (hPrimes : ∀ p ∈ primes, p.Prime)
    (hN : 1 ≤ N)
    (hntt : ∀ p ∈ primes, 2 * N ∣ p - 1) :
    LWRNegacyclicRing primes.prod N ≃+*
      ∀ i : Fin primes.length, (Fin N → ZMod (primes.get i)) :=
  (LWRNegacyclicRing.crtRingEquiv hDistinct hPrimes).trans
    (RingEquiv.piCongrRight fun i =>
      LWRNegacyclicRing.nttRingEquiv
        (hPrimes (primes.get i) (List.get_mem primes i)) hN
        (hntt (primes.get i) (List.get_mem primes i)))

/-- **Concrete Multi-Prime RNS NTT Non-Unit Density Soundness
(`LWRNegacyclicRing.nonunit_density_multi_prime_ntt`)**:
Discharges `hRingNonUnit` automatically for `LWRNegacyclicRing q N` whenever `q = primes.prod`
is a product of `L ≥ 2` distinct odd NTT primes (`∀ p ∈ primes, 2 * N ∣ p - 1`)! -/
theorem LWRNegacyclicRing.nonunit_density_multi_prime_ntt {q N : ℕ} {primes : List ℕ}
    (hDistinct : primes.Pairwise (· ≠ ·))
    (hLen : 2 ≤ primes.length)
    (hPrimes : ∀ p ∈ primes, p.Prime ∧ 2 < p)
    (hN : 1 ≤ N)
    (hntt : ∀ p ∈ primes, 2 * N ∣ p - 1)
    (hq : primes.prod = q)
    [NeZero q] [DecidablePred (IsUnit : LWRNegacyclicRing q N → Prop)] :
    (Fintype.card {x : LWRNegacyclicRing q N // ¬ IsUnit x} : ℝ) /
      (Fintype.card (LWRNegacyclicRing q N) : ℝ) ≤
    (LWR.ringNonUnitFraction q N : ℝ) := by
  subst hq
  have hQ := (ringNonUnitFraction_multi_prime_ntt_sound hDistinct hLen hPrimes
    (LWRNegacyclicRing.multiPrimeNttRingEquiv hDistinct (fun p hp => (hPrimes p hp).1) hN hntt)).2
  have hR : (((Fintype.card {x : LWRNegacyclicRing primes.prod N // ¬ IsUnit x} : ℚ) /
      (Fintype.card (LWRNegacyclicRing primes.prod N) : ℚ) : ℚ) : ℝ) ≤
      (LWR.ringNonUnitFraction primes.prod N : ℝ) := by exact_mod_cast hQ
  simpa only [Rat.cast_div, Rat.cast_natCast] using hR

/-- **Zero-`hRingNonUnit` Concrete Single NTT-Prime Module-LWR PMF Transfer
(`reduceLWR_moduleOneUnknown_ntt_prime_pmf_transfer_closed`)**:
Instantiates `.moduleOneUnknown` on `LWRNegacyclicRing lwr.q lwr.ringDegree` for any NTT-friendly
prime modulus `lwr.q` (`2 * lwr.ringDegree ∣ lwr.q - 1`), discharging BOTH the tiling bijection
AND `hRingNonUnit` automatically via `LWRNegacyclicRing.nonunit_density_ntt_prime`! -/
theorem reduceLWR_moduleOneUnknown_ntt_prime_pmf_transfer_closed
    {lwr : LWRParams} {m prec : ℕ} {lweTargetBits : ℚ}
    (hqPrime : lwr.q.Prime) (hntt : 2 * lwr.ringDegree ∣ lwr.q - 1)
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hN : 1 < lwr.ringDegree) (hk : 2 ≤ lwr.moduleRank)
    (hnEq : lwr.moduleRank * lwr.ringDegree = lwr.n)
    [NeZero lwr.q] [NeZero lwr.p]
    [DecidablePred (IsUnit : LWRNegacyclicRing lwr.q lwr.ringDegree → Prop)]
    (D : (Matrix (Fin m) (Fin ((lwr.moduleRank - 1) + 1)) (LWRNegacyclicRing lwr.q lwr.ringDegree) ×
      (Fin m → Fin lwr.ringDegree → ZMod lwr.p)) → ℝ)
    (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∀ x, D x ≤ 1) :
    let R_q := LWRNegacyclicRing lwr.q lwr.ringDegree
    let R_p := Fin lwr.ringDegree → ZMod lwr.p
    let mult := lwr.q / lwr.p
    let ErrIdx := Fin lwr.ringDegree → Fin mult
    let k := lwr.moduleRank - 1
    let roundFn (x : R_q) : R_p := fun j => roundToZMod lwr.q lwr.p lwr.offset (x.coeffs j)
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod lwr.q) * ((w j).val : ZMod lwr.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ lwr.p lwr.offset (idx j) : ℤ) : ZMod lwr.q)⟩
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → R_q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → R_p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → ErrIdx) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin k → R_q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (k + 1) → R_q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin k) R_q) (b : Fin m → R_q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
        D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w)
    let Exp_MLWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ s' : Fin (k + 1) → R_q,
        D (A', fun i => roundFn ((A' *ᵥ s') i))
    let Exp_MLWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ w : Fin m → R_p,
        D (A', w)
    let Exp_MLWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ s : Fin k → R_q,
        ∑ idx : Fin m → ErrIdx,
          D_red A (A *ᵥ s + fun i => errMap (idx i))
    let Exp_MLWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ b : Fin m → R_q,
        D_red A b
    (|Exp_MLWE_Real - Exp_MLWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_MLWR_Real - Exp_MLWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits (LWR.reduceLWR lwr .moduleOneUnknown prec)
        (Interval.point lweTargetBits) prec).lo : ℝ))) := by
  have hRingNonUnit :=
    LWRNegacyclicRing.nonunit_density_ntt_prime hqPrime (by omega) hntt
  exact reduceLWR_moduleOneUnknown_negacyclic_pmf_transfer_closed
    hp2 hpq hdvd hN hk hnEq hRingNonUnit D hD0 hD1

/-- **Zero-`hRingNonUnit` Concrete Single NTT-Prime Module-LWR Rényi PMF Transfer
(`reduceLWR_moduleOneUnknown_ntt_prime_renyi_pmf_transfer_closed`)**:
Instantiates `reduceLWR_moduleOneUnknown_negacyclic_renyi_pmf_transfer_closed` on any NTT-friendly
prime modulus `lwr.q` (`2 * lwr.ringDegree ∣ lwr.q - 1`) with ZERO `hRingNonUnit` hypothesis! -/
theorem reduceLWR_moduleOneUnknown_ntt_prime_renyi_pmf_transfer_closed
    {lwr : LWRParams} {m prec : ℕ} {lweTargetBits orderA : ℚ}
    (hqPrime : lwr.q.Prime) (hntt : 2 * lwr.ringDegree ∣ lwr.q - 1)
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hN : 1 < lwr.ringDegree) (hk : 2 ≤ lwr.moduleRank)
    (hnEq : lwr.moduleRank * lwr.ringDegree = lwr.n)
    (hOrder : 1 < orderA)
    [NeZero lwr.q] [NeZero lwr.p]
    [DecidablePred (IsUnit : LWRNegacyclicRing lwr.q lwr.ringDegree → Prop)]
    {ε_LWE : ℝ} (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset ((Fin ((lwr.moduleRank - 1) + 1) → LWRNegacyclicRing lwr.q lwr.ringDegree) ×
      Matrix (Fin m) (Fin ((lwr.moduleRank - 1) + 1)) (LWRNegacyclicRing lwr.q lwr.ringDegree))) :
    let R_q := LWRNegacyclicRing lwr.q lwr.ringDegree
    let R_p := Fin lwr.ringDegree → ZMod lwr.p
    let mult := lwr.q / lwr.p
    let ErrIdx := Fin lwr.ringDegree → Fin mult
    let k := lwr.moduleRank - 1
    let red := LWR.reduceLWR lwr .moduleOneUnknown prec
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod lwr.q) * ((w j).val : ZMod lwr.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ lwr.p lwr.offset (idx j) : ℤ) : ZMod lwr.q)⟩
    let Ω := (Fin (k + 1) → R_q) × Matrix (Fin m) (Fin (k + 1)) R_q
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin k, IsUnit (x.1 (Fin.castSucc j)))
    let P_LWR : Ω → ℝ := fun _ =>
      1 / ((Fintype.card (Fin (k + 1) → R_q) : ℝ) *
        (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ))
    let simMap :
        (Fin k → R_q) × Matrix (Fin m) (Fin k) R_q × (Fin m → ErrIdx) ×
          (Fin m → R_p) × (Fin k → R_q) → Ω :=
      fun t =>
        (mlwrRowRepairSecret t.1 t.2.2.2.2,
         mlwrRowRepairMatrix t.2.1
           ((fun i => scaleW (t.2.2.2.1 i)) - (t.2.1 *ᵥ t.1 + fun i => errMap (t.2.2.1 i)))
           t.2.2.2.2)
    let Q_sim : Ω → ℝ := fun x =>
      ((Finset.univ.filter (fun t => simMap t = x)).card : ℝ) /
        ((Fintype.card (Fin k → R_q) : ℝ) *
         (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ) *
         (Fintype.card (Fin m → ErrIdx) : ℝ) *
         (Fintype.card (Fin m → R_p) : ℝ) *
         (Fintype.card (Fin k → R_q) : ℝ))
    (∑ x ∈ E ∩ G, Q_sim x ≤
      (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ)) →
    ((∑ x ∈ E ∩ G, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) ∧
    ((∑ x ∈ E, P_LWR x) ≤
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) +
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) := by
  have hRingNonUnit :=
    LWRNegacyclicRing.nonunit_density_ntt_prime hqPrime (by omega) hntt
  exact reduceLWR_moduleOneUnknown_negacyclic_renyi_pmf_transfer_closed
    hp2 hpq hdvd hN hk hnEq hOrder hRingNonUnit hε hLwe E

/-- **Zero-`hRingNonUnit` Concrete Multi-Prime RNS Module-LWR PMF Transfer
(`reduceLWR_moduleOneUnknown_rns_pmf_transfer_closed`)**:
Instantiates `.moduleOneUnknown` on `LWRNegacyclicRing lwr.q lwr.ringDegree` for ANY multi-prime
RNS modulus `lwr.q` (`LWR.oddPrimeFactors lwr.q = some primes`, `∀ p ∈ primes, 2 * N ∣ p - 1`,
e.g. `MLWR_RNS_FHE`), discharging BOTH the tiling bijection AND `hRingNonUnit` automatically via
`oddPrimeFactors_spec` + `LWRNegacyclicRing.nonunit_density_multi_prime_ntt`! -/
theorem reduceLWR_moduleOneUnknown_rns_pmf_transfer_closed
    {lwr : LWRParams} {primes : List ℕ} {m prec : ℕ} {lweTargetBits : ℚ}
    (hfac : LWR.oddPrimeFactors lwr.q = some primes)
    (hntt : ∀ p ∈ primes, 2 * lwr.ringDegree ∣ p - 1)
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hN : 1 < lwr.ringDegree) (hk : 2 ≤ lwr.moduleRank)
    (hnEq : lwr.moduleRank * lwr.ringDegree = lwr.n)
    [NeZero lwr.q] [NeZero lwr.p]
    [DecidablePred (IsUnit : LWRNegacyclicRing lwr.q lwr.ringDegree → Prop)]
    (D : (Matrix (Fin m) (Fin ((lwr.moduleRank - 1) + 1)) (LWRNegacyclicRing lwr.q lwr.ringDegree) ×
      (Fin m → Fin lwr.ringDegree → ZMod lwr.p)) → ℝ)
    (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∀ x, D x ≤ 1) :
    let R_q := LWRNegacyclicRing lwr.q lwr.ringDegree
    let R_p := Fin lwr.ringDegree → ZMod lwr.p
    let mult := lwr.q / lwr.p
    let ErrIdx := Fin lwr.ringDegree → Fin mult
    let k := lwr.moduleRank - 1
    let roundFn (x : R_q) : R_p := fun j => roundToZMod lwr.q lwr.p lwr.offset (x.coeffs j)
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod lwr.q) * ((w j).val : ZMod lwr.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ lwr.p lwr.offset (idx j) : ℤ) : ZMod lwr.q)⟩
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → R_q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → R_p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → ErrIdx) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin k → R_q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (k + 1) → R_q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin k) R_q) (b : Fin m → R_q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
        D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w)
    let Exp_MLWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ s' : Fin (k + 1) → R_q,
        D (A', fun i => roundFn ((A' *ᵥ s') i))
    let Exp_MLWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ w : Fin m → R_p,
        D (A', w)
    let Exp_MLWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ s : Fin k → R_q,
        ∑ idx : Fin m → ErrIdx,
          D_red A (A *ᵥ s + fun i => errMap (idx i))
    let Exp_MLWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ b : Fin m → R_q,
        D_red A b
    (|Exp_MLWE_Real - Exp_MLWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_MLWR_Real - Exp_MLWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits (LWR.reduceLWR lwr .moduleOneUnknown prec)
        (Interval.point lweTargetBits) prec).lo : ℝ))) := by
  obtain ⟨hLen, hPw, hPrimes, hProd⟩ := (oddPrimeFactors_spec lwr.q primes).mp hfac
  have hRingNonUnit :=
    LWRNegacyclicRing.nonunit_density_multi_prime_ntt
      (hPw.imp ne_of_lt) hLen hPrimes (by omega) hntt hProd
  exact reduceLWR_moduleOneUnknown_negacyclic_pmf_transfer_closed
    hp2 hpq hdvd hN hk hnEq hRingNonUnit D hD0 hD1

/-- **Zero-`hRingNonUnit` Concrete Multi-Prime RNS Module-LWR Rényi PMF Transfer
(`reduceLWR_moduleOneUnknown_rns_renyi_pmf_transfer_closed`)**:
Instantiates `reduceLWR_moduleOneUnknown_negacyclic_renyi_pmf_transfer_closed` on ANY multi-prime
RNS modulus `lwr.q` (`LWR.oddPrimeFactors lwr.q = some primes`, `∀ p ∈ primes, 2 * N ∣ p - 1`,
e.g. `MLWR_RNS_FHE`) with ZERO `hRingNonUnit` hypothesis! -/
theorem reduceLWR_moduleOneUnknown_rns_renyi_pmf_transfer_closed
    {lwr : LWRParams} {primes : List ℕ} {m prec : ℕ} {lweTargetBits orderA : ℚ}
    (hfac : LWR.oddPrimeFactors lwr.q = some primes)
    (hntt : ∀ p ∈ primes, 2 * lwr.ringDegree ∣ p - 1)
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hN : 1 < lwr.ringDegree) (hk : 2 ≤ lwr.moduleRank)
    (hnEq : lwr.moduleRank * lwr.ringDegree = lwr.n)
    (hOrder : 1 < orderA)
    [NeZero lwr.q] [NeZero lwr.p]
    [DecidablePred (IsUnit : LWRNegacyclicRing lwr.q lwr.ringDegree → Prop)]
    {ε_LWE : ℝ} (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset ((Fin ((lwr.moduleRank - 1) + 1) → LWRNegacyclicRing lwr.q lwr.ringDegree) ×
      Matrix (Fin m) (Fin ((lwr.moduleRank - 1) + 1)) (LWRNegacyclicRing lwr.q lwr.ringDegree))) :
    let R_q := LWRNegacyclicRing lwr.q lwr.ringDegree
    let R_p := Fin lwr.ringDegree → ZMod lwr.p
    let mult := lwr.q / lwr.p
    let ErrIdx := Fin lwr.ringDegree → Fin mult
    let k := lwr.moduleRank - 1
    let red := LWR.reduceLWR lwr .moduleOneUnknown prec
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod lwr.q) * ((w j).val : ZMod lwr.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ lwr.p lwr.offset (idx j) : ℤ) : ZMod lwr.q)⟩
    let Ω := (Fin (k + 1) → R_q) × Matrix (Fin m) (Fin (k + 1)) R_q
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin k, IsUnit (x.1 (Fin.castSucc j)))
    let P_LWR : Ω → ℝ := fun _ =>
      1 / ((Fintype.card (Fin (k + 1) → R_q) : ℝ) *
        (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ))
    let simMap :
        (Fin k → R_q) × Matrix (Fin m) (Fin k) R_q × (Fin m → ErrIdx) ×
          (Fin m → R_p) × (Fin k → R_q) → Ω :=
      fun t =>
        (mlwrRowRepairSecret t.1 t.2.2.2.2,
         mlwrRowRepairMatrix t.2.1
           ((fun i => scaleW (t.2.2.2.1 i)) - (t.2.1 *ᵥ t.1 + fun i => errMap (t.2.2.1 i)))
           t.2.2.2.2)
    let Q_sim : Ω → ℝ := fun x =>
      ((Finset.univ.filter (fun t => simMap t = x)).card : ℝ) /
        ((Fintype.card (Fin k → R_q) : ℝ) *
         (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ) *
         (Fintype.card (Fin m → ErrIdx) : ℝ) *
         (Fintype.card (Fin m → R_p) : ℝ) *
         (Fintype.card (Fin k → R_q) : ℝ))
    (∑ x ∈ E ∩ G, Q_sim x ≤
      (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ)) →
    ((∑ x ∈ E ∩ G, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) ∧
    ((∑ x ∈ E, P_LWR x) ≤
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) +
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) := by
  obtain ⟨hLen, hPw, hPrimes, hProd⟩ := (oddPrimeFactors_spec lwr.q primes).mp hfac
  have hRingNonUnit :=
    LWRNegacyclicRing.nonunit_density_multi_prime_ntt
      (hPw.imp ne_of_lt) hLen hPrimes (by omega) hntt hProd
  exact reduceLWR_moduleOneUnknown_negacyclic_renyi_pmf_transfer_closed
    hp2 hpq hdvd hN hk hnEq hOrder hRingNonUnit hε hLwe E

/-! #### 2. Theorem 5.1 (`000062-lwr-from-lwe`): Noise-then-Rounding Finite-PMF Reduction -/

/-- **Complete Assumption-Free Finite-PMF Game-Hybrid Reduction of Theorem 5.1
(`lwr_noise_then_rounding_pmf_game_hybrid_reduction`)**:
Extends `lwr_pmf_game_hybrid_reduction` to an arbitrary finite additive pre-rounding noise PMF
`ψ : (Fin m → ZMod (k * p)) → ℝ` (`∀ e', 0 ≤ ψ e'`, `∑ e', ψ e' = 1`).
The LWE error is the independent convolution `ξ * ψ` (`e_round(idx) + e'`), and the target is
rounded-LWE `⌊A' *ᵥ s' + e'⌉_{p, o}` vs uniform! -/
theorem lwr_noise_then_rounding_pmf_game_hybrid_reduction
    {m n k p : ℕ} [NeZero (k * p)] [NeZero p]
    (hk : 0 < k) (hp : 0 < p) (o : ℤ)
    (ψ : (Fin m → ZMod (k * p)) → ℝ)
    (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : Fin m → ZMod (k * p), ψ e' = 1)
    (D : Matrix (Fin m) (Fin (n + 1)) (ZMod (k * p)) → (Fin m → ZMod p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let q := k * p
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → ZMod q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → ZMod p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → Fin k) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin n → ZMod q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (n + 1) → ZMod q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin n) (ZMod q)) (b : Fin m → ZMod q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → ZMod p, ∑ z : Fin n → ZMod q,
        D (rowRepairMatrix A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z) w
    let Exp_RLWE_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ s' : Fin (n + 1) → ZMod q,
        ∑ e' : Fin m → ZMod q, ψ e' * D A' (fun i => roundToZMod q p o ((A' *ᵥ s' + e') i))
    let Exp_RLWE_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ w : Fin m → ZMod p,
        D A' w
    let Exp_LWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ s : Fin n → ZMod q,
        ∑ idx : Fin m → Fin k, ∑ e' : Fin m → ZMod q,
          ψ e' * D_red A (A *ᵥ s + ((fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) + e'))
    let Exp_LWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ b : Fin m → ZMod q,
        D_red A b
    Exp_LWE_Unif = Exp_RLWE_Unif ∧
    |Exp_RLWE_Real - Exp_LWE_Real| ≤ (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ n ∧
    (Exp_RLWE_Real - Exp_RLWE_Unif) ≤
      (Exp_LWE_Real - Exp_LWE_Unif) + (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ n := by
  intro q N_A N_A' N_b N_w N_e N_s N_s' D_red Exp_RLWE_Real Exp_RLWE_Unif Exp_LWE_Real Exp_LWE_Unif
  have hUnifEq : Exp_LWE_Unif = Exp_RLWE_Unif :=
    (lwr_pmf_game_hybrid_reduction hk hp o D hD0 hD1).1
  have hqPos : 0 < q := Nat.mul_pos hk hp
  have hqCard : Fintype.card (ZMod q) = q := ZMod.card q
  have hpCard : Fintype.card (ZMod p) = p := ZMod.card p
  have hcardMat : ∀ a b : ℕ, Fintype.card (Matrix (Fin a) (Fin b) (ZMod q)) = q ^ (a * b) := by
    intro a b
    rw [← Fintype.card_congr Matrix.of, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, hqCard, ← pow_mul, Nat.mul_comm]
  have hNA : N_A = ((q ^ (m * n) : ℕ) : ℝ) := by dsimp only [N_A]; rw [hcardMat]
  have hNA' : N_A' = ((q ^ (m * (n + 1)) : ℕ) : ℝ) := by dsimp only [N_A']; rw [hcardMat]
  have hNb : N_b = ((q ^ m : ℕ) : ℝ) := by
    dsimp only [N_b]; rw [Fintype.card_fun, Fintype.card_fin, hqCard]
  have hNw : N_w = ((p ^ m : ℕ) : ℝ) := by
    dsimp only [N_w]; rw [Fintype.card_fun, Fintype.card_fin, hpCard]
  have hNe : N_e = ((k ^ m : ℕ) : ℝ) := by
    dsimp only [N_e]; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hNs : N_s = ((q ^ n : ℕ) : ℝ) := by
    dsimp only [N_s]; rw [Fintype.card_fun, Fintype.card_fin, hqCard]
  have hNs' : N_s' = ((q ^ (n + 1) : ℕ) : ℝ) := by
    dsimp only [N_s']; rw [Fintype.card_fun, Fintype.card_fin, hqCard]
  have hqRPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqPos
  have hNAPos : 0 < N_A := by rw [hNA]; positivity
  have hNA'Pos : 0 < N_A' := by rw [hNA']; positivity
  have hNwPos : 0 < N_w := by rw [hNw]; positivity
  have hNePos : 0 < N_e := by rw [hNe]; positivity
  have hNsPos : 0 < N_s := by rw [hNs]; positivity
  have hNA_Nb : N_A * N_b = N_A' := by
    rw [hNA, hNb, hNA']; push_cast; rw [← pow_add]; congr 1
  have hNw_Ne : N_w * N_e = N_b := by
    rw [hNw, hNe, hNb]; dsimp only [q]; push_cast; rw [← mul_pow]; congr 1; ring
  have hNs_q : N_s * (q : ℝ) = N_s' := by
    rw [hNs, hNs']; push_cast; rw [pow_succ]
  -- For EVERY fixed shift `e' : Fin m → ZMod q`, show `|Exp_RLWE_Real(e') - Exp_LWE_Real(e')| ≤ ν(q)^n`!
  let RLWE_at (e' : Fin m → ZMod q) : ℝ :=
    (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ s' : Fin (n + 1) → ZMod q,
      D A' (fun i => roundToZMod q p o ((A' *ᵥ s' + e') i))
  let LWE_at (e' : Fin m → ZMod q) : ℝ :=
    (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ s : Fin n → ZMod q,
      ∑ idx : Fin m → Fin k,
        D_red A (A *ᵥ s + ((fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) + e'))
  have hShiftBound : ∀ e' : Fin m → ZMod q,
      |RLWE_at e' - LWE_at e'| ≤ (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ n := by
    intro e'
    let isGood (s : Fin n → ZMod q) : Prop := ∃ j : Fin n, IsUnit (s j)
    let _ : DecidablePred isGood := Classical.decPred isGood
    let termRLWE (s : Fin n → ZMod q) : ℝ :=
      (1 / (N_A' * (q : ℝ))) * ∑ sLast : ZMod q, ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q),
        D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s sLast + e') i))
    let termLWE (s : Fin n → ZMod q) : ℝ :=
      (1 / (N_A * N_e * N_w * N_s)) *
        ∑ z : Fin n → ZMod q, ∑ w : Fin m → ZMod p, ∑ idx : Fin m → Fin k,
          ∑ A : Matrix (Fin m) (Fin n) (ZMod q),
            D (rowRepairMatrix A
                ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
                  (A *ᵥ s + ((fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) + e'))) z) w
    have hRlweByS : RLWE_at e' = (1 / N_s) * ∑ s : Fin n → ZMod q, termRLWE s := by
      dsimp only [RLWE_at, termRLWE]
      rw [Finset.sum_comm]
      have hsnocBij : ∑ s' : Fin (n + 1) → ZMod q,
          ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q),
            D A' (fun i => roundToZMod q p o ((A' *ᵥ s' + e') i)) =
          ∑ s : Fin n → ZMod q, ∑ sLast : ZMod q,
            ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q),
              D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s sLast + e') i)) := by
        conv_rhs => rw [← Fintype.sum_prod_type']
        symm
        refine Fintype.sum_bijective
          (fun pr : (Fin n → ZMod q) × ZMod q => Fin.snoc (α := fun _ => ZMod q) pr.1 pr.2)
          ?_ _ _ (fun _ => rfl)
        refine ⟨?_, ?_⟩
        · rintro ⟨s₁, l₁⟩ ⟨s₂, l₂⟩ h
          have hs : s₁ = s₂ := by
            ext j; have := congrFun h (Fin.castSucc j); simpa [Fin.snoc_castSucc] using this
          have hl : l₁ = l₂ := by
            have := congrFun h (Fin.last n); simpa [Fin.snoc_last] using this
          exact Prod.ext hs hl
        · intro s'
          refine ⟨(fun j => s' (Fin.castSucc j), s' (Fin.last n)), ?_⟩
          ext l; refine Fin.lastCases ?_ ?_ l <;> simp
      rw [hsnocBij, ← Finset.mul_sum, ← hNs_q]
      field_simp [hNA'Pos.ne', hNsPos.ne', hqRPos.ne']
    have hLweByS : LWE_at e' = (1 / N_s) * ∑ s : Fin n → ZMod q, termLWE s := by
      dsimp only [LWE_at, termLWE, D_red]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      have hconst : (1 / (N_A * N_s * N_e)) * ((1 / (N_w * N_s)) *
          ∑ s : Fin n → ZMod q, ∑ A : Matrix (Fin m) (Fin n) (ZMod q),
            ∑ idx : Fin m → Fin k, ∑ w : Fin m → ZMod p, ∑ z : Fin n → ZMod q,
              D (rowRepairMatrix A
                  ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
                    (A *ᵥ s + ((fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) + e'))) z) w) =
          (1 / N_s) * ((1 / (N_A * N_e * N_w * N_s)) *
            ∑ s : Fin n → ZMod q, ∑ A : Matrix (Fin m) (Fin n) (ZMod q),
              ∑ idx : Fin m → Fin k, ∑ w : Fin m → ZMod p, ∑ z : Fin n → ZMod q,
                D (rowRepairMatrix A
                    ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
                      (A *ᵥ s + ((fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) + e'))) z) w) := by
        field_simp [hNAPos.ne', hNsPos.ne', hNePos.ne', hNwPos.ne']
      rw [hconst]
      refine congrArg ((1 / N_s) * ·)
        (congrArg ((1 / (N_A * N_e * N_w * N_s)) * ·) (Finset.sum_congr rfl fun s _ => ?_))
      conv_lhs => arg 2; ext A; arg 2; ext idx; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm]
    have htermRLWE_bounds : ∀ s, 0 ≤ termRLWE s ∧ termRLWE s ≤ 1 := by
      intro s
      refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hD0 _ _), ?_⟩
      have hle : ∑ sLast : ZMod q, ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q),
          D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s sLast + e') i)) ≤
          ∑ _sLast : ZMod q, ∑ _A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hD1 _ _
      simp only [Finset.sum_const, Finset.card_univ, hqCard, nsmul_eq_mul, mul_one] at hle
      dsimp only [termRLWE]
      have hcardEq : (q : ℝ) * (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ) = N_A' * (q : ℝ) := by
        dsimp only [N_A']; ring
      rw [hcardEq] at hle
      calc (1 / (N_A' * (q : ℝ))) * _ ≤ (1 / (N_A' * (q : ℝ))) * (N_A' * (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 := by field_simp [hNA'Pos.ne', hqRPos.ne']
    have htermLWE_bounds : ∀ s, 0 ≤ termLWE s ∧ termLWE s ≤ 1 := by
      intro s
      refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hD0 _ _), ?_⟩
      have hle : ∑ z : Fin n → ZMod q, ∑ w : Fin m → ZMod p, ∑ idx : Fin m → Fin k,
          ∑ A : Matrix (Fin m) (Fin n) (ZMod q),
            D (rowRepairMatrix A
                ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
                  (A *ᵥ s + ((fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) + e'))) z) w ≤
          ∑ _z : Fin n → ZMod q, ∑ _w : Fin m → ZMod p, ∑ _idx : Fin m → Fin k,
            ∑ _A : Matrix (Fin m) (Fin n) (ZMod q), (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hD1 _ _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle
      dsimp only [termLWE]
      have hcardEq : (Fintype.card (Fin n → ZMod q) : ℝ) *
          ((Fintype.card (Fin m → ZMod p) : ℝ) *
            ((Fintype.card (Fin m → Fin k) : ℝ) *
              (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ))) =
          N_A * N_e * N_w * N_s := by
        dsimp only [N_A, N_e, N_w, N_s]; ring
      rw [hcardEq] at hle
      calc (1 / (N_A * N_e * N_w * N_s)) * _
          ≤ (1 / (N_A * N_e * N_w * N_s)) * (N_A * N_e * N_w * N_s) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 := by field_simp [hNAPos.ne', hNePos.ne', hNwPos.ne', hNsPos.ne']
    have hGoodEq : ∀ s : Fin n → ZMod q, isGood s → termLWE s = termRLWE s := by
      intro s ⟨j₀, hj₀Unit⟩
      have htileVec : Function.Bijective
          (fun wi : (Fin m → ZMod p) × (Fin m → Fin k) =>
            fun i : Fin m => lwrTilingMap k p o (wi.1 i, wi.2 i)) := by
        have h1d := lwr_tiling_bijective hk hp o
        refine ⟨?_, ?_⟩
        · rintro ⟨w₁, i₁⟩ ⟨w₂, i₂⟩ hEq
          have hpair : ∀ l : Fin m, (w₁ l, i₁ l) = (w₂ l, i₂ l) := fun l =>
            h1d.1 (congrFun hEq l)
          exact Prod.ext (funext fun l => (Prod.mk.inj (hpair l)).1)
            (funext fun l => (Prod.mk.inj (hpair l)).2)
        · intro c'
          choose wiF hwf using fun l => h1d.2 (c' l)
          exact ⟨(fun l => (wiF l).1, fun l => (wiF l).2), funext hwf⟩
      have hroundTile : ∀ (w : Fin m → ZMod p) (idx : Fin m → Fin k) (i : Fin m),
          roundToZMod q p o (lwrTilingMap k p o (w i, idx i)) = w i := by
        intro w idx i
        unfold lwrTilingMap
        apply lwr_tiling_round hk hp o (w i) (o / (p : ℤ) - ((idx i).val : ℤ))
        · have hi : ((idx i).val : ℤ) < (k : ℤ) := by exact_mod_cast (idx i).isLt
          linarith
        · have hi : (0 : ℤ) ≤ ((idx i).val : ℤ) := by exact_mod_cast Nat.zero_le (idx i).val
          linarith
      have hStepA : ∀ z : Fin n → ZMod q,
          ∑ w : Fin m → ZMod p, ∑ idx : Fin m → Fin k, ∑ A : Matrix (Fin m) (Fin n) (ZMod q),
            D (rowRepairMatrix A
                ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
                  (A *ᵥ s + ((fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) + e'))) z) w =
          ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q),
            D A' (fun i => roundToZMod q p o ((A' *ᵥ rowRepairSecret s z + e') i)) := by
        intro z
        have h1 : ∑ w : Fin m → ZMod p, ∑ idx : Fin m → Fin k, ∑ A : Matrix (Fin m) (Fin n) (ZMod q),
            D (rowRepairMatrix A
                ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
                  (A *ᵥ s + ((fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) + e'))) z) w =
            ∑ c' : Fin m → ZMod q, ∑ A : Matrix (Fin m) (Fin n) (ZMod q),
              D (rowRepairMatrix A (c' - e' - A *ᵥ s) z) (fun i => roundToZMod q p o (c' i)) := by
          rw [← Fintype.sum_prod_type']
          refine Fintype.sum_bijective
            (fun wi : (Fin m → ZMod p) × (Fin m → Fin k) =>
              fun i : Fin m => lwrTilingMap k p o (wi.1 i, wi.2 i))
            htileVec _ _ fun ⟨w, idx⟩ => ?_
          refine Finset.sum_congr rfl fun A _ => ?_
          have hdiff : ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
              (A *ᵥ s + ((fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) + e'))) =
              (fun i => lwrTilingMap k p o (w i, idx i)) - e' - A *ᵥ s := by
            ext i
            simp only [Pi.sub_apply, Pi.add_apply, lwrTilingMap, lwrRoundingErrorZ]
            push_cast; ring
          have hwEq : w = fun i => roundToZMod q p o (lwrTilingMap k p o (w i, idx i)) :=
            funext fun i => (hroundTile w idx i).symm
          dsimp only
          rw [hdiff]
          conv_lhs => arg 2; rw [hwEq]
        rw [h1, ← Fintype.sum_prod_type']
        have hPsiId : ∀ (c' : Fin m → ZMod q) (A : Matrix (Fin m) (Fin n) (ZMod q)),
            rowRepairMatrix A (c' - e' - A *ᵥ s) z *ᵥ rowRepairSecret s z + e' = c' := by
          intro c' A
          have hid : mlwrRowRepairMatrix A (c' - (A *ᵥ s + e')) z *ᵥ mlwrRowRepairSecret s z = c' - e' :=
            mlwr_ring_row_repair_identity A s z e' c'
          have hsub : c' - e' - A *ᵥ s = c' - (A *ᵥ s + e') := by ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
          change mlwrRowRepairMatrix A (c' - e' - A *ᵥ s) z *ᵥ mlwrRowRepairSecret s z + e' = c'
          rw [hsub, hid, sub_add_cancel]
        refine Fintype.sum_bijective
          (fun cA : (Fin m → ZMod q) × Matrix (Fin m) (Fin n) (ZMod q) =>
            rowRepairMatrix cA.2 (cA.1 - e' - cA.2 *ᵥ s) z)
          ?_ _ _ (fun ⟨c', A⟩ => by rw [hPsiId c' A])
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨?_, ?_⟩
        · rintro ⟨c'₁, A₁⟩ ⟨c'₂, A₂⟩ hEq
          dsimp only at hEq
          have hc'Eq : c'₁ = c'₂ := by rw [← hPsiId c'₁ A₁, hEq, hPsiId c'₂ A₂]
          subst hc'Eq
          have hcLast : c'₁ - e' - A₁ *ᵥ s = c'₁ - e' - A₂ *ᵥ s := by
            ext i
            have hlast := congrFun (congrFun hEq i) (Fin.last n)
            simpa [rowRepairMatrix, Fin.snoc_last] using hlast
          have hAEq : A₁ = A₂ := by
            ext i j
            have hj := congrFun (congrFun hEq i) (Fin.castSucc j)
            simp only [rowRepairMatrix, Fin.snoc_castSucc] at hj
            have hci := congrFun hcLast i
            rw [hci] at hj
            exact add_right_cancel hj
          exact Prod.ext rfl hAEq
        · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hqCard,
              hcardMat m n, hcardMat m (n + 1), ← pow_add]
          congr 1; ring
      let F (sLast : ZMod q) : ℝ :=
        ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q),
          D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s sLast + e') i))
      have hStepB : ∑ z : Fin n → ZMod q, F (1 - z ⬝ᵥ s) =
          ((q ^ (n - 1) : ℕ) : ℝ) * ∑ sLast : ZMod q, F sLast := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : Fin n → ZMod q => 1 - z ⬝ᵥ s)
          (fun _ _ => Finset.mem_univ _)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun sLast _ => ?_
        have hconstF : ∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod q => 1 - z ⬝ᵥ s = sLast),
            F (1 - z ⬝ᵥ s) =
            (Finset.card (Finset.univ.filter (fun z : Fin n → ZMod q => 1 - z ⬝ᵥ s = sLast)) : ℝ) *
              F sLast := by
          trans (∑ _z ∈ Finset.univ.filter (fun z : Fin n → ZMod q => 1 - z ⬝ᵥ s = sLast), F sLast)
          · refine Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
          · simp [nsmul_eq_mul]
        rw [hconstF, mlwr_good_fiber_card ⟨j₀, hj₀Unit⟩ sLast, hqCard]
      dsimp only [termLWE, termRLWE]
      simp_rw [hStepA]
      change (1 / (N_A * N_e * N_w * N_s)) * ∑ z : Fin n → ZMod q, F (1 - z ⬝ᵥ s) =
        (1 / (N_A' * (q : ℝ))) * ∑ sLast : ZMod q, F sLast
      rw [hStepB]
      have hnPos : 1 ≤ n := by have := j₀.isLt; omega
      have hqPowSplit : (q : ℝ) * ((q ^ (n - 1) : ℕ) : ℝ) = N_s := by
        rw [hNs]; push_cast
        conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
      have hdenEq : N_A * N_e * N_w * N_s = (N_A' * (q : ℝ)) * ((q ^ (n - 1) : ℕ) : ℝ) := by
        calc N_A * N_e * N_w * N_s = N_A * (N_w * N_e) * ((q : ℝ) * ((q ^ (n - 1) : ℕ) : ℝ)) := by
              rw [hqPowSplit]; ring
          _ = (N_A * N_b) * (q : ℝ) * ((q ^ (n - 1) : ℕ) : ℝ) := by rw [hNw_Ne]; ring
          _ = (N_A' * (q : ℝ)) * ((q ^ (n - 1) : ℕ) : ℝ) := by rw [hNA_Nb]
      have hpowPos : (0 : ℝ) < ((q ^ (n - 1) : ℕ) : ℝ) := by positivity
      rw [hdenEq]
      field_simp [hNA'Pos.ne', hqRPos.ne', hpowPos.ne']
    have hbadCard : Finset.card (Finset.univ.filter (fun s : Fin n → ZMod q => ¬ isGood s)) =
        (q - Nat.totient q) ^ n := by
      have hnonUnitCard : Fintype.card {x : ZMod q // ¬ IsUnit x} = q - Nat.totient q := by
        have hunitEquiv : {x : ZMod q // IsUnit x} ≃ (ZMod q)ˣ :=
          { toFun := fun ⟨x, hx⟩ => hx.unit
            invFun := fun u => ⟨(u : ZMod q), u.isUnit⟩
            left_inv := fun ⟨_, _⟩ => by ext; simp
            right_inv := fun u => Units.ext (by simp) }
        rw [Fintype.card_subtype_compl, hqCard, Fintype.card_congr hunitEquiv, ZMod.card_units_eq_totient]
      rw [← Fintype.card_subtype]
      have hbijBad : {s : Fin n → ZMod q // ¬ isGood s} ≃ (Fin n → {x : ZMod q // ¬ IsUnit x}) :=
        { toFun := fun ⟨s, hs⟩ j => ⟨s j, fun hu => hs ⟨j, hu⟩⟩
          invFun := fun v => ⟨fun j => (v j).1, fun ⟨j, hu⟩ => (v j).2 hu⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr hbijBad, Fintype.card_fun, Fintype.card_fin, hnonUnitCard]
    rw [hRlweByS, hLweByS, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hNsPos)]
    have htri : |∑ s : Fin n → ZMod q, (termRLWE s - termLWE s)| ≤
        ∑ s : Fin n → ZMod q, |termRLWE s - termLWE s| := Finset.abs_sum_le_sum_abs _ _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isGood
        (fun s => |termRLWE s - termLWE s|)] at htri
    have hgoodZero : ∑ s ∈ Finset.univ.filter isGood, |termRLWE s - termLWE s| = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [hGoodEq s (Finset.mem_filter.mp hs).2, sub_self, abs_zero]
    rw [hgoodZero, zero_add] at htri
    have hbadLe1 : ∑ s ∈ Finset.univ.filter (fun s => ¬ isGood s), |termRLWE s - termLWE s| ≤
        (Finset.card (Finset.univ.filter (fun s => ¬ isGood s)) : ℝ) := by
      calc ∑ s ∈ Finset.univ.filter (fun s => ¬ isGood s), |termRLWE s - termLWE s|
          ≤ ∑ _s ∈ Finset.univ.filter (fun s => ¬ isGood s), (1 : ℝ) := by
            refine Finset.sum_le_sum fun s _ => ?_
            obtain ⟨h0a, h1a⟩ := htermRLWE_bounds s
            obtain ⟨h0b, h1b⟩ := htermLWE_bounds s
            exact abs_le.mpr ⟨by linarith, by linarith⟩
        _ = (Finset.card (Finset.univ.filter (fun s => ¬ isGood s)) : ℝ) := by simp
    have hcardRatio : (1 / N_s) * (Finset.card (Finset.univ.filter (fun s => ¬ isGood s)) : ℝ) =
        (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ n := by
      rw [hbadCard, hNs, Nat.cast_pow, Nat.cast_pow, one_div_mul_eq_div, ← div_pow,
          Nat.cast_sub (Nat.totient_le q), sub_div, div_self hqRPos.ne']
    calc (1 / N_s) * |∑ s, (termRLWE s - termLWE s)|
        ≤ (1 / N_s) * (Finset.card (Finset.univ.filter (fun s => ¬ isGood s)) : ℝ) :=
          mul_le_mul_of_nonneg_left (le_trans htri hbadLe1) (by positivity)
      _ = (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ n := hcardRatio
  -- Average over `e' ← ψ`!
  have hRlweAvg : Exp_RLWE_Real = ∑ e' : Fin m → ZMod q, ψ e' * RLWE_at e' := by
    dsimp only [Exp_RLWE_Real, RLWE_at]
    conv_lhs =>
      arg 2; arg 2; ext A'
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    simp_rw [← Finset.mul_sum]
    ring
  have hLweAvg : Exp_LWE_Real = ∑ e' : Fin m → ZMod q, ψ e' * LWE_at e' := by
    dsimp only [Exp_LWE_Real, LWE_at]
    conv_lhs =>
      arg 2; arg 2; ext A; arg 2; ext s
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; arg 2; ext A
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    simp_rw [← Finset.mul_sum]
    ring
  have hRealDiff : |Exp_RLWE_Real - Exp_LWE_Real| ≤ (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ n := by
    rw [hRlweAvg, hLweAvg, ← Finset.sum_sub_distrib]
    calc |∑ e' : Fin m → ZMod q, (ψ e' * RLWE_at e' - ψ e' * LWE_at e')|
        ≤ ∑ e' : Fin m → ZMod q, |ψ e' * RLWE_at e' - ψ e' * LWE_at e'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ e' : Fin m → ZMod q, ψ e' * |RLWE_at e' - LWE_at e'| := by
          refine Finset.sum_congr rfl fun e' _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hψ0 e')]
      _ ≤ ∑ e' : Fin m → ZMod q, ψ e' * (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ n :=
          Finset.sum_le_sum fun e' _ => mul_le_mul_of_nonneg_left (hShiftBound e') (hψ0 e')
      _ = (∑ e' : Fin m → ZMod q, ψ e') * (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ n :=
          (Finset.sum_mul _ _ _).symm
      _ = (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ n := by rw [hψ1, one_mul]
  refine ⟨hUnifEq, hRealDiff, ?_⟩
  have hle := (abs_le.mp hRealDiff).2
  linarith

/-- **Complete Assumption-Free Finite-PMF Theorem 5.1 Security Transfer
(`reduceLWR_oneUnknown_noise_pmf_transfer_closed`)**:
Composes `lwr_noise_then_rounding_pmf_game_hybrid_reduction` directly with
`reduceLWR_oneUnknown_transfer_closed` (eliminating `hThm34` for `.oneUnknown` with
pre-rounding additive noise `addedNoise = some ψ`)! -/
theorem reduceLWR_oneUnknown_noise_pmf_transfer_closed
    {lwr : LWRParams} {m prec : ℕ} {lweTargetBits : ℚ}
    [NeZero ((lwr.q / lwr.p) * lwr.p)] [NeZero lwr.p]
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hn2 : 2 ≤ lwr.n)
    (ψ : (Fin m → ZMod ((lwr.q / lwr.p) * lwr.p)) → ℝ)
    (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : Fin m → ZMod ((lwr.q / lwr.p) * lwr.p), ψ e' = 1)
    (D : Matrix (Fin m) (Fin ((lwr.n - 1) + 1)) (ZMod ((lwr.q / lwr.p) * lwr.p)) →
      (Fin m → ZMod lwr.p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let n := lwr.n - 1
    let k := lwr.q / lwr.p
    let q := k * lwr.p
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → ZMod q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → ZMod lwr.p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → Fin k) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin n → ZMod q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (n + 1) → ZMod q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin n) (ZMod q)) (b : Fin m → ZMod q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → ZMod lwr.p, ∑ z : Fin n → ZMod q,
        D (rowRepairMatrix A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z) w
    let Exp_RLWE_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ s' : Fin (n + 1) → ZMod q,
        ∑ e' : Fin m → ZMod q, ψ e' * D A' (fun i => roundToZMod q lwr.p lwr.offset ((A' *ᵥ s' + e') i))
    let Exp_RLWE_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ w : Fin m → ZMod lwr.p,
        D A' w
    let Exp_LWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ s : Fin n → ZMod q,
        ∑ idx : Fin m → Fin k, ∑ e' : Fin m → ZMod q,
          ψ e' * D_red A (A *ᵥ s + ((fun i => ((lwrRoundingErrorZ lwr.p lwr.offset (idx i) : ℤ) : ZMod q)) + e'))
    let Exp_LWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ b : Fin m → ZMod q,
        D_red A b
    (|Exp_LWE_Real - Exp_LWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_RLWE_Real - Exp_RLWE_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits (LWR.reduceLWR lwr .oneUnknown prec)
        (Interval.point lweTargetBits) prec).lo : ℝ))) := by
  intro n k q N_A N_A' N_b N_w N_e N_s N_s' D_red Exp_RLWE_Real Exp_RLWE_Unif Exp_LWE_Real Exp_LWE_Unif hLwe
  have hpPos : 0 < lwr.p := by omega
  have hkPos : 0 < k := Nat.div_pos hpq hpPos
  have hqEq : q = lwr.q := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)
  have hPmfAll := lwr_noise_then_rounding_pmf_game_hybrid_reduction hkPos hpPos lwr.offset ψ hψ0 hψ1 D hD0 hD1
  have hUnifEq : Exp_LWE_Unif = Exp_RLWE_Unif := hPmfAll.1
  have hRealAbs : |Exp_RLWE_Real - Exp_LWE_Real| ≤ (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ n := hPmfAll.2.1
  have hThm51 : |Exp_RLWE_Real - Exp_RLWE_Unif| ≤
      |Exp_LWE_Real - Exp_LWE_Unif| + (1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)) ^ (lwr.n - 1) := by
    have htri : |Exp_RLWE_Real - Exp_RLWE_Unif| ≤ |Exp_RLWE_Real - Exp_LWE_Real| + |Exp_LWE_Real - Exp_LWE_Unif| := by
      rw [← hUnifEq]; exact abs_sub_le Exp_RLWE_Real Exp_LWE_Real Exp_LWE_Unif
    have hRealAbs' : |Exp_RLWE_Real - Exp_LWE_Real| ≤ (1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)) ^ (lwr.n - 1) := by
      simpa only [hqEq] using hRealAbs
    linarith
  have hNA'Pos : 0 < N_A' := by
    dsimp only [N_A']; exact_mod_cast (Fintype.card_pos (α := Matrix (Fin m) (Fin (n + 1)) (ZMod q)))
  have hNs'Pos : 0 < N_s' := by
    dsimp only [N_s']; exact_mod_cast (Fintype.card_pos (α := Fin (n + 1) → ZMod q))
  have hNwPos : 0 < N_w := by
    dsimp only [N_w]; exact_mod_cast (Fintype.card_pos (α := Fin m → ZMod lwr.p))
  have hRealNn : 0 ≤ Exp_RLWE_Real :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun e' _ => mul_nonneg (hψ0 e') (hD0 _ _))
  have hRealLe1 : Exp_RLWE_Real ≤ 1 := by
    dsimp only [Exp_RLWE_Real]
    have hinner : ∀ A' s',
        ∑ e' : Fin m → ZMod q, ψ e' * D A' (fun i => roundToZMod q lwr.p lwr.offset ((A' *ᵥ s' + e') i)) ≤ 1 := by
      intro A' s'
      calc ∑ e', ψ e' * D A' _ ≤ ∑ e', ψ e' * 1 :=
            Finset.sum_le_sum fun e' _ => mul_le_mul_of_nonneg_left (hD1 _ _) (hψ0 e')
        _ = 1 := by simp [hψ1]
    have hle : ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ s' : Fin (n + 1) → ZMod q,
        ∑ e' : Fin m → ZMod q, ψ e' * D A' (fun i => roundToZMod q lwr.p lwr.offset ((A' *ᵥ s' + e') i)) ≤
        ∑ _A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ _s' : Fin (n + 1) → ZMod q, (1 : ℝ) :=
      Finset.sum_le_sum fun A' _ => Finset.sum_le_sum fun s' _ => hinner A' s'
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle
    calc (1 / (N_A' * N_s')) * _ ≤ (1 / (N_A' * N_s')) * (N_A' * N_s') :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by field_simp [hNA'Pos.ne', hNs'Pos.ne']
  have hUnifNn : 0 ≤ Exp_RLWE_Unif :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hD0 _ _)
  have hUnifLe1 : Exp_RLWE_Unif ≤ 1 := by
    dsimp only [Exp_RLWE_Unif]
    have hle : ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ w : Fin m → ZMod lwr.p, D A' w ≤
        ∑ _A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ _w : Fin m → ZMod lwr.p, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hD1 _ _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle
    calc (1 / (N_A' * N_w)) * _ ≤ (1 / (N_A' * N_w)) * (N_A' * N_w) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by field_simp [hNA'Pos.ne', hNwPos.ne']
  have hLeOne : |Exp_RLWE_Real - Exp_RLWE_Unif| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact reduceLWR_oneUnknown_transfer_closed hp2 hpq hdvd hn2 hLwe hThm51 hLeOne

/-- **Concrete Zero-Hypothesis Finite-PMF Theorem 5.1 Rényi Transfer
(`reduceLWR_oneUnknown_noise_renyi_pmf_transfer_closed`)**:
Extends `reduceLWR_oneUnknown_renyi_pmf_transfer_closed` to Theorem 5.1 (`.oneUnknown` with
pre-rounding additive noise `addedNoise = some ψ`, convolved LWE error `ξ * ψ`), proving exact
density equality `Q_sim x = P_RLWE x` on the good-key subspace `G` and composing with
`translateSecurityBitsRenyi_conditional_tailcut_closed`! -/
theorem reduceLWR_oneUnknown_noise_renyi_pmf_transfer_closed
    {lwr : LWRParams} {m prec : ℕ} {lweTargetBits orderA : ℚ}
    [NeZero ((lwr.q / lwr.p) * lwr.p)] [NeZero lwr.p]
    [DecidablePred (IsUnit : ZMod ((lwr.q / lwr.p) * lwr.p) → Prop)]
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hn2 : 2 ≤ lwr.n)
    (hOrder : 1 < orderA)
    (ψ : (Fin m → ZMod ((lwr.q / lwr.p) * lwr.p)) → ℝ)
    (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : Fin m → ZMod ((lwr.q / lwr.p) * lwr.p), ψ e' = 1)
    {ε_LWE : ℝ} (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset (((Fin ((lwr.n - 1) + 1) → ZMod ((lwr.q / lwr.p) * lwr.p)) ×
      Matrix (Fin m) (Fin ((lwr.n - 1) + 1)) (ZMod ((lwr.q / lwr.p) * lwr.p))) ×
      (Fin m → ZMod ((lwr.q / lwr.p) * lwr.p)))) :
    let n := lwr.n - 1
    let k := lwr.q / lwr.p
    let q := k * lwr.p
    let red := LWR.reduceLWR lwr .oneUnknown prec
    let Ω := ((Fin (n + 1) → ZMod q) × Matrix (Fin m) (Fin (n + 1)) (ZMod q)) × (Fin m → ZMod q)
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin n, IsUnit (x.1.1 (Fin.castSucc j)))
    let P_RLWE : Ω → ℝ := fun x =>
      ψ x.2 / ((Fintype.card (Fin (n + 1) → ZMod q) : ℝ) *
        (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ))
    let simMap :
        (Fin n → ZMod q) × Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → Fin k) ×
          (Fin m → ZMod lwr.p) × (Fin n → ZMod q) × (Fin m → ZMod q) → Ω :=
      fun t =>
        ((mlwrRowRepairSecret t.1 t.2.2.2.2.1,
          mlwrRowRepairMatrix t.2.1
            ((fun i => (k : ZMod q) * ((t.2.2.2.1 i).val : ZMod q)) -
              (t.2.1 *ᵥ t.1 +
                ((fun i => ((lwrRoundingErrorZ lwr.p lwr.offset (t.2.2.1 i) : ℤ) : ZMod q)) +
                  t.2.2.2.2.2)))
            t.2.2.2.2.1),
         t.2.2.2.2.2)
    let Q_sim : Ω → ℝ := fun x =>
      (∑ t ∈ Finset.univ.filter (fun t => simMap t = x), ψ t.2.2.2.2.2) /
        ((Fintype.card (Fin n → ZMod q) : ℝ) *
         (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ) *
         (Fintype.card (Fin m → Fin k) : ℝ) *
         (Fintype.card (Fin m → ZMod lwr.p) : ℝ) *
         (Fintype.card (Fin n → ZMod q) : ℝ))
    (∑ x ∈ E ∩ G, Q_sim x ≤
      (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ)) →
    ((∑ x ∈ E ∩ G, P_RLWE x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) ∧
    ((∑ x ∈ E, P_RLWE x) ≤
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) +
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) := by
  classical
  intro n k q red Ω G P_RLWE simMap Q_sim hGameG
  have hpPos : 0 < lwr.p := by omega
  have hkPos : 0 < k := Nat.div_pos hpq hpPos
  have hqEq : q = lwr.q := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)
  have hqPos : 0 < q := Nat.mul_pos hkPos hpPos
  have hqRPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqPos
  have hn1 : 1 ≤ n := by omega
  have _ : Nonempty (Fin k) := ⟨⟨0, hkPos⟩⟩
  have ⟨_, hGuard, _, _, _, _, hStat⟩ := reduceLWR_oneUnknown_stat_bound (prec := prec) hp2 hpq hdvd hn2
  let scaleW (w : ZMod lwr.p) : ZMod q := (k : ZMod q) * ((w.val : ℕ) : ZMod q)
  let errMap (idx : Fin k) : ZMod q := ((lwrRoundingErrorZ lwr.p lwr.offset idx : ℤ) : ZMod q)
  have hTilingBij : Function.Bijective (fun wi : ZMod lwr.p × Fin k => scaleW wi.1 - errMap wi.2) := by
    have hEq : (fun wi : ZMod lwr.p × Fin k => scaleW wi.1 - errMap wi.2) =
        lwrTilingMap k lwr.p lwr.offset := by
      funext wi; unfold scaleW errMap lwrTilingMap lwrRoundingErrorZ; push_cast; ring
    rw [hEq]; exact lwr_tiling_bijective hkPos hpPos lwr.offset
  have htileVec : Function.Bijective (fun wi : (Fin m → ZMod lwr.p) × (Fin m → Fin k) =>
      fun i : Fin m => scaleW (wi.1 i) - errMap (wi.2 i)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨w₁, i₁⟩ ⟨w₂, i₂⟩ h
      have hcoord : ∀ j : Fin m, (w₁ j, i₁ j) = (w₂ j, i₂ j) := fun j =>
        hTilingBij.1 (congrFun h j)
      exact Prod.ext (funext fun j => congrArg Prod.fst (hcoord j))
        (funext fun j => congrArg Prod.snd (hcoord j))
    · intro y
      choose p hp using fun i : Fin m => hTilingBij.2 (y i)
      exact ⟨(fun i => (p i).1, fun i => (p i).2), funext hp⟩
  have hcardMat : ∀ a b : ℕ, Fintype.card (Matrix (Fin a) (Fin b) (ZMod q)) = q ^ (a * b) := by
    intro a b
    rw [← Fintype.card_congr Matrix.of, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, ZMod.card, ← pow_mul, Nat.mul_comm]
  have hNs : (Fintype.card (Fin n → ZMod q) : ℝ) = (q : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  have hNs' : (Fintype.card (Fin (n + 1) → ZMod q) : ℝ) = (q : ℝ) ^ (n + 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  have hNA : (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ) = (q : ℝ) ^ (m * n) := by
    rw [hcardMat, Nat.cast_pow]
  have hNA' : (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ) = (q : ℝ) ^ (m * (n + 1)) := by
    rw [hcardMat, Nat.cast_pow]
  have hNeNw : (Fintype.card (Fin m → Fin k) : ℝ) * (Fintype.card (Fin m → ZMod lwr.p) : ℝ) = (q : ℝ) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card]
    push_cast; rw [← mul_pow]; dsimp only [q]; push_cast; rfl
  -- Step 1: On `G`, `Q_sim x = P_RLWE x` identically!
  have hQeqP : ∀ x ∈ G, Q_sim x = P_RLWE x := by
    intro x hxG
    have hGood : ∃ j : Fin n, IsUnit (x.1.1 (Fin.castSucc j)) := (Finset.mem_filter.mp hxG).2
    let s0 : Fin n → ZMod q := fun j => x.1.1 (Fin.castSucc j)
    let sLast : ZMod q := x.1.1 (Fin.last n)
    have hx1Snoc : x.1.1 = Fin.snoc s0 sLast := by
      funext l; refine Fin.lastCases ?_ ?_ l <;> simp [s0, sLast]
    have hsumConst : ∑ t ∈ Finset.univ.filter (fun t => simMap t = x), ψ t.2.2.2.2.2 =
        ((Finset.univ.filter (fun t => simMap t = x)).card : ℝ) * ψ x.2 := by
      have hcongr : ∑ t ∈ Finset.univ.filter (fun t => simMap t = x), ψ t.2.2.2.2.2 =
          ∑ _t ∈ Finset.univ.filter (fun t => simMap t = x), ψ x.2 :=
        Finset.sum_congr rfl fun t ht => by
          have he2 : t.2.2.2.2.2 = x.2 := congrArg Prod.snd (Finset.mem_filter.mp ht).2
          rw [he2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hfiberEq : (Finset.univ.filter (fun t => simMap t = x)).card =
        (Finset.univ.filter (fun z : Fin n → ZMod q => 1 - z ⬝ᵥ s0 = sLast)).card := by
      refine Finset.card_bij (fun t _ => t.2.2.2.2.1) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        have hsec : mlwrRowRepairSecret t.1 t.2.2.2.2.1 = x.1.1 :=
          congrArg (fun u => u.1.1) ht
        have hsEq : t.1 = s0 := by
          ext j; have := congrFun hsec (Fin.castSucc j)
          simpa [mlwrRowRepairSecret, s0] using this
        have hlastEq : 1 - t.2.2.2.2.1 ⬝ᵥ t.1 = sLast := by
          have := congrFun hsec (Fin.last n)
          simpa [mlwrRowRepairSecret, sLast] using this
        rwa [hsEq] at hlastEq
      · intro t₁ ht₁ t₂ ht₂ hzEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        have he1 : t₁.2.2.2.2.2 = x.2 := congrArg Prod.snd ht₁
        have he2 : t₂.2.2.2.2.2 = x.2 := congrArg Prod.snd ht₂
        have hs1 : t₁.1 = s0 := by
          ext j; have := congrFun (congrArg (fun u => u.1.1) ht₁) (Fin.castSucc j)
          simpa [simMap, mlwrRowRepairSecret, s0] using this
        have hs2 : t₂.1 = s0 := by
          ext j; have := congrFun (congrArg (fun u => u.1.1) ht₂) (Fin.castSucc j)
          simpa [simMap, mlwrRowRepairSecret, s0] using this
        have hmat1 : mlwrRowRepairMatrix t₁.2.1
            ((fun i => scaleW (t₁.2.2.2.1 i)) - (t₁.2.1 *ᵥ s0 + ((fun i => errMap (t₁.2.2.1 i)) + x.2)))
            t₁.2.2.2.2.1 = x.1.2 := by
          rw [← hs1, ← he1]; exact congrArg (fun u => u.1.2) ht₁
        have hmat2 : mlwrRowRepairMatrix t₂.2.1
            ((fun i => scaleW (t₂.2.2.2.1 i)) - (t₂.2.1 *ᵥ s0 + ((fun i => errMap (t₂.2.2.1 i)) + x.2)))
            t₁.2.2.2.2.1 = x.1.2 := by
          rw [← hs2, ← he2, hzEq]; exact congrArg (fun u => u.1.2) ht₂
        have hc1 : (fun i => scaleW (t₁.2.2.2.1 i) - errMap (t₁.2.2.1 i)) =
            x.1.2 *ᵥ mlwrRowRepairSecret s0 t₁.2.2.2.2.1 + x.2 := by
          have hid := mlwr_ring_row_repair_identity t₁.2.1 s0 t₁.2.2.2.2.1
            ((fun i => errMap (t₁.2.2.1 i)) + x.2) (fun i => scaleW (t₁.2.2.2.1 i))
          dsimp only at hid
          change mlwrRowRepairMatrix t₁.2.1
              ((fun i => scaleW (t₁.2.2.2.1 i)) - (t₁.2.1 *ᵥ s0 + ((fun i => errMap (t₁.2.2.1 i)) + x.2)))
              t₁.2.2.2.2.1 *ᵥ mlwrRowRepairSecret s0 t₁.2.2.2.2.1 =
            (fun i => scaleW (t₁.2.2.2.1 i)) - ((fun i => errMap (t₁.2.2.1 i)) + x.2) at hid
          rw [hmat1] at hid
          ext i; have hi := congrFun hid i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linear_combination -hi
        have hc2 : (fun i => scaleW (t₂.2.2.2.1 i) - errMap (t₂.2.2.1 i)) =
            x.1.2 *ᵥ mlwrRowRepairSecret s0 t₁.2.2.2.2.1 + x.2 := by
          have hid := mlwr_ring_row_repair_identity t₂.2.1 s0 t₁.2.2.2.2.1
            ((fun i => errMap (t₂.2.2.1 i)) + x.2) (fun i => scaleW (t₂.2.2.2.1 i))
          dsimp only at hid
          change mlwrRowRepairMatrix t₂.2.1
              ((fun i => scaleW (t₂.2.2.2.1 i)) - (t₂.2.1 *ᵥ s0 + ((fun i => errMap (t₂.2.2.1 i)) + x.2)))
              t₁.2.2.2.2.1 *ᵥ mlwrRowRepairSecret s0 t₁.2.2.2.2.1 =
            (fun i => scaleW (t₂.2.2.2.1 i)) - ((fun i => errMap (t₂.2.2.1 i)) + x.2) at hid
          rw [hmat2] at hid
          ext i; have hi := congrFun hid i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linear_combination -hi
        have hwiEq : ((t₁.2.2.2.1, t₁.2.2.1) : (Fin m → ZMod lwr.p) × (Fin m → Fin k)) = (t₂.2.2.2.1, t₂.2.2.1) :=
          htileVec.1 (hc1.trans hc2.symm)
        have hwEq : t₁.2.2.2.1 = t₂.2.2.2.1 := (Prod.mk.inj hwiEq).1
        have hiEq : t₁.2.2.1 = t₂.2.2.1 := (Prod.mk.inj hwiEq).2
        have hcColEq :
            (fun i => scaleW (t₁.2.2.2.1 i)) - (t₁.2.1 *ᵥ s0 + ((fun i => errMap (t₁.2.2.1 i)) + x.2)) =
            (fun i => scaleW (t₂.2.2.2.1 i)) - (t₂.2.1 *ᵥ s0 + ((fun i => errMap (t₂.2.2.1 i)) + x.2)) := by
          ext i
          have h1 := congrFun (congrFun hmat1 i) (Fin.last n)
          have h2 := congrFun (congrFun hmat2 i) (Fin.last n)
          simp only [mlwrRowRepairMatrix, Fin.snoc_last] at h1 h2
          exact h1.trans h2.symm
        have hAEq : t₁.2.1 = t₂.2.1 := by
          ext i j
          have h1 := congrFun (congrFun hmat1 i) (Fin.castSucc j)
          have h2 := congrFun (congrFun hmat2 i) (Fin.castSucc j)
          simp only [mlwrRowRepairMatrix, Fin.snoc_castSucc] at h1 h2
          have hci := congrFun hcColEq i
          rw [hci] at h1
          exact add_right_cancel (h1.trans h2.symm)
        rcases t₁ with ⟨a₁, b₁, c₁, d₁, e₁, f₁⟩
        rcases t₂ with ⟨a₂, b₂, c₂, d₂, e₂, f₂⟩
        dsimp only at hs1 hs2 hAEq hiEq hwEq hzEq he1 he2
        rw [hs1, hs2, hAEq, hiEq, hwEq, hzEq, he1, he2]
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        let cCol : Fin m → ZMod q := fun i => x.1.2 i (Fin.last n)
        let A0 : Matrix (Fin m) (Fin n) (ZMod q) := fun i j => x.1.2 i (Fin.castSucc j) - cCol i * z j
        let c' : Fin m → ZMod q := x.1.2 *ᵥ x.1.1 + x.2
        obtain ⟨⟨w0, idx0⟩, hwi0⟩ := htileVec.2 c'
        refine ⟨(s0, A0, idx0, w0, z, x.2), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsecEq : mlwrRowRepairSecret s0 z = x.1.1 := by
          rw [hx1Snoc]; unfold mlwrRowRepairSecret; rw [hz]
        have hcColId : (fun i => scaleW (w0 i)) - (A0 *ᵥ s0 + ((fun i => errMap (idx0 i)) + x.2)) = cCol := by
          ext i
          have hwiI : scaleW (w0 i) - errMap (idx0 i) = (x.1.2 *ᵥ x.1.1) i + x.2 i := congrFun hwi0 i
          have hdotA0 : (A0 *ᵥ s0) i = (x.1.2 *ᵥ x.1.1) i - cCol i := by
            have hA0mat : mlwrRowRepairMatrix A0 cCol z = x.1.2 := by
              ext r l
              refine Fin.lastCases ?_ ?_ l
              · simp [mlwrRowRepairMatrix, cCol]
              · intro j; simp [mlwrRowRepairMatrix, A0]
            have hprod : (x.1.2 *ᵥ x.1.1) i = (A0 *ᵥ s0) i + cCol i := by
              rw [← hA0mat, ← hsecEq]
              have hid := mlwr_ring_row_repair_identity A0 s0 z 0 (A0 *ᵥ s0 + cCol)
              dsimp only at hid
              change mlwrRowRepairMatrix A0 (A0 *ᵥ s0 + cCol - (A0 *ᵥ s0 + 0)) z *ᵥ
                mlwrRowRepairSecret s0 z = A0 *ᵥ s0 + cCol - 0 at hid
              have hsub : A0 *ᵥ s0 + cCol - (A0 *ᵥ s0 + 0) = cCol := by ext r; simp
              rw [hsub, sub_zero] at hid
              exact congrFun hid i
            rw [hprod]; ring
          simp only [Pi.sub_apply, Pi.add_apply]
          rw [hdotA0]
          have : scaleW (w0 i) - ((x.1.2 *ᵥ x.1.1) i - cCol i + (errMap (idx0 i) + x.2 i)) =
              (scaleW (w0 i) - errMap (idx0 i)) - ((x.1.2 *ᵥ x.1.1) i + x.2 i) + cCol i := by ring
          rw [this, hwiI]; ring
        have hmatEq : mlwrRowRepairMatrix A0
            ((fun i => scaleW (w0 i)) - (A0 *ᵥ s0 + ((fun i => errMap (idx0 i)) + x.2))) z = x.1.2 := by
          rw [hcColId]
          ext r l
          refine Fin.lastCases ?_ ?_ l
          · simp [mlwrRowRepairMatrix, cCol]
          · intro j; simp [mlwrRowRepairMatrix, A0]
        exact Prod.ext (Prod.ext hsecEq hmatEq) rfl
    dsimp only [Q_sim, P_RLWE]
    rw [hsumConst, hfiberEq, mlwr_good_fiber_card hGood sLast, ZMod.card, hNs, hNs', hNA, hNA']
    have hmul : (q : ℝ) ^ n * (q : ℝ) ^ (m * n) *
        (Fintype.card (Fin m → Fin k) : ℝ) * (Fintype.card (Fin m → ZMod lwr.p) : ℝ) * (q : ℝ) ^ n =
        (q : ℝ) ^ (n - 1) * ((q : ℝ) ^ (n + 1) * (q : ℝ) ^ (m * (n + 1))) := by
      have h1 : (q : ℝ) ^ n * (q : ℝ) ^ (m * n) *
          (Fintype.card (Fin m → Fin k) : ℝ) * (Fintype.card (Fin m → ZMod lwr.p) : ℝ) * (q : ℝ) ^ n =
          ((Fintype.card (Fin m → Fin k) : ℝ) * (Fintype.card (Fin m → ZMod lwr.p) : ℝ)) *
            ((q : ℝ) ^ n * (q : ℝ) ^ n * (q : ℝ) ^ (m * n)) := by ring
      rw [h1, hNeNw]
      simp only [← pow_add]
      congr 1
      have : m + (n + n + m * n) = (n - 1) + ((n + 1) + m * (n + 1)) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      exact this
    rw [hmul, Nat.cast_pow]
    have hpowPos1 : (0 : ℝ) < (q : ℝ) ^ (n - 1) := pow_pos hqRPos _
    have hpowPos2 : (0 : ℝ) < (q : ℝ) ^ (n + 1) := pow_pos hqRPos _
    have hpowPos3 : (0 : ℝ) < (q : ℝ) ^ (m * (n + 1)) := pow_pos hqRPos _
    field_simp [hpowPos1.ne', hpowPos2.ne', hpowPos3.ne']
  -- Step 2: Restrict to `G_pos = G.filter (fun x => 0 < ψ x.2)` where `0 < Q_sim x = P_RLWE x`!
  let S : Finset Ω := Finset.univ
  let G_pos : Finset Ω := G.filter (fun x => 0 < ψ x.2)
  have hZeroP : ∀ x : Ω, ¬ (0 < ψ x.2) → P_RLWE x = 0 := fun x hnp => by
    have h0 : ψ x.2 = 0 := le_antisymm (not_lt.mp hnp) (hψ0 x.2)
    simp [P_RLWE, h0]
  have hZeroQ : ∀ x : Ω, ¬ (0 < ψ x.2) → Q_sim x = 0 := fun x hnp => by
    have h0 : ψ x.2 = 0 := le_antisymm (not_lt.mp hnp) (hψ0 x.2)
    dsimp only [Q_sim]
    have hsum0 : ∑ t ∈ Finset.univ.filter (fun t => simMap t = x), ψ t.2.2.2.2.2 = 0 :=
      Finset.sum_eq_zero fun t ht => by
        have he2 : t.2.2.2.2.2 = x.2 := congrArg Prod.snd (Finset.mem_filter.mp ht).2
        rw [he2, h0]
    rw [hsum0, zero_div]
  have hSumEG_P : ∑ x ∈ E ∩ G, P_RLWE x = ∑ x ∈ E ∩ G_pos, P_RLWE x := by
    symm
    refine Finset.sum_subset (Finset.inter_subset_inter (Finset.Subset.refl _) (Finset.filter_subset _ _)) fun x hx hnot => ?_
    have hnp : ¬ (0 < ψ x.2) := fun hpos => hnot (Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hx).1, Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).2, hpos⟩⟩)
    exact hZeroP x hnp
  have hSumEG_Q : ∑ x ∈ E ∩ G, Q_sim x = ∑ x ∈ E ∩ G_pos, Q_sim x := by
    symm
    refine Finset.sum_subset (Finset.inter_subset_inter (Finset.Subset.refl _) (Finset.filter_subset _ _)) fun x hx hnot => ?_
    have hnp : ¬ (0 < ψ x.2) := fun hpos => hnot (Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hx).1, Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).2, hpos⟩⟩)
    exact hZeroQ x hnp
  -- Step 3: Total bad-key probability `∑_{x ∈ S \ G_pos} P_RLWE x = ν(q)^n ≤ 2^{-red.statFloorLo}`!
  have hBadSum : ∑ x ∈ S \ G_pos, P_RLWE x = (1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)) ^ n := by
    have hSub : ∑ x ∈ S \ G_pos, P_RLWE x = ∑ x ∈ S \ G, P_RLWE x := by
      symm
      refine Finset.sum_subset (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.filter_subset _ _)) fun x hx hnot => ?_
      have hxG : x ∈ G := by
        by_contra hnG
        exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnG⟩)
      have hnp : ¬ (0 < ψ x.2) := fun hpos =>
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxG, hpos⟩)
      exact hZeroP x hnp
    rw [hSub]
    let badBase : Finset ((Fin (n + 1) → ZMod q) × Matrix (Fin m) (Fin (n + 1)) (ZMod q)) :=
      Finset.univ.filter (fun u => ∀ j : Fin n, ¬ IsUnit (u.1 (Fin.castSucc j)))
    have hProdEq : S \ G = badBase ×ˢ (Finset.univ : Finset (Fin m → ZMod q)) := by
      ext ⟨u, e'⟩
      constructor
      · intro h
        rw [Finset.mem_sdiff] at h
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun j hj =>
          h.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hj⟩⟩)⟩, Finset.mem_univ e'⟩
      · intro h
        obtain ⟨hu, _⟩ := Finset.mem_product.mp h
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hG => ?_⟩
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hG).2
        exact (Finset.mem_filter.mp hu).2 j hj
    rw [hProdEq, Finset.sum_product]
    dsimp only [P_RLWE]
    have hinner : ∀ u ∈ badBase,
        ∑ e' : Fin m → ZMod q, ψ e' / ((Fintype.card (Fin (n + 1) → ZMod q) : ℝ) *
          (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ)) =
        1 / ((Fintype.card (Fin (n + 1) → ZMod q) : ℝ) *
          (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ)) := fun _ _ => by
      rw [← Finset.sum_div, hψ1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    have hcardBad : badBase.card =
        (Fintype.card {r : ZMod q // ¬ IsUnit r}) ^ n * q *
          Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) := by
      dsimp only [badBase]
      rw [← Fintype.card_subtype]
      have hbij : {u : (Fin (n + 1) → ZMod q) × Matrix (Fin m) (Fin (n + 1)) (ZMod q) //
            ∀ j : Fin n, ¬ IsUnit (u.1 (Fin.castSucc j))} ≃
          ((Fin n → {r : ZMod q // ¬ IsUnit r}) × ZMod q) × Matrix (Fin m) (Fin (n + 1)) (ZMod q) :=
        { toFun := fun ⟨u, hu⟩ => ((fun j => ⟨u.1 (Fin.castSucc j), hu j⟩, u.1 (Fin.last n)), u.2)
          invFun := fun ⟨⟨sBad, sLast⟩, A'⟩ =>
            ⟨(Fin.snoc (fun j => (sBad j).1) sLast, A'), fun j => by simp [(sBad j).2]⟩
          left_inv := fun ⟨⟨s', A'⟩, _⟩ => by
            apply Subtype.ext; refine Prod.ext ?_ rfl
            funext l; refine Fin.lastCases ?_ ?_ l <;> simp
          right_inv := fun ⟨⟨sBad, sLast⟩, A'⟩ => by
            refine Prod.ext (Prod.ext ?_ (by simp)) rfl
            funext j; apply Subtype.ext; simp }
      rw [Fintype.card_congr hbij, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin, ZMod.card]
    have hNonUnitEq : (Fintype.card {r : ZMod q // ¬ IsUnit r} : ℝ) / (q : ℝ) =
        1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ) := by
      have hunitEquiv : {x : ZMod q // IsUnit x} ≃ (ZMod q)ˣ :=
        { toFun := fun ⟨x, hx⟩ => hx.unit
          invFun := fun u => ⟨(u : ZMod q), u.isUnit⟩
          left_inv := fun ⟨_, _⟩ => by ext; simp
          right_inv := fun u => Units.ext (by simp) }
      rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_congr hunitEquiv,
          ZMod.card_units_eq_totient, hqEq, Nat.cast_sub (Nat.totient_le lwr.q), sub_div,
          div_self (Nat.cast_ne_zero.mpr (by omega))]
    rw [hcardBad, hNs', hNA', hcardMat m (n + 1)]
    push_cast
    have hpowPosA : (0 : ℝ) < (q : ℝ) ^ (m * (n + 1)) := pow_pos hqRPos _
    have hpowPosN : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hqRPos _
    rw [← hNonUnitEq, div_pow, pow_succ (q : ℝ) n]
    field_simp [hqRPos.ne', hpowPosA.ne', hpowPosN.ne']
  have hPnn : ∀ x ∈ S, 0 ≤ P_RLWE x := fun x _ => by
    dsimp only [P_RLWE]; rw [hNs', hNA']; exact div_nonneg (hψ0 x.2) (by positivity)
  have hSumPAll : ∑ x ∈ S, P_RLWE x = 1 := by
    have hProd : S = (Finset.univ : Finset ((Fin (n + 1) → ZMod q) × Matrix (Fin m) (Fin (n + 1)) (ZMod q))) ×ˢ
        (Finset.univ : Finset (Fin m → ZMod q)) := by
      ext ⟨u, e'⟩; simp [S]
    rw [hProd, Finset.sum_product]
    dsimp only [P_RLWE]
    have hinner : ∀ u ∈ (Finset.univ : Finset ((Fin (n + 1) → ZMod q) × Matrix (Fin m) (Fin (n + 1)) (ZMod q))),
        ∑ e' : Fin m → ZMod q, ψ e' / ((Fintype.card (Fin (n + 1) → ZMod q) : ℝ) *
          (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ)) =
        1 / ((Fintype.card (Fin (n + 1) → ZMod q) : ℝ) *
          (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ)) := fun _ _ => by
      rw [← Finset.sum_div, hψ1]
    rw [Finset.sum_congr rfl hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, hNs', hNA']
    have hpos1 : (0 : ℝ) < (q : ℝ) ^ (n + 1) := pow_pos hqRPos _
    have hpos2 : (0 : ℝ) < (q : ℝ) ^ (m * (n + 1)) := pow_pos hqRPos _
    field_simp [hpos1.ne', hpos2.ne']
  have hSumPG : ∑ x ∈ G_pos, P_RLWE x ≤ 1 := by
    rw [← hSumPAll]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x hx _ => hPnn x hx)
  have hQposG : ∀ x ∈ G_pos, 0 < Q_sim x := fun x hx => by
    have hxG := (Finset.mem_filter.mp hx).1
    have hψpos := (Finset.mem_filter.mp hx).2
    rw [hQeqP x hxG]
    dsimp only [P_RLWE]; rw [hNs', hNA']; exact div_pos hψpos (by positivity)
  have hTailcutG : ∀ x ∈ G_pos, P_RLWE x ≤ (1 + (2 : ℝ) ^ (-(red.statFloorLo : ℝ))) * Q_sim x := fun x hx => by
    have hxG := (Finset.mem_filter.mp hx).1
    rw [hQeqP x hxG]
    have hposδ : 0 ≤ (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by positivity
    nlinarith [hPnn x (Finset.mem_univ x)]
  have hGameGPos : ∑ x ∈ E ∩ G_pos, Q_sim x ≤
      (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ) := by
    rwa [← hSumEG_Q]
  have hres := translateSecurityBitsRenyi_conditional_tailcut_closed (S := S) (G := G_pos) (E := E)
    red lweTargetBits orderA prec (P_LWR := P_RLWE) (Q_LWE := Q_sim) (ε_LWE := ε_LWE)
    hGuard hOrder (Finset.subset_univ _) hPnn hQposG hTailcutG hSumPG hε hLwe hGameGPos
  rw [hSumEG_P]
  exact ⟨hres.1, hres.2 (Finset.subset_univ E) (hBadSum.symm ▸ hStat)⟩

/-! #### 3. Proposition 4.1 (`000062-lwr-from-lwe`): Factor-`q` Search Converse over Finite PMFs -/

/-- **Complete Assumption-Free Finite-PMF Search Converse (`lwr_converse_search_pmf_reduction`,
Proposition 4.1 of `000062-lwr-from-lwe`)**:
Given ANY search-LWE solver `D_LWE` for `LWE(n, m, k * p, ξ)` (represented as its output probability
table `D_LWE A b s ≥ 0` on secret `s : Fin n → ZMod (k * p)`), define the dither-removing
search-LWR solver `D_LWR` for `LWR(n + 1, m, k * p, p, o)` that removes the last column `c` of `A'`,
subtracts `c` from the lifted labels `k · w`, queries `D_LWE`, and appends `1` to the output secret.
Then `Succ_LWE = (k * p : ℝ) * Succ_LWR` (hence `Succ_LWE ≤ (k * p : ℝ) * Succ_LWR`)! -/
theorem lwr_converse_search_pmf_reduction
    {m n k p : ℕ} [NeZero (k * p)] [NeZero p]
    (hk : 0 < k) (hp : 0 < p) (o : ℤ)
    (D_LWE : Matrix (Fin m) (Fin n) (ZMod (k * p)) → (Fin m → ZMod (k * p)) →
      (Fin n → ZMod (k * p)) → ℝ) :
    let q := k * p
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → Fin k) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin n → ZMod q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (n + 1) → ZMod q) : ℝ)
    let D_LWR (A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) (w : Fin m → ZMod p)
        (s' : Fin (n + 1) → ZMod q) : ℝ :=
      if s' (Fin.last n) = 1 then
        D_LWE (fun i j => A' i (Fin.castSucc j))
          (fun i => (k : ZMod q) * ((w i).val : ZMod q) - A' i (Fin.last n))
          (fun j => s' (Fin.castSucc j))
      else 0
    let Succ_LWE : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ s : Fin n → ZMod q,
        ∑ idx : Fin m → Fin k,
          D_LWE A (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) s
    let Succ_LWR : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ s' : Fin (n + 1) → ZMod q,
        D_LWR A' (fun i => roundToZMod q p o ((A' *ᵥ s') i)) s'
    Succ_LWE = (q : ℝ) * Succ_LWR ∧ Succ_LWE ≤ (q : ℝ) * Succ_LWR := by
  intro q N_A N_A' N_e N_s N_s' D_LWR Succ_LWE Succ_LWR
  have hqPos : 0 < q := Nat.mul_pos hk hp
  have hqCard : Fintype.card (ZMod q) = q := ZMod.card q
  have hpCard : Fintype.card (ZMod p) = p := ZMod.card p
  have hcardMat : ∀ a b : ℕ, Fintype.card (Matrix (Fin a) (Fin b) (ZMod q)) = q ^ (a * b) := by
    intro a b
    rw [← Fintype.card_congr Matrix.of, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, hqCard, ← pow_mul, Nat.mul_comm]
  have hNA : N_A = ((q ^ (m * n) : ℕ) : ℝ) := by dsimp only [N_A]; rw [hcardMat]
  have hNA' : N_A' = ((q ^ (m * (n + 1)) : ℕ) : ℝ) := by dsimp only [N_A']; rw [hcardMat]
  have hNe : N_e = ((k ^ m : ℕ) : ℝ) := by
    dsimp only [N_e]; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hNs : N_s = ((q ^ n : ℕ) : ℝ) := by
    dsimp only [N_s]; rw [Fintype.card_fun, Fintype.card_fin, hqCard]
  have hNs' : N_s' = ((q ^ (n + 1) : ℕ) : ℝ) := by
    dsimp only [N_s']; rw [Fintype.card_fun, Fintype.card_fin, hqCard]
  have hqRPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqPos
  have hNAPos : 0 < N_A := by rw [hNA]; positivity
  have hNA'Pos : 0 < N_A' := by rw [hNA']; positivity
  have hNePos : 0 < N_e := by rw [hNe]; positivity
  have hNsPos : 0 < N_s := by rw [hNs]; positivity
  have hNs'Pos : 0 < N_s' := by rw [hNs']; positivity
  have hNwPos : (0 : ℝ) < ((p ^ m : ℕ) : ℝ) := by exact_mod_cast (Nat.pow_pos hp (n := m))
  -- Decompose `s' = Fin.snoc s sLast` and keep only `sLast = 1`!
  have hS'split : ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ s' : Fin (n + 1) → ZMod q,
      D_LWR A' (fun i => roundToZMod q p o ((A' *ᵥ s') i)) s' =
      ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ s : Fin n → ZMod q,
        D_LWE (fun i j => A' i (Fin.castSucc j))
          (fun i => (k : ZMod q) * ((roundToZMod q p o ((A' *ᵥ Fin.snoc s 1) i)).val : ZMod q) - A' i (Fin.last n))
          s := by
    refine Finset.sum_congr rfl fun A' _ => ?_
    have hsnocBij : ∑ s' : Fin (n + 1) → ZMod q,
        D_LWR A' (fun i => roundToZMod q p o ((A' *ᵥ s') i)) s' =
        ∑ s : Fin n → ZMod q, ∑ sLast : ZMod q,
          D_LWR A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s sLast) i)) (Fin.snoc s sLast) := by
      conv_rhs => rw [← Fintype.sum_prod_type']
      symm
      refine Fintype.sum_bijective
        (fun pr : (Fin n → ZMod q) × ZMod q => Fin.snoc (α := fun _ => ZMod q) pr.1 pr.2)
        ?_ _ _ (fun _ => rfl)
      refine ⟨?_, ?_⟩
      · rintro ⟨s₁, l₁⟩ ⟨s₂, l₂⟩ h
        have hs : s₁ = s₂ := by
          ext j; have := congrFun h (Fin.castSucc j); simpa [Fin.snoc_castSucc] using this
        have hl : l₁ = l₂ := by
          have := congrFun h (Fin.last n); simpa [Fin.snoc_last] using this
        exact Prod.ext hs hl
      · intro s'
        refine ⟨(fun j => s' (Fin.castSucc j), s' (Fin.last n)), ?_⟩
        ext l; refine Fin.lastCases ?_ ?_ l <;> simp
    rw [hsnocBij]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (1 : ZMod q)]
    · simp [D_LWR]
    · intro sLast _ hsNe
      simp [D_LWR, hsNe]
    · intro h; exact absurd (Finset.mem_univ (1 : ZMod q)) h
  -- Decompose `A'` into `(A, c)` via `Fin.snoc` per row: `A' *ᵥ Fin.snoc s 1 = A *ᵥ s + c`!
  have hA'split : ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ s : Fin n → ZMod q,
      D_LWE (fun i j => A' i (Fin.castSucc j))
        (fun i => (k : ZMod q) * ((roundToZMod q p o ((A' *ᵥ Fin.snoc s 1) i)).val : ZMod q) - A' i (Fin.last n))
        s =
      ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ c : Fin m → ZMod q, ∑ s : Fin n → ZMod q,
        D_LWE A
          (fun i => (k : ZMod q) * ((roundToZMod q p o ((A *ᵥ s + c) i)).val : ZMod q) - c i)
          s := by
    conv_rhs => rw [← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_bijective
      (fun Ac : Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q) =>
        Matrix.of (fun i : Fin m => Fin.snoc (α := fun _ => ZMod q) (Ac.1 i) (Ac.2 i)))
      ?_ _ _ (fun ⟨A, c⟩ => ?_)
    · refine ⟨?_, ?_⟩
      · rintro ⟨A₁, c₁⟩ ⟨A₂, c₂⟩ h
        have hA : A₁ = A₂ := by
          ext i j; have := congrFun (congrFun h i) (Fin.castSucc j); simpa using this
        have hc : c₁ = c₂ := by
          ext i; have := congrFun (congrFun h i) (Fin.last n); simpa using this
        exact Prod.ext hA hc
      · intro A'
        refine ⟨(fun i j => A' i (Fin.castSucc j), fun i => A' i (Fin.last n)), ?_⟩
        ext i l; refine Fin.lastCases ?_ ?_ l <;> simp
    · refine Finset.sum_congr rfl fun s _ => ?_
      have hmul : (Matrix.of (fun i : Fin m => Fin.snoc (α := fun _ => ZMod q) (A i) (c i))) *ᵥ Fin.snoc s 1 =
          A *ᵥ s + c := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.of_apply,
          Fin.snoc_castSucc, Fin.snoc_last, mul_one, Pi.add_apply]
      have hinit : (fun i j => (Matrix.of (fun i : Fin m => Fin.snoc (α := fun _ => ZMod q) (A i) (c i))) i (Fin.castSucc j)) = A := by
        ext i j; simp
      have hlast : (fun i => (Matrix.of (fun i : Fin m => Fin.snoc (α := fun _ => ZMod q) (A i) (c i))) i (Fin.last n)) = c := by
        ext i; simp
      rw [hmul, hinit]
      congr 1; ext i; simp
  -- Dither lemma: for each `(A, s)`, `∑ c, D_LWE A (k · round(A s + c) - c) s = p^m * ∑ idx, D_LWE A (A s + e(idx)) s`!
  have hDither : ∀ (A : Matrix (Fin m) (Fin n) (ZMod q)) (s : Fin n → ZMod q),
      ∑ c : Fin m → ZMod q,
        D_LWE A (fun i => (k : ZMod q) * ((roundToZMod q p o ((A *ᵥ s + c) i)).val : ZMod q) - c i) s =
      ((p ^ m : ℕ) : ℝ) * ∑ idx : Fin m → Fin k,
        D_LWE A (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) s := by
    intro A s
    -- Shift `x = A *ᵥ s + c` (so `c = x - A *ᵥ s`)
    have hshift : ∑ c : Fin m → ZMod q,
        D_LWE A (fun i => (k : ZMod q) * ((roundToZMod q p o ((A *ᵥ s + c) i)).val : ZMod q) - c i) s =
        ∑ x : Fin m → ZMod q,
          D_LWE A (fun i => (k : ZMod q) * ((roundToZMod q p o (x i)).val : ZMod q) - (x i - (A *ᵥ s) i)) s := by
      refine Fintype.sum_bijective (fun c : Fin m → ZMod q => A *ᵥ s + c)
        (Equiv.addLeft (A *ᵥ s)).bijective _ _ fun c => ?_
      congr 1; ext i; simp only [Pi.add_apply, add_sub_cancel_left]
    rw [hshift]
    -- Apply tiling bijection `(w, idx) ↦ fun i => lwrTilingMap k p o (w i, idx i)`!
    have htileVec : Function.Bijective
        (fun wi : (Fin m → ZMod p) × (Fin m → Fin k) =>
          fun i : Fin m => lwrTilingMap k p o (wi.1 i, wi.2 i)) := by
      have h1d := lwr_tiling_bijective hk hp o
      refine ⟨?_, ?_⟩
      · rintro ⟨w₁, i₁⟩ ⟨w₂, i₂⟩ hEq
        have hpair : ∀ l : Fin m, (w₁ l, i₁ l) = (w₂ l, i₂ l) := fun l =>
          h1d.1 (congrFun hEq l)
        exact Prod.ext (funext fun l => (Prod.mk.inj (hpair l)).1)
          (funext fun l => (Prod.mk.inj (hpair l)).2)
      · intro x
        choose wiF hwf using fun l => h1d.2 (x l)
        exact ⟨(fun l => (wiF l).1, fun l => (wiF l).2), funext hwf⟩
    have hroundTile : ∀ (w : Fin m → ZMod p) (idx : Fin m → Fin k) (i : Fin m),
        roundToZMod q p o (lwrTilingMap k p o (w i, idx i)) = w i := by
      intro w idx i
      unfold lwrTilingMap
      apply lwr_tiling_round hk hp o (w i) (o / (p : ℤ) - ((idx i).val : ℤ))
      · have hi : ((idx i).val : ℤ) < (k : ℤ) := by exact_mod_cast (idx i).isLt
        linarith
      · have hi : (0 : ℤ) ≤ ((idx i).val : ℤ) := by exact_mod_cast Nat.zero_le (idx i).val
        linarith
    have htileSum : ∑ x : Fin m → ZMod q,
        D_LWE A (fun i => (k : ZMod q) * ((roundToZMod q p o (x i)).val : ZMod q) - (x i - (A *ᵥ s) i)) s =
        ∑ w : Fin m → ZMod p, ∑ idx : Fin m → Fin k,
          D_LWE A (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) s := by
      rw [← Fintype.sum_prod_type']
      symm
      refine Fintype.sum_bijective
        (fun wi : (Fin m → ZMod p) × (Fin m → Fin k) =>
          fun i : Fin m => lwrTilingMap k p o (wi.1 i, wi.2 i))
        htileVec _ _ fun ⟨w, idx⟩ => ?_
      congr 1; ext i
      rw [hroundTile w idx i]
      simp only [Pi.add_apply, lwrTilingMap, lwrRoundingErrorZ]
      push_cast; ring
    rw [htileSum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hpCard, nsmul_eq_mul]
  have hEq : Succ_LWE = (q : ℝ) * Succ_LWR := by
    dsimp only [Succ_LWE, Succ_LWR]
    rw [hS'split, hA'split]
    have hcomm : ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ c : Fin m → ZMod q, ∑ s : Fin n → ZMod q,
        D_LWE A (fun i => (k : ZMod q) * ((roundToZMod q p o ((A *ᵥ s + c) i)).val : ZMod q) - c i) s =
        ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ s : Fin n → ZMod q,
          ((p ^ m : ℕ) : ℝ) * ∑ idx : Fin m → Fin k,
            D_LWE A (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) s := by
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => hDither A s
    rw [hcomm]
    simp_rw [← Finset.mul_sum]
    have hNA'_eq : N_A' = N_A * (N_e * ((p ^ m : ℕ) : ℝ)) := by
      rw [hNA', hNA, hNe]; dsimp only [q]; push_cast
      rw [← mul_pow, ← pow_add, Nat.mul_add, Nat.mul_one]
    have hNs'_eq : N_s' = N_s * (q : ℝ) := by
      rw [hNs', hNs]; push_cast; rw [pow_succ]
    rw [hNA'_eq, hNs'_eq]
    field_simp [hNAPos.ne', hNsPos.ne', hNePos.ne', hNwPos.ne', hqRPos.ne']
  exact ⟨hEq, hEq.le⟩

/-- **Assumption-Free Finite-PMF Converse Bit-Security Bound (`lwr_converse_search_pmf_bits`,
Proposition 4.1)**:
Composes `lwr_converse_search_pmf_reduction` with `lwr_converse_search_bits` (eliminating `hconv`!):
any search-LWE solver with success probability `≥ 2^{-lam_LWE}` on `LWE(n, m, k * p, ξ)` gives a
search-LWR solver with success probability `≥ 2^{-(lam_LWE + log₂ (k * p))}` on `LWR(n + 1, m, k * p, p, o)`! -/
theorem lwr_converse_search_pmf_bits
    {m n k p : ℕ} [NeZero (k * p)] [NeZero p]
    (hk : 0 < k) (hp : 0 < p) (o : ℤ) {lam_LWE : ℝ}
    (D_LWE : Matrix (Fin m) (Fin n) (ZMod (k * p)) → (Fin m → ZMod (k * p)) →
      (Fin n → ZMod (k * p)) → ℝ) :
    let q := k * p
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → Fin k) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin n → ZMod q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (n + 1) → ZMod q) : ℝ)
    let D_LWR (A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) (w : Fin m → ZMod p)
        (s' : Fin (n + 1) → ZMod q) : ℝ :=
      if s' (Fin.last n) = 1 then
        D_LWE (fun i j => A' i (Fin.castSucc j))
          (fun i => (k : ZMod q) * ((w i).val : ZMod q) - A' i (Fin.last n))
          (fun j => s' (Fin.castSucc j))
      else 0
    let Succ_LWE : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ s : Fin n → ZMod q,
        ∑ idx : Fin m → Fin k,
          D_LWE A (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) s
    let Succ_LWR : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ s' : Fin (n + 1) → ZMod q,
        D_LWR A' (fun i => roundToZMod q p o ((A' *ᵥ s') i)) s'
    (2 : ℝ) ^ (-lam_LWE) ≤ Succ_LWE →
    (2 : ℝ) ^ (-(lam_LWE + Real.logb 2 (q : ℝ))) ≤ Succ_LWR := by
  intro q N_A N_A' N_e N_s N_s' D_LWR Succ_LWE Succ_LWR hlwe
  have hconv := (lwr_converse_search_pmf_reduction hk hp o D_LWE).2
  exact lwr_converse_search_bits (Nat.mul_pos hk hp) hconv hlwe

/-! #### 4. Complete PMF Soundness for `shortSecretNonUnitUpper` & `peakInverseMass` -/

/-- For any prime power `q = r^e` (`r` prime, `e ≥ 1`), the non-unit fraction `ν(q) = 1 - φ(q)/q`
equals `1 / r ≤ 1 / 2`. -/
theorem nonUnit_le_half_of_isPrimePow {q : ℕ} (hpp : IsPrimePow q) :
    1 - (Nat.totient q : ℝ) / (q : ℝ) ≤ 1 / 2 := by
  rcases (isPrimePow_nat_iff q).mp hpp with ⟨r, e, hrPrime, hePos, rfl⟩
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrPrime.two_le
  have hrPos : (0 : ℝ) < (r : ℝ) := by linarith
  have htot : Nat.totient (r ^ e) = r ^ (e - 1) * (r - 1) := Nat.totient_prime_pow hrPrime hePos
  have hpow : r ^ e = r ^ (e - 1) * r := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
  have hpowRPos : (0 : ℝ) < ((r ^ (e - 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.pow_pos hrPrime.pos (n := e - 1))
  have heq : 1 - (Nat.totient (r ^ e) : ℝ) / ((r ^ e : ℕ) : ℝ) = 1 / (r : ℝ) := by
    rw [htot, hpow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hrPrime.one_le, Nat.cast_one]
    field_simp [hpowRPos.ne', hrPos.ne']
    ring
  rw [heq]
  exact one_div_le_one_div_of_le (by norm_num) hr2

/-- **Prime-Power Rounding-Error Non-Unit Density (`shortSecretNonUnitUpper_none_sound`)**:
For any prime-power modulus `q = k * p` (`k ≥ 2`, `p ≥ 1`) and ANY finite additive noise PMF
`ψ : ZMod q → ℝ`, the non-unit probability of the convolved error `ξ * ψ` (including pure rounding
error `ξ` when `ψ = δ_0`) equals `1 - φ(q)/q ≤ 1/2 = LWR.shortSecretNonUnitUpper q n k none`! -/
theorem shortSecretNonUnitUpper_none_sound {q n k p : ℕ} [NeZero q] [NeZero p]
    [DecidablePred (IsUnit : ZMod q → Prop)]
    (hq : q = k * p) (hpp : IsPrimePow q) (hk2 : 2 ≤ k) (hp : 0 < p) (o : ℤ)
    (ψ : ZMod q → ℝ) (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : ZMod q, ψ e' = 1) :
    (1 / (k : ℝ)) * ∑ idx : Fin k, ∑ e' : ZMod q,
      ψ e' * (if ¬ IsUnit (((lwrRoundingErrorZ p o idx : ℤ) : ZMod q) + e') then (1 : ℝ) else 0) ≤
    (LWR.shortSecretNonUnitUpper q n k none : ℝ) := by
  have hkPos : 0 < k := by omega
  have hq2 : 2 ≤ q := by
    have : 2 * 1 ≤ k * p := Nat.mul_le_mul hk2 hp
    omega
  have hr2 : 2 ≤ LWR.smallestPrimeFactor q := smallestPrimeFactor_ge_two hq2
  have hupper : LWR.shortSecretNonUnitUpper q n k none = 1 / 2 := by
    unfold LWR.shortSecretNonUnitUpper
    rw [ite_eq_right (show ¬ LWR.smallestPrimeFactor q < 2 by omega)]
    simp [hk2]
  rw [hupper]
  push_cast
  -- Show the LHS equals `1 - φ(q) / q` identically (following `Tests/Errors.lean`: `nonUnit_convolution`)!
  rcases (isPrimePow_nat_iff q).mp hpp with ⟨r, e, hrPrime, hePos, hqPow⟩
  have hrDvdK : r ∣ k := by
    have hkDvd : k ∣ r ^ e := ⟨p, by rw [hqPow, hq]⟩
    rcases (Nat.dvd_prime_pow hrPrime).mp hkDvd with ⟨i, _, rfl⟩
    exact dvd_pow_self r (by rintro rfl; simp at hk2)
  have hrDvdQ : r ∣ q := by rw [← hqPow]; exact dvd_pow_self r (by omega)
  let π : ZMod q →+* ZMod r := ZMod.castHom hrDvdQ (ZMod r)
  have _ : NeZero r := ⟨hrPrime.ne_zero⟩
  have hunitIff : ∀ y : ZMod q, IsUnit y ↔ π y ≠ 0 := by
    intro y
    have hcop : IsUnit y ↔ y.val.Coprime q := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y]
      exact ZMod.isUnit_iff_coprime y.val q
    have hcopR : y.val.Coprime q ↔ ¬ (r ∣ y.val) := by
      set v : ℕ := y.val
      rw [← hqPow, Nat.coprime_pow_right_iff hePos, Nat.coprime_comm, hrPrime.coprime_iff_not_dvd]
    rw [hcop, hcopR]
    constructor
    · intro hnd h0
      apply hnd
      have hcast : (y.val : ZMod r) = 0 := by
        simpa [π] using h0
      exact (ZMod.natCast_eq_zero_iff y.val r).mp hcast
    · intro hne hdvd
      apply hne
      have hcast : (y.val : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff y.val r).mpr hdvd
      simpa [π] using hcast
  have hkZeroR : π (k : ZMod q) = 0 := by
    have : (k : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff k r).mpr hrDvdK
    simpa [π] using this
  have hunitShift : ∀ (w : ZMod p) (x : ZMod q),
      IsUnit ((k : ZMod q) * ((w.val : ℕ) : ZMod q) - x) ↔ IsUnit x := by
    intro w x
    rw [hunitIff, hunitIff, map_sub, map_mul, hkZeroR, zero_mul, zero_sub, neg_ne_zero]
  -- Now prove the LHS equals `1 - φ(q) / q` identically via `lwr_tiling_bijective`!
  have hqPos : 0 < q := by omega
  have hqRPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqPos
  have hkRPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkPos
  have hpRPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hinnerEq : ∀ e' : ZMod q,
      (1 / (k : ℝ)) * ∑ idx : Fin k,
        (if ¬ IsUnit (((lwrRoundingErrorZ p o idx : ℤ) : ZMod q) + e') then (1 : ℝ) else 0) =
      1 - (Nat.totient q : ℝ) / (q : ℝ) := by
    intro e'
    -- Multiply by `p` via sum over `w : ZMod p` and use `lwr_tiling_bijective`!
    have hsumP : (p : ℝ) * ∑ idx : Fin k,
        (if ¬ IsUnit (((lwrRoundingErrorZ p o idx : ℤ) : ZMod q) + e') then (1 : ℝ) else 0) =
        ∑ w : ZMod p, ∑ idx : Fin k,
          (if ¬ IsUnit ((k : ZMod q) * ((w.val : ℕ) : ZMod q) -
            (((lwrRoundingErrorZ p o idx : ℤ) : ZMod q) + e')) then (1 : ℝ) else 0) := by
      have hconst : ∀ w : ZMod p,
          ∑ idx : Fin k,
            (if ¬ IsUnit ((k : ZMod q) * ((w.val : ℕ) : ZMod q) -
              (((lwrRoundingErrorZ p o idx : ℤ) : ZMod q) + e')) then (1 : ℝ) else 0) =
          ∑ idx : Fin k,
            (if ¬ IsUnit (((lwrRoundingErrorZ p o idx : ℤ) : ZMod q) + e') then (1 : ℝ) else 0) := by
        intro w
        refine Finset.sum_congr rfl fun idx _ => ?_
        simp only [hunitShift]
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hbijSum : ∑ w : ZMod p, ∑ idx : Fin k,
        (if ¬ IsUnit ((k : ZMod q) * ((w.val : ℕ) : ZMod q) -
          (((lwrRoundingErrorZ p o idx : ℤ) : ZMod q) + e')) then (1 : ℝ) else 0) =
        ∑ x : ZMod q, (if ¬ IsUnit x then (1 : ℝ) else 0) := by
      -- First rewrite `(k * w - e_idx) - e'` using `lwr_tiling_bijective` + translation `- e'`!
      have htile : Function.Bijective
          (fun wi : ZMod p × Fin k =>
            (k : ZMod q) * ((wi.1.val : ℕ) : ZMod q) - ((lwrRoundingErrorZ p o wi.2 : ℤ) : ZMod q)) := by
        subst hq
        have heq : (fun wi : ZMod p × Fin k =>
            (k : ZMod (k * p)) * ((wi.1.val : ℕ) : ZMod (k * p)) -
              ((lwrRoundingErrorZ p o wi.2 : ℤ) : ZMod (k * p))) =
            lwrTilingMap k p o := by
          funext wi; unfold lwrTilingMap lwrRoundingErrorZ; push_cast; ring
        rw [heq]; exact lwr_tiling_bijective hkPos hp o
      have hcomp : Function.Bijective
          (fun wi : ZMod p × Fin k =>
            (k : ZMod q) * ((wi.1.val : ℕ) : ZMod q) -
              (((lwrRoundingErrorZ p o wi.2 : ℤ) : ZMod q) + e')) := by
        have heq : (fun wi : ZMod p × Fin k =>
            (k : ZMod q) * ((wi.1.val : ℕ) : ZMod q) -
              (((lwrRoundingErrorZ p o wi.2 : ℤ) : ZMod q) + e')) =
            (fun y : ZMod q => y - e') ∘
              (fun wi : ZMod p × Fin k =>
                (k : ZMod q) * ((wi.1.val : ℕ) : ZMod q) - ((lwrRoundingErrorZ p o wi.2 : ℤ) : ZMod q)) := by
          funext wi; simp only [Function.comp_apply]; ring
        rw [heq]
        exact (Equiv.subRight e').bijective.comp htile
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_bijective _ hcomp _ _ fun _ => rfl
    have hnonUnitCount : ∑ x : ZMod q, (if ¬ IsUnit x then (1 : ℝ) else 0) =
        ((q - Nat.totient q : ℕ) : ℝ) := by
      have hunitEquiv : {x : ZMod q // IsUnit x} ≃ (ZMod q)ˣ :=
        { toFun := fun ⟨x, hx⟩ => hx.unit
          invFun := fun u => ⟨(u : ZMod q), u.isUnit⟩
          left_inv := fun ⟨_, _⟩ => by ext; simp
          right_inv := fun u => Units.ext (by simp) }
      rw [Finset.sum_boole, ← Fintype.card_subtype, Fintype.card_subtype_compl,
          ZMod.card, Fintype.card_congr hunitEquiv, ZMod.card_units_eq_totient]
    have hkpR : (q : ℝ) = (k : ℝ) * (p : ℝ) := by exact_mod_cast hq
    have hsumEq : ∑ idx : Fin k,
        (if ¬ IsUnit (((lwrRoundingErrorZ p o idx : ℤ) : ZMod q) + e') then (1 : ℝ) else 0) =
        ((q - Nat.totient q : ℕ) : ℝ) / (p : ℝ) := by
      have h := hsumP.trans (hbijSum.trans hnonUnitCount)
      exact (eq_div_iff hpRPos.ne').mpr (by linarith)
    rw [hsumEq, Nat.cast_sub (Nat.totient_le q), hkpR]
    field_simp [hkRPos.ne', hpRPos.ne']
  have hlhsEq : (1 / (k : ℝ)) * ∑ idx : Fin k, ∑ e' : ZMod q,
      ψ e' * (if ¬ IsUnit (((lwrRoundingErrorZ p o idx : ℤ) : ZMod q) + e') then (1 : ℝ) else 0) =
      1 - (Nat.totient q : ℝ) / (q : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ e' : ZMod q,
        (1 / (k : ℝ)) * ∑ idx : Fin k,
          ψ e' * (if ¬ IsUnit (((lwrRoundingErrorZ p o idx : ℤ) : ZMod q) + e') then (1 : ℝ) else 0) =
        ψ e' * (1 - (Nat.totient q : ℝ) / (q : ℝ)) := by
      intro e'
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (k : ℝ)) (ψ e'), mul_assoc, hinnerEq e']
    simp_rw [hterm]
    rw [← Finset.sum_mul, hψ1, one_mul]
  rw [hlhsEq]
  exact nonUnit_le_half_of_isPrimePow hpp

/-- **Exact `tUniformPMF` Non-Unit Probability Soundness (`shortSecretNonUnitUpper_tUniform_sound`)**:
For any `q ≥ 2` (`r = LWR.smallestPrimeFactor q`) and `b : ℕ`, the exact probability under
`tUniformPMF b` on `[-2^b, 2^b]` that a sample is divisible by `r` equals
`(LWR.shortSecretNonUnitUpper q n k (some (.tUniform b)) : ℝ)`! -/
theorem shortSecretNonUnitUpper_tUniform_sound {q n k b : ℕ} (hq : 2 ≤ q) :
    let r : ℤ := (LWR.smallestPrimeFactor q : ℤ)
    let M : ℤ := ((2 ^ b : ℕ) : ℤ)
    (∑ z ∈ (Finset.Icc (-M) M).filter (fun z : ℤ => r ∣ z), tUniformPMF b z) =
      (LWR.shortSecretNonUnitUpper q n k (some (.tUniform b)) : ℝ) := by
  intro r M
  have hMpos : (1 : ℤ) ≤ M := by dsimp only [M]; exact_mod_cast (Nat.one_le_two_pow (n := b))
  have hpow : ((2 ^ (b + 2) : ℕ) : ℝ) = 2 * ((2 ^ (b + 1) : ℕ) : ℝ) := by
    rw [pow_succ]; push_cast; ring
  have havg : ∀ x : ℤ,
      tUniformPMF b x =
        (1 / 2 : ℝ) * (if x ∈ Finset.Icc (-M) (M - 1) then 1 / ((2 ^ (b + 1) : ℕ) : ℝ) else 0) +
        (1 / 2 : ℝ) * (if x ∈ Finset.Icc (-M + 1) M then 1 / ((2 ^ (b + 1) : ℕ) : ℝ) else 0) := by
    intro x
    unfold tUniformPMF
    simp only [Finset.mem_Icc]
    by_cases h1 : x = -M
    · subst h1
      rw [ite_eq_left (Or.inl rfl), ite_eq_left (by omega : -M ≤ -M ∧ -M ≤ M - 1),
          ite_eq_right (by omega : ¬ (-M + 1 ≤ -M ∧ -M ≤ M)), hpow]; ring
    · by_cases h2 : x = M
      · subst h2
        rw [ite_eq_left (Or.inr rfl), ite_eq_right (by omega : ¬ (-M ≤ M ∧ M ≤ M - 1)),
            ite_eq_left (by omega : -M + 1 ≤ M ∧ M ≤ M), hpow]; ring
      · rw [ite_eq_right (by tauto : ¬ (x = -M ∨ x = M))]
        by_cases h3 : -M < x ∧ x < M
        · rw [ite_eq_left h3, ite_eq_left (by omega : -M ≤ x ∧ x ≤ M - 1),
              ite_eq_left (by omega : -M + 1 ≤ x ∧ x ≤ M)]; ring
        · rw [ite_eq_right h3, ite_eq_right (by omega : ¬ (-M ≤ x ∧ x ≤ M - 1)),
              ite_eq_right (by omega : ¬ (-M + 1 ≤ x ∧ x ≤ M))]; ring
  simp_rw [havg, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  have hf1 : ((Finset.Icc (-M) M).filter (fun z : ℤ => r ∣ z)).filter (· ∈ Finset.Icc (-M) (M - 1)) =
      (Finset.Icc (-M) (M - 1)).filter (fun z : ℤ => r ∣ z) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨_, _⟩, hd⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, hd⟩
    · rintro ⟨⟨h1, h2⟩, hd⟩; exact ⟨⟨⟨by omega, by omega⟩, hd⟩, h1, h2⟩
  have hf2 : ((Finset.Icc (-M) M).filter (fun z : ℤ => r ∣ z)).filter (· ∈ Finset.Icc (-M + 1) M) =
      (Finset.Icc (-M + 1) M).filter (fun z : ℤ => r ∣ z) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨_, _⟩, hd⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, hd⟩
    · rintro ⟨⟨h1, h2⟩, hd⟩; exact ⟨⟨⟨by omega, by omega⟩, hd⟩, h1, h2⟩
  rw [hf1, hf2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hnegCard : ((Finset.Icc (-M + 1) M).filter (fun z : ℤ => r ∣ z)).card =
      ((Finset.Icc (-M) (M - 1)).filter (fun z : ℤ => r ∣ z)).card := by
    refine Finset.card_nbij' (fun z : ℤ => -z) (fun z : ℤ => -z) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨hmem, hdvd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmem
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_neg.mpr hdvd⟩) <;>
        (dsimp only; omega)
    · intro z hz
      obtain ⟨hmem, hdvd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmem
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_neg.mpr hdvd⟩) <;>
        (dsimp only; omega)
    · intro z _; exact neg_neg z
    · intro z _; exact neg_neg z
  rw [hnegCard]
  have hloLeHi : -M ≤ M - 1 := by omega
  have hu := shortSecretNonUnitUpper_uniform_sound (n := n) (k := k) hq hloLeHi
  have hr2 : 2 ≤ LWR.smallestPrimeFactor q := smallestPrimeFactor_ge_two hq
  have heq : LWR.shortSecretNonUnitUpper q n k (some (.uniform (-M) (M - 1))) =
      LWR.shortSecretNonUnitUpper q n k (some (.tUniform b)) := by
    unfold LWR.shortSecretNonUnitUpper
    simp only [ite_eq_right (show ¬ LWR.smallestPrimeFactor q < 2 by omega)]
    rw [ite_eq_right (show ¬ (M - 1) < -M by omega)]
  have huR : (((Finset.Icc (-M) (M - 1)).filter (fun z : ℤ => r ∣ z)).card : ℝ) /
      ((Finset.Icc (-M) (M - 1)).card : ℝ) =
      (LWR.shortSecretNonUnitUpper q n k (some (.tUniform b)) : ℝ) := by
    have hqCast := congrArg (fun x : ℚ => (x : ℝ)) (hu.trans heq)
    simpa only [Rat.cast_div, Rat.cast_natCast] using hqCast
  have hcard : (Finset.Icc (-M) (M - 1)).card = 2 ^ (b + 1) := by
    rw [Int.card_Icc]; dsimp only [M]; rw [pow_succ]; omega
  rw [← huR, hcard]; ring

/-- **Exact Sparse-Ternary Coordinate Non-Unit Density (`shortSecretNonUnitUpper_sparseTernary_sound`)**:
For any `q ≥ 2` (`r = LWR.smallestPrimeFactor q ≥ 2`), `n ≥ 1`, `pPos + mNeg ≤ n`, and ANY
sparse ternary secret vector `s : Fin n → ℤ` with `pPos` entries `+1`, `mNeg` entries `-1`, and
remaining `n - (pPos + mNeg)` entries `0`, the exact coordinate non-unit fraction
`|{i : Fin n | (r : ℤ) ∣ s i}| / n` equals `LWR.shortSecretNonUnitUpper q n k (some (.sparseTernary pPos mNeg))`! -/
theorem shortSecretNonUnitUpper_sparseTernary_sound {q n k pPos mNeg : ℕ}
    (hq : 2 ≤ q) (hn : 1 ≤ n) (hpm : pPos + mNeg ≤ n)
    (s : Fin n → ℤ)
    (hvals : ∀ i : Fin n, s i = 0 ∨ s i = 1 ∨ s i = -1)
    (hpos : (Finset.univ.filter (fun i : Fin n => s i = 1)).card = pPos)
    (hneg : (Finset.univ.filter (fun i : Fin n => s i = -1)).card = mNeg) :
    let r : ℤ := (LWR.smallestPrimeFactor q : ℤ)
    ((Finset.univ.filter (fun i : Fin n => r ∣ s i)).card : ℚ) / (n : ℚ) =
      LWR.shortSecretNonUnitUpper q n k (some (.sparseTernary pPos mNeg)) := by
  intro r
  have hr2 : 2 ≤ LWR.smallestPrimeFactor q := smallestPrimeFactor_ge_two hq
  have hrNot1 : ¬ (r ∣ (1 : ℤ)) := by
    rintro ⟨c, hc⟩
    have : (2 : ℤ) ≤ r := by dsimp only [r]; exact_mod_cast hr2
    rcases le_or_gt c 0 with hle | hgt <;> nlinarith
  have hrNotNeg1 : ¬ (r ∣ (-1 : ℤ)) := by
    rintro ⟨c, hc⟩
    apply hrNot1
    exact ⟨-c, by linarith⟩
  have hfiltEq : Finset.univ.filter (fun i : Fin n => r ∣ s i) =
      Finset.univ.filter (fun i : Fin n => s i = 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hdvd
      rcases hvals i with h0 | h1 | hm1
      · exact h0
      · rw [h1] at hdvd; exact absurd hdvd hrNot1
      · rw [hm1] at hdvd; exact absurd hdvd hrNotNeg1
    · intro h0; rw [h0]; exact dvd_zero r
  have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin n => s i = 0))
      (Finset.univ.filter (fun i : Fin n => s i = 1)) := by
    rw [Finset.disjoint_filter]; intro i _ h0 h1; omega
  have hdisj2 : Disjoint (Finset.univ.filter (fun i : Fin n => s i = 0) ∪
      Finset.univ.filter (fun i : Fin n => s i = 1))
      (Finset.univ.filter (fun i : Fin n => s i = -1)) := by
    rw [Finset.disjoint_left]
    intro i hi hnegI
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi hnegI
    rcases hi with h0 | h1 <;> omega
  have hunion : (Finset.univ.filter (fun i : Fin n => s i = 0) ∪
      Finset.univ.filter (fun i : Fin n => s i = 1)) ∪
      Finset.univ.filter (fun i : Fin n => s i = -1) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hvals i with h0 | h1 | hm1
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr hm1
  have hcardSum : (Finset.univ.filter (fun i : Fin n => s i = 0)).card + pPos + mNeg = n := by
    have h1 := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        hpos, hneg, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hcard0 : (Finset.univ.filter (fun i : Fin n => r ∣ s i)).card = n - (pPos + mNeg) := by
    rw [hfiltEq]; omega
  rw [hcard0]
  unfold LWR.shortSecretNonUnitUpper
  rw [ite_eq_right (show ¬ LWR.smallestPrimeFactor q < 2 by omega)]
  dsimp only
  have hcond : ¬ (n == 0 || decide (pPos + mNeg > n)) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]; omega
  rw [ite_eq_right hcond]

/-- **Exact Block-Binary Coordinate Non-Unit Density (`shortSecretNonUnitUpper_blockBinary_sound`)**:
For any `q ≥ 2`, `n = nb * bl ≥ 1` (`nb ≤ n`), and ANY block-binary secret vector `s : Fin n → ℤ`
with `nb` entries equal to `1` and `n - nb` entries equal to `0`, the exact coordinate non-unit
fraction equals `LWR.shortSecretNonUnitUpper q n k (some (.blockBinary nb bl))`! -/
theorem shortSecretNonUnitUpper_blockBinary_sound {q n k nb bl : ℕ}
    (hq : 2 ≤ q) (hn : 1 ≤ n) (hprod : nb * bl = n) (hnb : nb ≤ n)
    (s : Fin n → ℤ)
    (hvals : ∀ i : Fin n, s i = 0 ∨ s i = 1)
    (hones : (Finset.univ.filter (fun i : Fin n => s i = 1)).card = nb) :
    let r : ℤ := (LWR.smallestPrimeFactor q : ℤ)
    ((Finset.univ.filter (fun i : Fin n => r ∣ s i)).card : ℚ) / (n : ℚ) =
      LWR.shortSecretNonUnitUpper q n k (some (.blockBinary nb bl)) := by
  have hst := shortSecretNonUnitUpper_sparseTernary_sound (q := q) (n := n) (k := k)
    (pPos := nb) (mNeg := 0) hq hn (by omega) s
    (fun i => (hvals i).imp id Or.inl) hones
    (by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; rcases hvals i with h0 | h1 <;> omega)
  have hr2 : 2 ≤ LWR.smallestPrimeFactor q := smallestPrimeFactor_ge_two hq
  have heq : LWR.shortSecretNonUnitUpper q n k (some (.sparseTernary nb 0)) =
      LWR.shortSecretNonUnitUpper q n k (some (.blockBinary nb bl)) := by
    unfold LWR.shortSecretNonUnitUpper
    simp only [ite_eq_right (show ¬ LWR.smallestPrimeFactor q < 2 by omega)]
    have hc1 : ¬ (n == 0 || decide (nb + 0 > n)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]; omega
    have hc2 : ¬ (n == 0 || nb * bl != n || decide (nb > n)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, not_or]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [ite_eq_right hc1, ite_eq_right hc2, Nat.add_zero]
  exact hst.trans heq

/-- **Exact Block-Ternary Coordinate Non-Unit Density (`shortSecretNonUnitUpper_blockTernary_sound`)**:
For any `q ≥ 2`, `n = nb * bl ≥ 1` (`nb ≤ n`), and ANY block-ternary secret vector `s : Fin n → ℤ`
with `nb` nonzero entries in `{-1, 1}` and `n - nb` entries equal to `0`, the exact coordinate
non-unit fraction equals `LWR.shortSecretNonUnitUpper q n k (some (.blockTernary nb bl))`! -/
theorem shortSecretNonUnitUpper_blockTernary_sound {q n k nb bl : ℕ}
    (hq : 2 ≤ q) (hn : 1 ≤ n) (hprod : nb * bl = n) (hnb : nb ≤ n)
    (s : Fin n → ℤ)
    (hvals : ∀ i : Fin n, s i = 0 ∨ s i = 1 ∨ s i = -1)
    (hnz : (Finset.univ.filter (fun i : Fin n => s i ≠ 0)).card = nb) :
    let r : ℤ := (LWR.smallestPrimeFactor q : ℤ)
    ((Finset.univ.filter (fun i : Fin n => r ∣ s i)).card : ℚ) / (n : ℚ) =
      LWR.shortSecretNonUnitUpper q n k (some (.blockTernary nb bl)) := by
  set pPos := (Finset.univ.filter (fun i : Fin n => s i = 1)).card
  set mNeg := (Finset.univ.filter (fun i : Fin n => s i = -1)).card
  have hsumNb : pPos + mNeg = nb := by
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => s i = 1))
        (Finset.univ.filter (fun i : Fin n => s i = -1)) := by
      rw [Finset.disjoint_filter]; intro i _ h1 hm1; omega
    have hunion : Finset.univ.filter (fun i : Fin n => s i = 1) ∪
        Finset.univ.filter (fun i : Fin n => s i = -1) =
        Finset.univ.filter (fun i : Fin n => s i ≠ 0) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hvals i with h0 | h1 | hm1
      · simp [h0]
      · simp [h1]
      · simp [hm1]
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hnz] at hc
    exact hc
  have hst := shortSecretNonUnitUpper_sparseTernary_sound (q := q) (n := n) (k := k)
    (pPos := pPos) (mNeg := mNeg) hq hn (by omega) s hvals rfl rfl
  have hr2 : 2 ≤ LWR.smallestPrimeFactor q := smallestPrimeFactor_ge_two hq
  have heq : LWR.shortSecretNonUnitUpper q n k (some (.sparseTernary pPos mNeg)) =
      LWR.shortSecretNonUnitUpper q n k (some (.blockTernary nb bl)) := by
    unfold LWR.shortSecretNonUnitUpper
    simp only [ite_eq_right (show ¬ LWR.smallestPrimeFactor q < 2 by omega)]
    have hc1 : ¬ (n == 0 || decide (pPos + mNeg > n)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]; omega
    have hc2 : ¬ (n == 0 || nb * bl != n || decide (nb > n)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, not_or]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [ite_eq_right hc1, ite_eq_right hc2, hsumNb]
  exact hst.trans heq

/-- **Uniform Peak-Mass Soundness for `LWR.peakInverseMass` (`peakInverseMass_uniform_sound`)**:
For any uniform distribution on `[a, b]` containing `0` (`a ≤ 0 ≤ b`), the modular mass at `0 : ZMod q`
is at least `1 / LWR.peakInverseMass (.uniform a b) eta = 1 / (b - a + 1)`! -/
theorem peakInverseMass_uniform_sound {q eta : ℕ} {a b : ℤ}
    (ha : a ≤ 0) (hb : 0 ≤ b) :
    (1 : ℝ) / ((LWR.peakInverseMass (.uniform a b) eta : ℚ) : ℝ) ≤
      (((Finset.Icc a b).filter (fun z : ℤ => (z : ZMod q) = 0)).card : ℝ) /
        ((Finset.Icc a b).card : ℝ) := by
  have hpeak : LWR.peakInverseMass (.uniform a b) eta = ((b - a + 1).toNat : ℚ) := by
    unfold LWR.peakInverseMass
    simp [ha, hb]
  rw [hpeak]
  have hcardAll : (Finset.Icc a b).card = (b - a + 1).toNat := by
    rw [Int.card_Icc]; congr 1; omega
  have h0mem : (0 : ℤ) ∈ (Finset.Icc a b).filter (fun z : ℤ => (z : ZMod q) = 0) := by
    simp [Finset.mem_filter, Finset.mem_Icc, ha, hb]
  have hge1 : (1 : ℝ) ≤ (((Finset.Icc a b).filter (fun z : ℤ => (z : ZMod q) = 0)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, h0mem⟩
  have hcardPos : (0 : ℝ) < ((b - a + 1).toNat : ℝ) := by
    have : 0 < (b - a + 1).toNat := by omega
    exact_mod_cast this
  rw [hcardAll]
  push_cast
  exact div_le_div_of_nonneg_right hge1 hcardPos.le

/-- **Exact `tUniformPMF` Peak-Mass Soundness for `LWR.peakInverseMass` (`peakInverseMass_tUniform_sound`)**:
For any `b : ℕ`, the modular mass of `tUniformPMF b` on `[-2^b, 2^b]` at `0 : ZMod q` is at least
`1 / LWR.peakInverseMass (.tUniform b) eta = 1 / 2^{b + 1}`! -/
theorem peakInverseMass_tUniform_sound {q eta b : ℕ} :
    let M : ℤ := ((2 ^ b : ℕ) : ℤ)
    (1 : ℝ) / ((LWR.peakInverseMass (.tUniform b) eta : ℚ) : ℝ) ≤
      ∑ z ∈ (Finset.Icc (-M) M).filter (fun z : ℤ => (z : ZMod q) = 0), tUniformPMF b z := by
  intro M
  have hMpos : (1 : ℤ) ≤ M := by dsimp only [M]; exact_mod_cast (Nat.one_le_two_pow (n := b))
  have h0val : tUniformPMF b 0 = 1 / ((2 ^ (b + 1) : ℕ) : ℝ) := by
    unfold tUniformPMF
    rw [ite_eq_right (by omega : ¬ ((0 : ℤ) = -M ∨ (0 : ℤ) = M)),
        ite_eq_left (by omega : -M < (0 : ℤ) ∧ (0 : ℤ) < M)]
  have hpeak : ((LWR.peakInverseMass (.tUniform b) eta : ℚ) : ℝ) = ((2 ^ (b + 1) : ℕ) : ℝ) := by
    unfold LWR.peakInverseMass; norm_cast
  have hnn : ∀ z : ℤ, 0 ≤ tUniformPMF b z := fun z => by
    unfold tUniformPMF; split_ifs <;> positivity
  have h0mem : (0 : ℤ) ∈ (Finset.Icc (-M) M).filter (fun z : ℤ => (z : ZMod q) = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
  rw [hpeak, ← h0val]
  exact Finset.single_le_sum (fun z _ => hnn z) h0mem

/-- **General Narrow-Error Pigeonhole Peak-Mass Soundness (`peakInverseMass_narrow_pigeonhole_sound`)**:
For ANY finite PMF `ψ : Fin (2 * η + 1) → ℝ` supported on `[-η, η]` (`∀ i, 0 ≤ ψ i`, `∑ i, ψ i = 1`),
there exists a residue `x : ZMod q` whose modular probability mass is at least `1 / (2η + 1)`! -/
theorem peakInverseMass_narrow_pigeonhole_sound {q η : ℕ}
    (ψ : Fin (2 * η + 1) → ℝ)
    (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * η + 1), ψ i = 1) :
    ∃ x : ZMod q,
      (1 : ℝ) / ((2 * η + 1 : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * η + 1) =>
          (((i.val : ℤ) - (η : ℤ) : ℤ) : ZMod q) = x), ψ i := by
  have hpos : (0 : ℝ) < ((2 * η + 1 : ℕ) : ℝ) := by positivity
  -- By pigeonhole, some `i₀ : Fin (2 * η + 1)` satisfies `1 / (2η + 1) ≤ ψ i₀`!
  have hex : ∃ i₀ : Fin (2 * η + 1), (1 : ℝ) / ((2 * η + 1 : ℕ) : ℝ) ≤ ψ i₀ := by
    by_contra hnot
    push Not at hnot
    have hlt : ∑ i : Fin (2 * η + 1), ψ i <
        ∑ _i : Fin (2 * η + 1), ((1 : ℝ) / ((2 * η + 1 : ℕ) : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i _ => hnot i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hψ1] at hlt
    rw [mul_one_div_cancel hpos.ne'] at hlt
    exact lt_irrefl 1 hlt
  rcases hex with ⟨i₀, hi₀⟩
  refine ⟨(((i₀.val : ℤ) - (η : ℤ) : ℤ) : ZMod q), ?_⟩
  refine le_trans hi₀ ?_
  exact Finset.single_le_sum (fun i _ => hψ0 i) (by simp)

/-! #### 5. Finite-PMF Expectation & Modular Gaussian Elimination Infrastructure -/

/-- Uniform expectation `𝔼_{x ← U(α)}[f x]` over a finite type `α`. -/
def lwrUnifEx {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (1 / (Fintype.card α : ℝ)) * ∑ x : α, f x

/-- Finite-PMF expectation `𝔼_{x ← μ}[f x] = ∑ x, μ x * f x`. -/
def lwrPmfEx {α : Type*} [Fintype α] (μ : α → ℝ) (f : α → ℝ) : ℝ :=
  ∑ x : α, μ x * f x

/-- I.i.d. product PMF `μ^ι` on `ι → α`. -/
def lwrIidPMF {ι α : Type*} [Fintype ι] (μ : α → ℝ) (v : ι → α) : ℝ :=
  ∏ i : ι, μ (v i)

private theorem lwrUnifEx_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    lwrUnifEx (fun _ : α => c) = c := by
  unfold lwrUnifEx
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  simp [hpos.ne']

private theorem lwrUnifEx_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    lwrUnifEx (fun x => f x + g x) = lwrUnifEx f + lwrUnifEx g := by
  unfold lwrUnifEx; rw [Finset.sum_add_distrib, mul_add]

private theorem lwrUnifEx_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    lwrUnifEx (fun x => f x - g x) = lwrUnifEx f - lwrUnifEx g := by
  unfold lwrUnifEx; rw [Finset.sum_sub_distrib, mul_sub]

private theorem lwrUnifEx_mul_left {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    lwrUnifEx (fun x => c * f x) = c * lwrUnifEx f := by
  unfold lwrUnifEx; rw [← Finset.mul_sum]; ring

private theorem lwrUnifEx_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ lwrUnifEx f := by
  unfold lwrUnifEx; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hf x)

private theorem lwrUnifEx_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    lwrUnifEx f ≤ lwrUnifEx g := by
  unfold lwrUnifEx
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem lwrUnifEx_le_const {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ}
    (h : ∀ x, f x ≤ c) : lwrUnifEx f ≤ c :=
  (lwrUnifEx_mono h).trans_eq (lwrUnifEx_const c)

private theorem lwrUnifEx_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    lwrUnifEx (fun a => lwrUnifEx (fun b => f a b)) =
      lwrUnifEx (fun b => lwrUnifEx (fun a => f a b)) := by
  unfold lwrUnifEx
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]; ring

private theorem lwrUnifEx_prod {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    lwrUnifEx (fun p : α × β => f p.1 p.2) = lwrUnifEx (fun a : α => lwrUnifEx (fun b : β => f a b)) := by
  unfold lwrUnifEx
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]; ring

private theorem lwrUnifEx_pmfEx_comm {α β : Type*} [Fintype α] [Fintype β]
    (μ : β → ℝ) (f : α → β → ℝ) :
    lwrUnifEx (fun a => lwrPmfEx μ (fun b => f a b)) =
      lwrPmfEx μ (fun b => lwrUnifEx (fun a => f a b)) := by
  unfold lwrUnifEx lwrPmfEx
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only
  rw [← Finset.mul_sum]
  ring

private theorem lwrUnifEx_bijective {α β : Type*} [Fintype α] [Fintype β]
    (φ : α → β) (hφ : Function.Bijective φ) (f : β → ℝ) :
    lwrUnifEx (fun x => f (φ x)) = lwrUnifEx f := by
  unfold lwrUnifEx
  rw [Fintype.card_of_bijective hφ, Fintype.sum_bijective φ hφ _ _ fun _ => rfl]

private theorem lwrUnifEx_add_right {α : Type*} [AddGroup α] [Fintype α] (a : α) (f : α → ℝ) :
    lwrUnifEx (fun x => f (x + a)) = lwrUnifEx f :=
  lwrUnifEx_bijective (· + a) (Equiv.addRight a).bijective f

private theorem lwrUnifEx_add_left {α : Type*} [AddGroup α] [Fintype α] (a : α) (f : α → ℝ) :
    lwrUnifEx (fun x => f (a + x)) = lwrUnifEx f :=
  lwrUnifEx_bijective (a + ·) (Equiv.addLeft a).bijective f

private theorem lwrUnifEx_additive_surj {α β : Type*} [AddCommGroup α] [AddCommGroup β]
    [Fintype α] [Fintype β] (φ : α →+ β) (hsurj : Function.Surjective φ) (f : β → ℝ) :
    lwrUnifEx (fun x => f (φ x)) = lwrUnifEx f := by
  classical
  have hfiber : ∀ y : β, (Finset.univ.filter (fun x : α => φ x = y)).card =
      (Finset.univ.filter (fun x : α => φ x = 0)).card := by
    intro y
    rcases hsurj y with ⟨x₀, hx₀⟩
    refine Finset.card_nbij' (fun x => x - x₀) (fun k => k + x₀) ?_ ?_ ?_ ?_
    · intro x hx
      have hfx : φ x = y := (Finset.mem_filter.mp hx).2
      simp [map_sub, hfx, hx₀]
    · intro k hk
      have hfk : φ k = 0 := (Finset.mem_filter.mp hk).2
      simp [map_add, hfk, hx₀]
    · intro x _; simp
    · intro k _; simp
  set K := (Finset.univ.filter (fun x : α => φ x = 0)).card
  have hcardAll : Fintype.card α = Fintype.card β * K := by
    have h1 : (Finset.univ : Finset α).card =
        ∑ y : β, (Finset.univ.filter (fun x : α => φ x = y)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp
      · intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro x _ h1 h2; exact hne (h1.symm.trans h2)
    rw [Finset.card_univ] at h1
    simp_rw [hfiber] at h1
    simpa [Finset.sum_const, smul_eq_mul] using h1
  have hsum : ∑ x : α, f (φ x) = (K : ℝ) * ∑ y : β, f y := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    trans (∑ _x ∈ Finset.univ.filter (fun x : α => φ x = y), f y)
    · exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    · rw [Finset.sum_const, nsmul_eq_mul, hfiber y]
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    have h0 : (0 : α) ∈ Finset.univ.filter (fun x : α => φ x = 0) := by simp
    exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
  have hBpos : (0 : ℝ) < (Fintype.card β : ℝ) := by
    have _ : Nonempty β := ⟨0⟩
    exact_mod_cast Fintype.card_pos (α := β)
  unfold lwrUnifEx
  rw [hcardAll, hsum, Nat.cast_mul]
  field_simp [hKpos.ne', hBpos.ne']

private theorem lwrUnifEx_dotProduct_of_hasUnit {n q : ℕ} [NeZero q]
    {s : Fin n → ZMod q} (hs : ∃ j₀ : Fin n, IsUnit (s j₀)) (f : ZMod q → ℝ) :
    lwrUnifEx (fun z : Fin n → ZMod q => f (z ⬝ᵥ s)) = lwrUnifEx f := by
  classical
  rcases hs with ⟨j₀, ⟨u, huEq⟩⟩
  let φ : (Fin n → ZMod q) →+ ZMod q :=
    { toFun := fun z => z ⬝ᵥ s
      map_zero' := zero_dotProduct s
      map_add' := fun a b => add_dotProduct a b s }
  apply lwrUnifEx_additive_surj φ _ f
  intro y
  refine ⟨Pi.single j₀ (y * (u⁻¹ : (ZMod q)ˣ)), ?_⟩
  change Pi.single j₀ (y * (u⁻¹ : (ZMod q)ˣ)) ⬝ᵥ s = y
  rw [single_dotProduct, ← huEq, mul_assoc, Units.inv_mul, mul_one]

private theorem lwrUnifEx_mulVec_of_hasUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {n q : ℕ} [NeZero q]
    {s : Fin n → ZMod q} (hs : ∃ j₀ : Fin n, IsUnit (s j₀)) (f : (ι → ZMod q) → ℝ) :
    lwrUnifEx (fun Z : Matrix ι (Fin n) (ZMod q) => f (Z *ᵥ s)) = lwrUnifEx f := by
  classical
  rcases hs with ⟨j₀, ⟨u, huEq⟩⟩
  let φ : Matrix ι (Fin n) (ZMod q) →+ (ι → ZMod q) :=
    { toFun := fun Z => Z *ᵥ s
      map_zero' := zero_mulVec s
      map_add' := fun A B => add_mulVec A B s }
  apply lwrUnifEx_additive_surj φ _ f
  intro y
  refine ⟨Matrix.of (fun i j => if j = j₀ then y i * (u⁻¹ : (ZMod q)ˣ) else 0), ?_⟩
  ext i
  change (∑ j : Fin n, (if j = j₀ then y i * (u⁻¹ : (ZMod q)ˣ) else 0) * s j) = y i
  rw [Finset.sum_eq_single j₀]
  · simp [← huEq, mul_assoc]
  · intro j _ hjNe; simp [hjNe]
  · intro h; exact absurd (Finset.mem_univ j₀) h

private theorem lwrIidPMF_nonneg {ι α : Type*} [Fintype ι] {μ : α → ℝ}
    (hμ0 : ∀ x, 0 ≤ μ x) (v : ι → α) : 0 ≤ lwrIidPMF μ v :=
  Finset.prod_nonneg fun i _ => hμ0 (v i)

private theorem lwrIidPMF_sum_eq_one {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    {μ : α → ℝ} (hμ1 : ∑ x : α, μ x = 1) :
    ∑ v : ι → α, lwrIidPMF μ v = 1 := by
  unfold lwrIidPMF
  rw [← Fintype.prod_sum]
  simp [hμ1]

private theorem lwrPmfEx_iid_comp {κ κ' α : Type*} [Fintype κ] [Fintype κ'] [Fintype α]
    [DecidableEq κ] [DecidableEq κ'] {μ : α → ℝ} (hμ1 : ∑ x : α, μ x = 1)
    {r : κ' → κ} (hr : Function.Injective r) (F : (κ' → α) → ℝ) :
    lwrPmfEx (lwrIidPMF μ) (fun e : κ → α => F (e ∘ r)) = lwrPmfEx (lwrIidPMF μ) F := by
  classical
  let rest := {k : κ // k ∉ Set.range r}
  let splitEquiv : (κ → α) ≃ (κ' → α) × (rest → α) :=
    { toFun := fun e => (e ∘ r, fun j => e j.1)
      invFun := fun p k => if hk : k ∈ Set.range r then p.1 (Classical.choose hk) else p.2 ⟨k, hk⟩
      left_inv := fun e => by
        funext k
        by_cases hk : k ∈ Set.range r
        · simp only [hk, ↓reduceDIte, Function.comp_apply, Classical.choose_spec hk]
        · simp only [hk, ↓reduceDIte]
      right_inv := fun ⟨e₁, e₂⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun ⟨k, hk⟩ => ?_)
        · have hmem : r i ∈ Set.range r := ⟨i, rfl⟩
          simp only [Function.comp_apply, hmem, ↓reduceDIte]
          congr 1; exact hr (Classical.choose_spec hmem)
        · simp only [hk, ↓reduceDIte] }
  have hprodSplit : ∀ e : κ → α,
      lwrIidPMF μ e = lwrIidPMF μ (e ∘ r) * lwrIidPMF μ (fun j : rest => e j.1) := by
    intro e
    unfold lwrIidPMF
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : κ => k ∈ Set.range r)]
    congr 1
    · have himg : Finset.univ.filter (fun k : κ => k ∈ Set.range r) = Finset.univ.image r := by
        ext k; simp [Set.mem_range]
      rw [himg, Finset.prod_image (fun a _ b _ h => hr h)]
      rfl
    · rw [Finset.prod_subtype (Finset.univ.filter (fun k : κ => k ∉ Set.range r))
        (p := fun k : κ => k ∉ Set.range r) (fun k => by simp)]
  unfold lwrPmfEx
  calc ∑ e : κ → α, lwrIidPMF μ e * F (e ∘ r)
      = ∑ p : (κ' → α) × (rest → α), lwrIidPMF μ (splitEquiv.symm p) * F (splitEquiv.symm p ∘ r) :=
        (Fintype.sum_equiv splitEquiv.symm _ _ (fun _ => rfl)).symm
    _ = ∑ e₁ : κ' → α, ∑ e₂ : rest → α, (lwrIidPMF μ e₁ * lwrIidPMF μ e₂) * F e₁ := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
        have h1 : splitEquiv.symm (e₁, e₂) ∘ r = e₁ := congrArg Prod.fst (splitEquiv.apply_symm_apply (e₁, e₂))
        have h2 : (fun j : rest => splitEquiv.symm (e₁, e₂) j.1) = e₂ :=
          congrArg Prod.snd (splitEquiv.apply_symm_apply (e₁, e₂))
        rw [hprodSplit (splitEquiv.symm (e₁, e₂)), h1, h2]
    _ = ∑ e₁ : κ' → α, (lwrIidPMF μ e₁ * F e₁) * ∑ e₂ : rest → α, lwrIidPMF μ e₂ := by
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₂ _ => by ring
    _ = ∑ e₁ : κ' → α, lwrIidPMF μ e₁ * F e₁ := by
        simp [lwrIidPMF_sum_eq_one hμ1]

private theorem lwrPmfEx_iid_apply {κ α : Type*} [Fintype κ] [Fintype α] [DecidableEq κ]
    {μ : α → ℝ} (hμ1 : ∑ x : α, μ x = 1) (j₀ : κ) (F : α → ℝ) :
    lwrPmfEx (lwrIidPMF μ) (fun e : κ → α => F (e j₀)) = lwrPmfEx μ F := by
  have h1 := lwrPmfEx_iid_comp (κ := κ) (κ' := Unit) hμ1
    (r := fun _ => j₀) (fun _ _ _ => rfl) (fun g : Unit → α => F (g ()))
  change lwrPmfEx (lwrIidPMF μ) (fun e : κ → α => F ((e ∘ fun _ : Unit => j₀) ())) = _
  rw [h1]
  unfold lwrPmfEx lwrIidPMF
  refine Fintype.sum_equiv (Equiv.funUnique Unit α) _ _ fun g => ?_
  simp [Equiv.funUnique]

private theorem lwrPmfEx_iid_snoc {n : ℕ} {α : Type*} [Fintype α]
    (μ : α → ℝ) (F : (Fin (n + 1) → α) → ℝ) :
    lwrPmfEx (lwrIidPMF μ) F =
      lwrPmfEx (lwrIidPMF μ) (fun s : Fin n → α => lwrPmfEx μ (fun t : α => F (Fin.snoc s t))) := by
  unfold lwrPmfEx lwrIidPMF
  let snocEquiv : (Fin n → α) × α ≃ (Fin (n + 1) → α) :=
    { toFun := fun p => Fin.snoc (α := fun _ => α) p.1 p.2
      invFun := fun s' => (fun j => s' (Fin.castSucc j), s' (Fin.last n))
      left_inv := fun ⟨s, t⟩ => Prod.ext (funext fun j => by simp) (by simp)
      right_inv := fun s' => funext fun l => Fin.lastCases (by simp) (fun j => by simp) l }
  rw [← Fintype.sum_equiv snocEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ring

private theorem lwrPmfEx_iid_not_hasUnit {n q : ℕ} [NeZero q] (φ : ZMod q → ℝ) :
    lwrPmfEx (lwrIidPMF φ) (fun s : Fin n → ZMod q =>
      if ¬ ∃ j : Fin n, IsUnit (s j) then (1 : ℝ) else 0) =
    (∑ x : ZMod q, φ x * if ¬ IsUnit x then (1 : ℝ) else 0) ^ n := by
  unfold lwrPmfEx lwrIidPMF
  have hterm : ∀ s : Fin n → ZMod q,
      (∏ j : Fin n, φ (s j)) * (if ¬ ∃ j : Fin n, IsUnit (s j) then (1 : ℝ) else 0) =
      ∏ j : Fin n, (φ (s j) * (if ¬ IsUnit (s j) then (1 : ℝ) else 0)) := by
    intro s
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases h : ∃ j : Fin n, IsUnit (s j)
    · rw [ite_eq_right (not_not.mpr h)]
      rcases h with ⟨j₀, hj₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])).symm
    · rw [ite_eq_left h]
      exact (Finset.prod_eq_one fun j _ => by simp [show ¬ IsUnit (s j) from fun hu => h ⟨j, hu⟩]).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : ZMod q) => φ x * if ¬ IsUnit x then (1 : ℝ) else 0),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! #### 6. Modular Gaussian Elimination (`lwrEliminate`) & Spanning / Right-Inverse Bounds -/

/-- Pivot permutation bringing the first unit entry of `v : Fin (N + 1) → ZMod q` to index `0`. -/
def lwrPivotOrder {q : ℕ} : {N : ℕ} → (Fin (N + 1) → ZMod q) → Fin (N + 1) → Fin (N + 1)
  | 0, _ => id
  | _ + 1, v =>
    letI := Classical.decPred (IsUnit : ZMod q → Prop)
    Fin.cons 0 (Fin.succ ∘ lwrPivotOrder (Fin.tail v)) ∘
      if IsUnit (v 0) then id else Equiv.swap 0 1

private theorem lwrPivotOrder_injective {N q : ℕ} (v : Fin (N + 1) → ZMod q) :
    Function.Injective (lwrPivotOrder v) := by
  induction N with
  | zero => exact Function.injective_id
  | succ N ih =>
    unfold lwrPivotOrder
    have hcons : Function.Injective
        (Fin.cons 0 (Fin.succ ∘ lwrPivotOrder (Fin.tail v)) : Fin (N + 2) → Fin (N + 2)) :=
      Fin.cons_injective_of_injective (by simp) ((Fin.succ_injective (N + 1)).comp (ih _))
    refine hcons.comp ?_
    split_ifs
    · exact Function.injective_id
    · exact (Equiv.swap (0 : Fin (N + 2)) 1).injective

private theorem isUnit_lwrPivotOrder {N q : ℕ} (v : Fin (N + 1) → ZMod q) :
    IsUnit (v (lwrPivotOrder v 0)) ↔ ∃ j : Fin (N + 1), IsUnit (v j) := by
  refine ⟨fun h => ⟨_, h⟩, fun ⟨j, hj⟩ => ?_⟩
  induction N with
  | zero => rwa [Fin.fin_one_eq_zero j] at hj
  | succ N ih =>
    unfold lwrPivotOrder
    by_cases h0 : IsUnit (v 0)
    · simp [h0]
    · refine Fin.cases (fun h => absurd h h0) (fun j' hj' => ?_) j hj
      simpa [h0, Fin.tail] using ih (Fin.tail v) ⟨j', hj'⟩ j' hj'

def lwrPivoted {N n q : ℕ} (A : Matrix (Fin (N + 1)) (Fin (n + 1)) (ZMod q)) :
    Matrix (Fin (N + 1)) (Fin (n + 1)) (ZMod q) :=
  Matrix.of (fun i => A (lwrPivotOrder (fun r => A r 0) i))

def lwrMultiplier {N n q : ℕ} (A : Matrix (Fin (N + 1)) (Fin (n + 1)) (ZMod q))
    (i : Fin N) : ZMod q :=
  A i.succ 0 * Ring.inverse (A 0 0)

def lwrSchur {N n q : ℕ} (A : Matrix (Fin (N + 1)) (Fin (n + 1)) (ZMod q)) :
    Matrix (Fin N) (Fin n) (ZMod q) :=
  Matrix.of (fun i j => A i.succ j.succ - lwrMultiplier A i * A 0 j.succ)

def lwrBackSubstitute {n q : ℕ} (top : Fin (n + 1) → ZMod q) (c : Fin n → ZMod q)
    (B : Matrix (Fin n) (Fin n) (ZMod q)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod q) :=
  let lower : Fin n → Fin (n + 1) → ZMod q := fun i => Fin.cons (-(B i ⬝ᵥ c)) (B i)
  Matrix.of (Fin.cons (Ring.inverse (top 0) • (Pi.single 0 1 - Fin.tail top ᵥ* Matrix.of lower)) lower)

structure LWRElimination (N n q : ℕ) where
  succeeded : Bool
  rows : Fin n → Fin N
  inverse : Matrix (Fin n) (Fin n) (ZMod q)

def lwrEliminate {g q : ℕ} : {n : ℕ} → Matrix (Fin (g + n)) (Fin n) (ZMod q) →
    LWRElimination (g + n) n q
  | 0, _ => ⟨true, Fin.elim0, 0⟩
  | n + 1, A =>
    letI := Classical.decPred (IsUnit : ZMod q → Prop)
    let A' := lwrPivoted (N := g + n) A
    let rest := lwrEliminate (lwrSchur A')
    { succeeded := decide (IsUnit (A' 0 0)) && rest.succeeded
      rows := lwrPivotOrder (N := g + n) (fun r => A r 0) ∘ Fin.cons 0 (Fin.succ ∘ rest.rows)
      inverse := lwrBackSubstitute (A' 0) (lwrMultiplier A' ∘ rest.rows) rest.inverse }

private theorem lwrEliminate_rows_injective {g n q : ℕ} (A : Matrix (Fin (g + n)) (Fin n) (ZMod q)) :
    Function.Injective (lwrEliminate A).rows := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    unfold lwrEliminate
    dsimp only
    exact (lwrPivotOrder_injective _).comp
      (Fin.cons_injective_of_injective (by simp) ((Fin.succ_injective (g + n)).comp (ih _)))

private theorem lwrBackSubstitute_solves {N n q : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (n + 1)) (ZMod q)) (rows : Fin n → Fin N)
    {B : Matrix (Fin n) (Fin n) (ZMod q)} (hunit : IsUnit (A 0 0))
    (hsolves : ∀ s, B *ᵥ ((lwrSchur A *ᵥ s) ∘ rows) = s) (s : Fin (n + 1) → ZMod q) :
    lwrBackSubstitute (A 0) (lwrMultiplier A ∘ rows) B *ᵥ
      ((A *ᵥ s) ∘ Fin.cons 0 (Fin.succ ∘ rows)) = s := by
  set y : Fin (n + 1) → ZMod q := (A *ᵥ s) ∘ Fin.cons 0 (Fin.succ ∘ rows)
  have hcancel := Ring.inverse_mul_cancel (A 0 0) hunit
  have hentry : ∀ i, (A *ᵥ s) i = A i 0 * s 0 + Fin.tail (A i) ⬝ᵥ Fin.tail s :=
    fun i => Fin.sum_univ_succ _
  have hcleared : Fin.tail y = (lwrSchur A *ᵥ Fin.tail s) ∘ rows + y 0 • (lwrMultiplier A ∘ rows) := by
    funext i
    change (A *ᵥ s) (rows i).succ =
      (Fin.tail (A (rows i).succ) - lwrMultiplier A (rows i) • Fin.tail (A 0)) ⬝ᵥ Fin.tail s +
        (A *ᵥ s) 0 * lwrMultiplier A (rows i)
    rw [hentry, hentry, sub_dotProduct, smul_dotProduct, lwrMultiplier, smul_eq_mul]
    linear_combination -(A (rows i).succ 0 * s 0) * hcancel
  have hlower : (Matrix.of fun i => Fin.cons (-(B i ⬝ᵥ (lwrMultiplier A ∘ rows))) (B i)) *ᵥ y =
      Fin.tail s := by
    funext i
    refine (cons_dotProduct _ (B i) y).trans (Eq.trans ?_ (congrFun (hsolves (Fin.tail s)) i))
    change -(B i ⬝ᵥ (lwrMultiplier A ∘ rows)) * y 0 + B i ⬝ᵥ Fin.tail y =
      B i ⬝ᵥ ((lwrSchur A *ᵥ Fin.tail s) ∘ rows)
    rw [hcleared, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  refine funext (Fin.cases ?_ (congrFun hlower))
  unfold lwrBackSubstitute
  simp only [Matrix.mulVec, Matrix.of_apply, Fin.cons_zero]
  rw [smul_dotProduct, sub_dotProduct, ← dotProduct_mulVec (Fin.tail (A 0)), hlower,
      single_dotProduct, show y 0 = _ from hentry 0, smul_eq_mul]
  linear_combination s 0 * hcancel

private theorem lwrEliminate_solves {g n q : ℕ} {A : Matrix (Fin (g + n)) (Fin n) (ZMod q)}
    (h : (lwrEliminate A).succeeded = true) (s : Fin n → ZMod q) :
    (lwrEliminate A).inverse *ᵥ ((A *ᵥ s) ∘ (lwrEliminate A).rows) = s := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    unfold lwrEliminate at h ⊢
    dsimp only at h ⊢
    let _ := Classical.decPred (IsUnit : ZMod q → Prop)
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hunit, hrest⟩
    exact lwrBackSubstitute_solves (lwrPivoted (N := g + n) A) _ hunit (ih hrest) s

private theorem lwrEliminate_inverse_mul {g n q : ℕ} {A : Matrix (Fin (g + n)) (Fin n) (ZMod q)}
    (h : (lwrEliminate A).succeeded = true) :
    (lwrEliminate A).inverse * A.submatrix (lwrEliminate A).rows id = 1 :=
  Matrix.ext_iff_mulVec.mpr fun s => by
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    exact lwrEliminate_solves h s

/-- Exact spanning probability `∏_{i < n} (1 - ν(q)^{g + i + 1})`. -/
def lwrSpanProbability (q n g : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ (g + i + 1))

private theorem lwrUnifEx_not_hasUnit {n q : ℕ} [NeZero q] :
    lwrUnifEx (fun v : Fin n → ZMod q =>
      if ¬ ∃ j : Fin n, IsUnit (v j) then (1 : ℝ) else 0) =
    (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ n := by
  have hqPos : 0 < q := NeZero.pos q
  have hqRPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqPos
  have hnonUnitCard : Fintype.card {x : ZMod q // ¬ IsUnit x} = q - Nat.totient q := by
    have hunitEquiv : {x : ZMod q // IsUnit x} ≃ (ZMod q)ˣ :=
      { toFun := fun ⟨x, hx⟩ => hx.unit
        invFun := fun u => ⟨(u : ZMod q), u.isUnit⟩
        left_inv := fun ⟨_, _⟩ => by ext; simp
        right_inv := fun u => Units.ext (by simp) }
    rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_congr hunitEquiv, ZMod.card_units_eq_totient]
  have hbijBad : {v : Fin n → ZMod q // ¬ ∃ j : Fin n, IsUnit (v j)} ≃
      (Fin n → {x : ZMod q // ¬ IsUnit x}) :=
    { toFun := fun ⟨v, hv⟩ j => ⟨v j, fun hu => hv ⟨j, hu⟩⟩
      invFun := fun w => ⟨fun j => (w j).1, fun ⟨j, hu⟩ => (w j).2 hu⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  unfold lwrUnifEx
  dsimp only
  rw [Finset.sum_boole, ← Fintype.card_subtype, Fintype.card_congr hbijBad]
  simp_rw [Fintype.card_fun, Fintype.card_fin]
  rw [hnonUnitCard, ZMod.card, Nat.cast_pow, Nat.cast_pow, one_div_mul_eq_div, ← div_pow,
      Nat.cast_sub (Nat.totient_le q), sub_div, div_self hqRPos.ne']

private theorem lwrUnifEx_schur_pivoted {N n q : ℕ} [NeZero q]
    (v : Fin (N + 1) → ZMod q) (F : Matrix (Fin N) (Fin n) (ZMod q) → ℝ) :
    lwrUnifEx (fun M : Matrix (Fin (N + 1)) (Fin n) (ZMod q) =>
      F (lwrSchur (lwrPivoted (Matrix.of fun i => Fin.cons (v i) (M i))))) =
    lwrUnifEx F := by
  let φ : Matrix (Fin (N + 1)) (Fin n) (ZMod q) →+ Matrix (Fin N) (Fin n) (ZMod q) :=
    { toFun := fun M => lwrSchur (lwrPivoted (Matrix.of fun i => Fin.cons (v i) (M i)))
      map_zero' := by
        ext i j
        simp [lwrSchur, lwrPivoted, lwrMultiplier]
      map_add' := fun M M' => by
        ext i j
        simp [lwrSchur, lwrPivoted, lwrMultiplier]; ring }
  apply lwrUnifEx_additive_surj φ _ F
  intro T
  obtain ⟨back, hback⟩ := (lwrPivotOrder_injective v).hasLeftInverse
  refine ⟨Matrix.of fun i => (Fin.cons 0 (fun r => T r) : Fin (N + 1) → Fin n → ZMod q) (back i), ?_⟩
  ext i j
  simp [φ, lwrSchur, lwrPivoted, lwrMultiplier, hback _]

private theorem lwrUnifEx_eliminate_succeeded {g n q : ℕ} [NeZero q] :
    lwrUnifEx (fun A : Matrix (Fin (g + n)) (Fin n) (ZMod q) =>
      if (lwrEliminate A).succeeded = true then (1 : ℝ) else 0) =
    lwrSpanProbability q n g := by
  induction n with
  | zero =>
    unfold lwrSpanProbability lwrEliminate
    simp [lwrUnifEx_const]
  | succ n ih =>
    have hunit : lwrUnifEx (fun v : Fin (g + n + 1) → ZMod q =>
        if IsUnit (v (lwrPivotOrder v 0)) then (1 : ℝ) else 0) =
        1 - (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ (g + n + 1) := by
      have hcomp : ∀ v : Fin (g + n + 1) → ZMod q,
          (if IsUnit (v (lwrPivotOrder v 0)) then (1 : ℝ) else 0) =
          1 - (if ¬ ∃ j : Fin (g + n + 1), IsUnit (v j) then (1 : ℝ) else 0) := by
        intro v
        by_cases hu : IsUnit (v (lwrPivotOrder v 0))
        · have hex : ∃ j : Fin (g + n + 1), IsUnit (v j) := (isUnit_lwrPivotOrder v).mp hu
          simp [hu, hex]
        · have hnex : ¬ ∃ j : Fin (g + n + 1), IsUnit (v j) := fun hex => hu ((isUnit_lwrPivotOrder v).mpr hex)
          simp [hu, hnex]
      simp_rw [hcomp]
      rw [lwrUnifEx_sub, lwrUnifEx_const, lwrUnifEx_not_hasUnit]
    rw [lwrSpanProbability, Finset.prod_range_succ, ← lwrSpanProbability, ← ih, ← hunit]
    let splitCol : (Fin (g + n + 1) → ZMod q) × Matrix (Fin (g + n + 1)) (Fin n) (ZMod q) →
        Matrix (Fin (g + n + 1)) (Fin (n + 1)) (ZMod q) :=
      fun p => Matrix.of fun i => Fin.cons (p.1 i) (p.2 i)
    have hbij : Function.Bijective splitCol := by
      refine ⟨?_, ?_⟩
      · rintro ⟨v₁, M₁⟩ ⟨v₂, M₂⟩ h
        have hv : v₁ = v₂ := funext fun i => by
          have := congrFun (congrFun h i) 0; simpa [splitCol] using this
        have hM : M₁ = M₂ := by
          ext i j; have := congrFun (congrFun h i) j.succ; simpa [splitCol] using this
        exact Prod.ext hv hM
      · intro A
        refine ⟨(fun i => A i 0, Matrix.of fun i j => A i j.succ), ?_⟩
        ext i j; refine Fin.cases ?_ ?_ j <;> simp [splitCol]
    rw [← lwrUnifEx_bijective splitCol hbij,
        lwrUnifEx_prod (fun v M => if (lwrEliminate (g := g) (n := n + 1) (splitCol (v, M))).succeeded = true then (1 : ℝ) else 0)]
    have hfac : ∀ v : Fin (g + n + 1) → ZMod q,
        lwrUnifEx (fun M : Matrix (Fin (g + n + 1)) (Fin n) (ZMod q) =>
          if (lwrEliminate (g := g) (n := n + 1) (splitCol (v, M))).succeeded = true then (1 : ℝ) else 0) =
        (if IsUnit (v (lwrPivotOrder v 0)) then (1 : ℝ) else 0) *
          lwrUnifEx (fun T : Matrix (Fin (g + n)) (Fin n) (ZMod q) =>
            if (lwrEliminate (g := g) (n := n) T).succeeded = true then (1 : ℝ) else 0) := by
      intro v
      rw [← lwrUnifEx_schur_pivoted v, ← lwrUnifEx_mul_left]
      congr 1; funext M
      conv_lhs => unfold lwrEliminate
      dsimp only
      have h00 : (lwrPivoted (N := g + n) (splitCol (v, M))) 0 0 = v (lwrPivotOrder v 0) := by
        simp [lwrPivoted, splitCol]
      by_cases hu : IsUnit (v (lwrPivotOrder v 0))
      · simp [h00, hu, splitCol]
      · simp [h00, hu, splitCol]
    simp_rw [hfac]
    unfold lwrUnifEx
    rw [← Finset.sum_mul]
    ring

private theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hih := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hsum0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have h1 : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith [mul_nonneg hx0 hsum0]

private theorem one_sub_two_pow_le_lwrSpanProbability {q n g : ℕ} (hpp : IsPrimePow q) :
    1 - (1 / 2 : ℝ) ^ g ≤ lwrSpanProbability q n g := by
  have hq2 : 2 ≤ q := hpp.two_le
  have hqRPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  set νq : ℝ := 1 - (Nat.totient q : ℝ) / (q : ℝ)
  have hν0 : 0 ≤ νq := by
    dsimp only [νq]
    have : (Nat.totient q : ℝ) / (q : ℝ) ≤ 1 :=
      (div_le_one hqRPos).mpr (by exact_mod_cast Nat.totient_le q)
    linarith
  have hνHalf : νq ≤ 1 / 2 := nonUnit_le_half_of_isPrimePow hpp
  have hprod := one_sub_sum_le_prod_one_sub (Finset.range n) (fun i => νq ^ (g + i + 1))
    (fun i _ => pow_nonneg hν0 _) (fun i _ => pow_le_one₀ hν0 (by linarith))
  refine le_trans ?_ hprod
  have hsumLe : ∑ i ∈ Finset.range n, νq ^ (g + i + 1) ≤ (1 / 2 : ℝ) ^ g := by
    have h1 : ∑ i ∈ Finset.range n, νq ^ (g + i + 1) ≤
        ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (g + i + 1) :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hν0 hνHalf _
    have hgeom : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (g + i + 1) =
        (1 / 2 : ℝ) ^ g * (1 - (1 / 2 : ℝ) ^ n) := by
      have hterm : ∀ i : ℕ, (1 / 2 : ℝ) ^ (g + i + 1) = ((1 / 2 : ℝ) ^ g * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ i := by
        intro i; rw [pow_add, pow_succ]; ring
      simp_rw [hterm, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      ring
    have hpowNn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    have hpowGNn : 0 ≤ (1 / 2 : ℝ) ^ g := by positivity
    nlinarith
  linarith

private theorem lwrUnifPr_no_rightInverse {J n q : ℕ} [NeZero q] (hle : J ≤ n) :
    lwrUnifEx (fun X : Matrix (Fin J) (Fin n) (ZMod q) =>
      if ¬ ∃ X' : Matrix (Fin n) (Fin J) (ZMod q), X * X' = 1 then (1 : ℝ) else 0) ≤
    (J : ℝ) * (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ (n - J + 1) := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hle
  have hinv : ∀ A : Matrix (Fin (g + J)) (Fin J) (ZMod q), (lwrEliminate A).succeeded = true →
      ∃ X' : Matrix (Fin (g + J)) (Fin J) (ZMod q), Aᵀ * X' = 1 := by
    intro A hok
    refine ⟨((lwrEliminate A).inverse *
      (1 : Matrix (Fin (g + J)) (Fin (g + J)) (ZMod q)).submatrix (lwrEliminate A).rows id)ᵀ, ?_⟩
    rw [← Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.transpose_one (n := Fin J),
        ← lwrEliminate_inverse_mul hok]
    congr 2
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have htransBij : Function.Bijective
      (Matrix.transpose : Matrix (Fin (g + J)) (Fin J) (ZMod q) → Matrix (Fin J) (Fin (g + J)) (ZMod q)) :=
    ⟨fun A B h => by simpa using congrArg Matrix.transpose h, fun X => ⟨Xᵀ, Matrix.transpose_transpose X⟩⟩
  rw [← lwrUnifEx_bijective Matrix.transpose htransBij]
  have hmono : lwrUnifEx (fun A : Matrix (Fin (g + J)) (Fin J) (ZMod q) =>
      if ¬ ∃ X' : Matrix (Fin (g + J)) (Fin J) (ZMod q), Aᵀ * X' = 1 then (1 : ℝ) else 0) ≤
      lwrUnifEx (fun A : Matrix (Fin (g + J)) (Fin J) (ZMod q) =>
        if ¬ ((lwrEliminate A).succeeded = true) then (1 : ℝ) else 0) := by
    apply lwrUnifEx_mono
    intro A
    by_cases h1 : ∃ X' : Matrix (Fin (g + J)) (Fin J) (ZMod q), Aᵀ * X' = 1
    · by_cases h2 : (lwrEliminate A).succeeded = true
      · simp [h1, h2]
      · simp [h1, h2]
    · by_cases h2 : (lwrEliminate A).succeeded = true
      · exact absurd (hinv A h2) h1
      · simp [h1, h2]
  have hnotSucc : lwrUnifEx (fun A : Matrix (Fin (g + J)) (Fin J) (ZMod q) =>
      if ¬ ((lwrEliminate A).succeeded = true) then (1 : ℝ) else 0) =
      1 - lwrSpanProbability q J g := by
    have hcomp : ∀ A : Matrix (Fin (g + J)) (Fin J) (ZMod q),
        (if ¬ ((lwrEliminate A).succeeded = true) then (1 : ℝ) else 0) =
        1 - (if (lwrEliminate A).succeeded = true then (1 : ℝ) else 0) := by
      intro A; split_ifs <;> norm_num
    simp_rw [hcomp]
    rw [lwrUnifEx_sub, lwrUnifEx_const, lwrUnifEx_eliminate_succeeded]
  set νq : ℝ := 1 - (Nat.totient q : ℝ) / (q : ℝ)
  have hqPos : 0 < q := NeZero.pos q
  have hqRPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqPos
  have hν0 : 0 ≤ νq := by
    dsimp only [νq]
    have : (Nat.totient q : ℝ) / (q : ℝ) ≤ 1 :=
      (div_le_one hqRPos).mpr (by exact_mod_cast Nat.totient_le q)
    linarith
  have hν1 : νq ≤ 1 := by dsimp only [νq]; linarith [div_nonneg (Nat.cast_nonneg (Nat.totient q)) hqRPos.le]
  have hspan := one_sub_sum_le_prod_one_sub (Finset.range J) (fun i => νq ^ (g + i + 1))
    (fun i _ => pow_nonneg hν0 _) (fun i _ => pow_le_one₀ hν0 hν1)
  have hsumLe : ∑ i ∈ Finset.range J, νq ^ (g + i + 1) ≤ (J : ℝ) * νq ^ (g + 1) := by
    calc ∑ i ∈ Finset.range J, νq ^ (g + i + 1)
        ≤ ∑ _i ∈ Finset.range J, νq ^ (g + 1) :=
          Finset.sum_le_sum fun i _ => pow_le_pow_of_le_one hν0 hν1 (by omega)
      _ = (J : ℝ) * νq ^ (g + 1) := by simp
  have hsubEq : g + J - J + 1 = g + 1 := by omega
  rw [hsubEq]
  have h1 : 1 - lwrSpanProbability q J g ≤ ∑ i ∈ Finset.range J, νq ^ (g + i + 1) := by
    dsimp only [lwrSpanProbability]; linarith
  exact le_trans hmono (hnotSucc.trans_le (le_trans h1 hsumLe))

/-! #### 7. Theorem 5.2 (`000062-lwr-from-lwe`): Short-Secret LWR Finite-PMF Game-Hybrid Reduction -/

/-- General unit-label row-repair matrix `[A + c · (h₀⁻¹ z)ᵀ | h₀⁻¹ c]` (`Repair.lean` for any unit `h₀`). -/
def rowRepairMatrixUnit {m n q : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (c : Fin m → ZMod q)
    (z : Fin n → ZMod q) (h₀ : ZMod q) : Matrix (Fin m) (Fin (n + 1)) (ZMod q) :=
  let u := Ring.inverse h₀
  Matrix.of fun i => Fin.snoc (α := fun _ => ZMod q) (fun j => A i j + c i * (u * z j)) (u * c i)

private theorem rowRepairMatrixUnit_mulVec {m n q : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (c : Fin m → ZMod q)
    (z s : Fin n → ZMod q) {h₀ t : ZMod q} (hunit : IsUnit h₀) (heq : z ⬝ᵥ s + t = h₀) :
    rowRepairMatrixUnit A c z h₀ *ᵥ Fin.snoc s t = A *ᵥ s + c := by
  ext i
  simp only [rowRepairMatrixUnit, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
    Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply]
  have hsum : ∑ j : Fin n, (A i j + c i * (Ring.inverse h₀ * z j)) * s j =
      (∑ j : Fin n, A i j * s j) + c i * Ring.inverse h₀ * (∑ j : Fin n, z j * s j) := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  have hcancel : Ring.inverse h₀ * h₀ = 1 := Ring.inverse_mul_cancel h₀ hunit
  have hdot : (∑ j : Fin n, z j * s j) + t = h₀ := heq
  calc (∑ j : Fin n, A i j * s j) + c i * Ring.inverse h₀ * (∑ j : Fin n, z j * s j) +
        Ring.inverse h₀ * c i * t
      = (∑ j : Fin n, A i j * s j) + c i * (Ring.inverse h₀ * ((∑ j : Fin n, z j * s j) + t)) := by ring
    _ = (∑ j : Fin n, A i j * s j) + c i := by rw [hdot, hcancel, mul_one]

/-- Convolved rounding-plus-additive-noise PMF `φ = ξ * ψ` on `ZMod (k * p)`. -/
def lwrConvolvedErrorPMF {k p : ℕ} [NeZero (k * p)] (o : ℤ) (ψ : ZMod (k * p) → ℝ)
    (x : ZMod (k * p)) : ℝ :=
  (1 / (k : ℝ)) * ∑ idx : Fin k, ψ (x - ((lwrRoundingErrorZ p o idx : ℤ) : ZMod (k * p)))

private theorem lwrConvolvedErrorPMF_nonneg {k p : ℕ} [NeZero (k * p)] (o : ℤ)
    {ψ : ZMod (k * p) → ℝ} (hψ0 : ∀ e', 0 ≤ ψ e') (x : ZMod (k * p)) :
    0 ≤ lwrConvolvedErrorPMF o ψ x := by
  unfold lwrConvolvedErrorPMF
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hψ0 _)

private theorem lwrConvolvedErrorPMF_sum_eq_one {k p : ℕ} [NeZero (k * p)] (hk : 0 < k) (o : ℤ)
    {ψ : ZMod (k * p) → ℝ} (hψ1 : ∑ e' : ZMod (k * p), ψ e' = 1) :
    ∑ x : ZMod (k * p), lwrConvolvedErrorPMF o ψ x = 1 := by
  unfold lwrConvolvedErrorPMF
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hshift : ∀ idx : Fin k,
      ∑ x : ZMod (k * p), ψ (x - ((lwrRoundingErrorZ p o idx : ℤ) : ZMod (k * p))) = 1 := by
    intro idx
    rw [Fintype.sum_bijective (fun x : ZMod (k * p) => x - ((lwrRoundingErrorZ p o idx : ℤ) : ZMod (k * p)))
      (Equiv.subRight _).bijective _ _ (fun _ => rfl), hψ1]
  simp_rw [hshift]
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  simp [hkPos.ne']

private theorem lwrPmfEx_convolvedError {k p : ℕ} [NeZero (k * p)] (o : ℤ)
    (ψ : ZMod (k * p) → ℝ) (F : ZMod (k * p) → ℝ) :
    lwrPmfEx (lwrConvolvedErrorPMF o ψ) F =
      lwrUnifEx (fun idx : Fin k => lwrPmfEx ψ (fun e' =>
        F (((lwrRoundingErrorZ p o idx : ℤ) : ZMod (k * p)) + e'))) := by
  unfold lwrPmfEx lwrConvolvedErrorPMF lwrUnifEx
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Fintype.card_fin]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  symm
  refine Fintype.sum_bijective
    (fun e' : ZMod (k * p) => ((lwrRoundingErrorZ p o idx : ℤ) : ZMod (k * p)) + e')
    (Equiv.addLeft _).bijective _ _ fun e' => ?_
  simp only [add_sub_cancel_left]

private theorem lwrPmfEx_iid_convolvedError {m k p : ℕ} [NeZero (k * p)] (o : ℤ)
    (ψ : ZMod (k * p) → ℝ) (F : (Fin m → ZMod (k * p)) → ℝ) :
    lwrPmfEx (lwrIidPMF (lwrConvolvedErrorPMF o ψ)) F =
      lwrUnifEx (fun idx : Fin m → Fin k => lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod (k * p) =>
        F ((fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod (k * p))) + e'))) := by
  unfold lwrPmfEx lwrIidPMF lwrConvolvedErrorPMF lwrUnifEx
  have hprod : ∀ x : Fin m → ZMod (k * p),
      (∏ i : Fin m, (1 / (k : ℝ)) * ∑ idx : Fin k, ψ (x i - ((lwrRoundingErrorZ p o idx : ℤ) : ZMod (k * p)))) =
      (1 / ((k ^ m : ℕ) : ℝ)) * ∑ idx : Fin m → Fin k,
        ∏ i : Fin m, ψ (x i - ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod (k * p))) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        _root_.one_div_pow, Fintype.prod_sum, Nat.cast_pow]
  simp_rw [hprod, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun idx _ => ?_
  symm
  refine Fintype.sum_bijective
    (fun e' : Fin m → ZMod (k * p) => (fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod (k * p))) + e')
    (Equiv.addLeft _).bijective _ _ fun e' => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, add_sub_cancel_left]

/-- Canonical split of `m + n + 2 * g` rows into `(g + n)` normal-form rows, `g` spare rows,
and `m` main rows (`Theorem 5.2`). -/
def lwrShortSecretRowEquiv (m n g : ℕ) :
    Fin (g + n) ⊕ (Fin g ⊕ Fin m) ≃ Fin (m + n + 2 * g) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- **Complete Assumption-Free Finite-PMF Game-Hybrid Reduction of Theorem 5.2
(`lwr_short_secret_pmf_game_hybrid_reduction`)**:
For prime-power `q = k * p` (`k, p > 0`), `g ≥ 1`, any pre-rounding noise PMF `ψ` on `ZMod q`
(including `ψ = Pi.single 0 1` for pure short-secret LWR!), and any `[0, 1]`-valued distinguisher
`D : Matrix (Fin m) (Fin (n + 1)) (ZMod q) → (Fin m → ZMod p) → ℝ`, constructs the explicit
normal-form + spare-sample reduction distinguisher `D_red` on `m + n + 2 * g` LWE samples in
dimension `n` with error `φ = ξ * ψ`, proving:
`|Exp_LWR_Short_Real - Exp_LWR_Short_Unif| ≤ (|Exp_LWE_Real - Exp_LWE_Unif| + ν_φ ^ n) / (1 - (1 / 2) ^ g) ^ 2`! -/
theorem lwr_short_secret_pmf_game_hybrid_reduction
    {m n k p g : ℕ} [NeZero (k * p)] [NeZero p]
    (hk : 0 < k) (hp : 0 < p) (hpp : IsPrimePow (k * p)) (hg : 1 ≤ g) (o : ℤ)
    (ψ : ZMod (k * p) → ℝ)
    (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : ZMod (k * p), ψ e' = 1)
    (D : Matrix (Fin m) (Fin (n + 1)) (ZMod (k * p)) → (Fin m → ZMod p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let q := k * p
    let φ := lwrConvolvedErrorPMF o ψ
    let ν_φ : ℝ := ∑ x : ZMod q, φ x * if ¬ IsUnit x then (1 : ℝ) else 0
    let split := lwrShortSecretRowEquiv m n g
    let D_red (A_tot : Matrix (Fin (m + n + 2 * g)) (Fin n) (ZMod q))
        (b_tot : Fin (m + n + 2 * g) → ZMod q) : ℝ :=
      let A₁ : Matrix (Fin (g + n)) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inl i)) j
      let b₁ : Fin (g + n) → ZMod q := fun i => b_tot (split (Sum.inl i))
      let A₂ : Matrix (Fin g) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inr (Sum.inl i))) j
      let b₂ : Fin g → ZMod q := fun i => b_tot (split (Sum.inr (Sum.inl i)))
      let A₃ : Matrix (Fin m) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inr (Sum.inr i))) j
      let b₃ : Fin m → ZMod q := fun i => b_tot (split (Sum.inr (Sum.inr i)))
      let E := lwrEliminate A₁
      if E.succeeded = true then
        let B := E.inverse
        let b₁' := b₁ ∘ E.rows
        let Z := -(A₂ * B)
        let h := Z *ᵥ b₁' + b₂
        let A_sub := -(A₃ * B)
        let b_sub := A_sub *ᵥ b₁' + b₃
        let j₀ : Fin g := (lwrPivotOrder (N := g - 1) (h ∘ finCongr (by omega)) 0).cast (by omega)
        if IsUnit (h j₀) then
          lwrUnifEx (fun w : Fin m → ZMod p =>
            D (rowRepairMatrixUnit A_sub ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b_sub) (Z j₀) (h j₀)) w)
        else 0
      else 0
    let Exp_LWR_Short_Real : ℝ :=
      lwrPmfEx (lwrIidPMF φ) (fun s' : Fin (n + 1) → ZMod q =>
        lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
          lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
            D A' (fun i => roundToZMod q p o ((A' *ᵥ s' + e') i)))))
    let Exp_LWR_Short_Unif : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
        lwrUnifEx (fun w : Fin m → ZMod p => D A' w))
    let Exp_LWE_Real : ℝ :=
      lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * g)) (Fin n) (ZMod q) =>
        lwrUnifEx (fun s : Fin n → ZMod q =>
          lwrPmfEx (lwrIidPMF φ) (fun e_tot : Fin (m + n + 2 * g) → ZMod q =>
            D_red A_tot (A_tot *ᵥ s + e_tot))))
    let Exp_LWE_Unif : ℝ :=
      lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * g)) (Fin n) (ZMod q) =>
        lwrUnifEx (fun b_tot : Fin (m + n + 2 * g) → ZMod q => D_red A_tot b_tot))
    (∀ A_tot b_tot, 0 ≤ D_red A_tot b_tot ∧ D_red A_tot b_tot ≤ 1) ∧
    |Exp_LWR_Short_Real - Exp_LWR_Short_Unif| ≤
      (|Exp_LWE_Real - Exp_LWE_Unif| + ν_φ ^ n) / (1 - (1 / 2 : ℝ) ^ g) ^ 2 := by
  intro q φ ν_φ split D_red Exp_LWR_Short_Real Exp_LWR_Short_Unif Exp_LWE_Real Exp_LWE_Unif
  have hφ0 : ∀ x, 0 ≤ φ x := lwrConvolvedErrorPMF_nonneg o hψ0
  have hφ1 : ∑ x : ZMod q, φ x = 1 := lwrConvolvedErrorPMF_sum_eq_one hk o hψ1
  have hqPos : 0 < q := Nat.mul_pos hk hp
  -- Bounds on `D_red`:
  have hDredBounds : ∀ A_tot b_tot, 0 ≤ D_red A_tot b_tot ∧ D_red A_tot b_tot ≤ 1 := by
    intro A_tot b_tot
    dsimp only [D_red]
    split_ifs
    · exact ⟨lwrUnifEx_nonneg fun w => hD0 _ w, lwrUnifEx_le_const fun w => hD1 _ w⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  -- Define the inner spare-sample distinguisher `D_spare ((Z, h), (A_sub, b_sub))`
  let pickIdx (h : Fin g → ZMod q) : Fin g :=
    (lwrPivotOrder (N := g - 1) (h ∘ finCongr (by omega)) 0).cast (by omega)
  have hpickUnit : ∀ h : Fin g → ZMod q, IsUnit (h (pickIdx h)) ↔ ∃ j : Fin g, IsUnit (h j) := by
    intro h
    have h1 := isUnit_lwrPivotOrder (N := g - 1) (h ∘ finCongr (by omega))
    have hcastEq : h (pickIdx h) = (h ∘ finCongr (by omega)) (lwrPivotOrder (N := g - 1) (h ∘ finCongr (by omega)) 0) := by
      dsimp only [pickIdx, Function.comp_apply, finCongr]; congr 1
    rw [hcastEq, h1]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j.cast (by omega), hj⟩
    · rintro ⟨j, hj⟩; exact ⟨j.cast (by omega), by simpa [finCongr] using hj⟩
  let D_spare (Z : Matrix (Fin g) (Fin n) (ZMod q)) (h : Fin g → ZMod q)
      (A_sub : Matrix (Fin m) (Fin n) (ZMod q)) (b_sub : Fin m → ZMod q) : ℝ :=
    if IsUnit (h (pickIdx h)) then
      lwrUnifEx (fun w : Fin m → ZMod p =>
        D (rowRepairMatrixUnit A_sub ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b_sub)
            (Z (pickIdx h)) (h (pickIdx h))) w)
    else 0
  -- **Step 1: Repair bijections for ANY fixed unit `h₀`**!
  have hrepairUnif : ∀ (z : Fin n → ZMod q) (h₀ : ZMod q), IsUnit h₀ →
      lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
        lwrUnifEx (fun b : Fin m → ZMod q =>
          lwrUnifEx (fun w : Fin m → ZMod p =>
            D (rowRepairMatrixUnit A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z h₀) w))) =
      Exp_LWR_Short_Unif := by
    intro z h₀ hunit
    have hcommBW : ∀ A : Matrix (Fin m) (Fin n) (ZMod q),
        lwrUnifEx (fun b : Fin m → ZMod q =>
          lwrUnifEx (fun w : Fin m → ZMod p =>
            D (rowRepairMatrixUnit A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z h₀) w)) =
        lwrUnifEx (fun w : Fin m → ZMod p =>
          lwrUnifEx (fun b : Fin m → ZMod q =>
            D (rowRepairMatrixUnit A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z h₀) w)) :=
      fun A => lwrUnifEx_comm _
    simp_rw [hcommBW]
    rw [lwrUnifEx_comm]
    have hinvMul : Ring.inverse h₀ * h₀ = 1 := Ring.inverse_mul_cancel h₀ hunit
    have hmulInv : h₀ * Ring.inverse h₀ = 1 := by rw [mul_comm]; exact hinvMul
    have hinner : ∀ w : Fin m → ZMod p,
        lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
          lwrUnifEx (fun b : Fin m → ZMod q =>
            D (rowRepairMatrixUnit A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z h₀) w)) =
        lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) => D A' w) := by
      intro w
      rw [← lwrUnifEx_prod]
      set kw : Fin m → ZMod q := fun i => (k : ZMod q) * ((w i).val : ZMod q)
      refine lwrUnifEx_bijective
        (fun ab : Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q) =>
          rowRepairMatrixUnit ab.1 (kw - ab.2) z h₀) ?_ (fun A' => D A' w)
      refine ⟨?_, ?_⟩
      · rintro ⟨A₁, b₁⟩ ⟨A₂, b₂⟩ hEq
        have hcEq : kw - b₁ = kw - b₂ := by
          ext i
          have hlast := congrFun (congrFun hEq i) (Fin.last n)
          simp only [rowRepairMatrixUnit, Matrix.of_apply, Fin.snoc_last] at hlast
          have := congrArg (h₀ * ·) hlast
          simpa [← mul_assoc, hmulInv] using this
        have hbEq : b₁ = b₂ := by
          ext i; have hi := congrFun hcEq i; simp only [Pi.sub_apply] at hi
          exact sub_left_inj.mp (by linear_combination -hi)
        subst hbEq
        have hAEq : A₁ = A₂ := by
          ext i j
          have hj := congrFun (congrFun hEq i) (Fin.castSucc j)
          simp only [rowRepairMatrixUnit, Matrix.of_apply, Fin.snoc_castSucc] at hj
          exact add_right_cancel hj
        exact Prod.ext hAEq rfl
      · intro A'
        let c : Fin m → ZMod q := fun i => h₀ * A' i (Fin.last n)
        let b : Fin m → ZMod q := kw - c
        let A : Matrix (Fin m) (Fin n) (ZMod q) := fun i j => A' i (Fin.castSucc j) - c i * (Ring.inverse h₀ * z j)
        refine ⟨(A, b), ?_⟩
        have hkwb : kw - b = c := by ext i; simp [b]
        dsimp only; rw [hkwb]
        ext i l
        refine Fin.lastCases ?_ ?_ l
        · simp only [rowRepairMatrixUnit, Matrix.of_apply, Fin.snoc_last, c, ← mul_assoc, hinvMul, one_mul]
        · intro j; simp [rowRepairMatrixUnit, A]
    simp_rw [hinner]
    exact lwrUnifEx_comm _
  have hrepairReal : ∀ (s : Fin n → ZMod q) (z : Fin n → ZMod q) (t : ZMod q),
      IsUnit (z ⬝ᵥ s + t) →
      lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
        lwrPmfEx (lwrIidPMF φ) (fun e : Fin m → ZMod q =>
          lwrUnifEx (fun w : Fin m → ZMod p =>
            D (rowRepairMatrixUnit A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - (A *ᵥ s + e))
                z (z ⬝ᵥ s + t)) w))) =
      lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
        lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
          D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s t + e') i)))) := by
    intro s z t hunit
    set h₀ : ZMod q := z ⬝ᵥ s + t
    have hinvMul : Ring.inverse h₀ * h₀ = 1 := Ring.inverse_mul_cancel h₀ hunit
    have hmulInv : h₀ * Ring.inverse h₀ = 1 := by rw [mul_comm]; exact hinvMul
    -- Expand `φ` as `idx ← U((Fin k)^m)` plus `e' ← ψ^m`, and fix `e'`!
    have h1 : ∀ A : Matrix (Fin m) (Fin n) (ZMod q),
        lwrPmfEx (lwrIidPMF φ) (fun e : Fin m → ZMod q =>
          lwrUnifEx (fun w : Fin m → ZMod p =>
            D (rowRepairMatrixUnit A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - (A *ᵥ s + e)) z h₀) w)) =
        lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
          lwrUnifEx (fun idx : Fin m → Fin k =>
            lwrUnifEx (fun w : Fin m → ZMod p =>
              D (rowRepairMatrixUnit A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
                  (A *ᵥ s + ((fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) + e'))) z h₀) w))) := by
      intro A
      rw [lwrPmfEx_iid_convolvedError]
      exact lwrUnifEx_pmfEx_comm (lwrIidPMF ψ) _
    simp_rw [h1]
    rw [lwrUnifEx_pmfEx_comm, lwrUnifEx_pmfEx_comm]
    refine Finset.sum_congr rfl fun e' _ => congrArg (lwrIidPMF ψ e' * ·) ?_
    -- Now for fixed `e'`, combine `(w, idx) ↦ c'` via `lwr_tiling_bijective`, then `(A, c') ↦ A'`!
    have htileVec : Function.Bijective
        (fun wi : (Fin m → ZMod p) × (Fin m → Fin k) =>
          fun i : Fin m => lwrTilingMap k p o (wi.1 i, wi.2 i)) := by
      have h1d := lwr_tiling_bijective hk hp o
      refine ⟨?_, ?_⟩
      · rintro ⟨w₁, i₁⟩ ⟨w₂, i₂⟩ hEq
        have hpair : ∀ l : Fin m, (w₁ l, i₁ l) = (w₂ l, i₂ l) := fun l =>
          h1d.1 (congrFun hEq l)
        exact Prod.ext (funext fun l => (Prod.mk.inj (hpair l)).1)
          (funext fun l => (Prod.mk.inj (hpair l)).2)
      · intro c'
        choose wiF hwf using fun l => h1d.2 (c' l)
        exact ⟨(fun l => (wiF l).1, fun l => (wiF l).2), funext hwf⟩
    have hroundTile : ∀ (w : Fin m → ZMod p) (idx : Fin m → Fin k) (i : Fin m),
        roundToZMod q p o (lwrTilingMap k p o (w i, idx i)) = w i := by
      intro w idx i
      unfold lwrTilingMap
      apply lwr_tiling_round hk hp o (w i) (o / (p : ℤ) - ((idx i).val : ℤ))
      · have hi : ((idx i).val : ℤ) < (k : ℤ) := by exact_mod_cast (idx i).isLt
        linarith
      · have hi : (0 : ℤ) ≤ ((idx i).val : ℤ) := by exact_mod_cast Nat.zero_le (idx i).val
        linarith
    have htileStep : ∀ A : Matrix (Fin m) (Fin n) (ZMod q),
        lwrUnifEx (fun idx : Fin m → Fin k => lwrUnifEx (fun w : Fin m → ZMod p =>
          D (rowRepairMatrixUnit A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
              (A *ᵥ s + ((fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) + e'))) z h₀) w)) =
        lwrUnifEx (fun c' : Fin m → ZMod q =>
          D (rowRepairMatrixUnit A (c' - e' - A *ᵥ s) z h₀) (fun i => roundToZMod q p o (c' i))) := by
      intro A
      rw [lwrUnifEx_comm, ← lwrUnifEx_prod]
      refine Eq.trans ?_ (lwrUnifEx_bijective _ htileVec
        (fun c' => D (rowRepairMatrixUnit A (c' - e' - A *ᵥ s) z h₀) (fun i => roundToZMod q p o (c' i))))
      congr 1; funext ⟨w, idx⟩
      have hdiff : ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
          (A *ᵥ s + ((fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) + e'))) =
          (fun i => lwrTilingMap k p o (w i, idx i)) - e' - A *ᵥ s := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply, lwrTilingMap, lwrRoundingErrorZ]; push_cast; ring
      have hwEq : w = fun i => roundToZMod q p o (lwrTilingMap k p o (w i, idx i)) :=
        funext fun i => (hroundTile w idx i).symm
      rw [hdiff]; conv_lhs => arg 2; rw [hwEq]
    simp_rw [htileStep]
    rw [← lwrUnifEx_prod]
    have hPsiId : ∀ (A : Matrix (Fin m) (Fin n) (ZMod q)) (c' : Fin m → ZMod q),
        rowRepairMatrixUnit A (c' - e' - A *ᵥ s) z h₀ *ᵥ Fin.snoc s t + e' = c' := by
      intro A c'
      rw [rowRepairMatrixUnit_mulVec A (c' - e' - A *ᵥ s) z s hunit rfl]
      ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have hbijA' : Function.Bijective
        (fun Ac : Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q) =>
          rowRepairMatrixUnit Ac.1 (Ac.2 - e' - Ac.1 *ᵥ s) z h₀) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, ?_⟩
      · rintro ⟨A₁, c'₁⟩ ⟨A₂, c'₂⟩ hEq
        dsimp only at hEq
        have hc'Eq : c'₁ = c'₂ := by rw [← hPsiId A₁ c'₁, hEq, hPsiId A₂ c'₂]
        subst hc'Eq
        have hcLast : c'₁ - e' - A₁ *ᵥ s = c'₁ - e' - A₂ *ᵥ s := by
          ext i
          have hlast := congrFun (congrFun hEq i) (Fin.last n)
          simp only [rowRepairMatrixUnit, Matrix.of_apply, Fin.snoc_last] at hlast
          have := congrArg (h₀ * ·) hlast
          simpa [← mul_assoc, hmulInv] using this
        have hAEq : A₁ = A₂ := by
          ext i j
          have hj := congrFun (congrFun hEq i) (Fin.castSucc j)
          simp only [rowRepairMatrixUnit, Matrix.of_apply, Fin.snoc_castSucc] at hj
          have hci := congrFun hcLast i
          rw [hci] at hj
          exact add_right_cancel hj
        exact Prod.ext hAEq rfl
      · have hcardMat : ∀ a b : ℕ, Fintype.card (Matrix (Fin a) (Fin b) (ZMod q)) = q ^ (a * b) := by
          intro a b
          rw [← Fintype.card_congr Matrix.of, Fintype.card_fun, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_fin, ZMod.card, ← pow_mul, Nat.mul_comm]
        rw [Fintype.card_prod, hcardMat m n, Fintype.card_fun, Fintype.card_fin, ZMod.card,
            hcardMat m (n + 1), ← pow_add, Nat.mul_add, Nat.mul_one]
    refine Eq.trans ?_ (lwrUnifEx_bijective _ hbijA'
      (fun A' => D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s t + e') i))))
    congr 1; funext ⟨A, c'⟩; rw [hPsiId A c']
  -- **Step 2: Spare-sample reduction (`useSpare_random` & `useSpare_real`)**
  set νq : ℝ := 1 - (Nat.totient q : ℝ) / (q : ℝ)
  have hSpareUnif :
      lwrUnifEx (fun Z : Matrix (Fin g) (Fin n) (ZMod q) =>
        lwrUnifEx (fun h : Fin g → ZMod q =>
          lwrUnifEx (fun A_sub : Matrix (Fin m) (Fin n) (ZMod q) =>
            lwrUnifEx (fun b_sub : Fin m → ZMod q => D_spare Z h A_sub b_sub)))) =
      (1 - νq ^ g) * Exp_LWR_Short_Unif := by
    have hinner : ∀ (Z : Matrix (Fin g) (Fin n) (ZMod q)) (h : Fin g → ZMod q),
        lwrUnifEx (fun A_sub => lwrUnifEx (fun b_sub => D_spare Z h A_sub b_sub)) =
        (if ∃ j : Fin g, IsUnit (h j) then (1 : ℝ) else 0) * Exp_LWR_Short_Unif := by
      intro Z h
      dsimp only [D_spare]
      by_cases hu : IsUnit (h (pickIdx h))
      · have hex : ∃ j : Fin g, IsUnit (h j) := (hpickUnit h).mp hu
        simp only [hu, hex, ↓reduceIte, one_mul]
        exact hrepairUnif (Z (pickIdx h)) (h (pickIdx h)) hu
      · have hnex : ¬ ∃ j : Fin g, IsUnit (h j) := fun hex => hu ((hpickUnit h).mpr hex)
        simp only [hu, hnex, ↓reduceIte, zero_mul, lwrUnifEx_const]
    simp_rw [hinner]
    have hcomp : ∀ h : Fin g → ZMod q,
        (if ∃ j : Fin g, IsUnit (h j) then (1 : ℝ) else 0) =
        1 - (if ¬ ∃ j : Fin g, IsUnit (h j) then (1 : ℝ) else 0) := by
      intro h; by_cases hx : ∃ j : Fin g, IsUnit (h j) <;> simp [hx]
    simp_rw [hcomp]
    have hconstZ :
        lwrUnifEx (fun h : Fin g → ZMod q =>
          (1 - (if ¬ ∃ j : Fin g, IsUnit (h j) then (1 : ℝ) else 0)) * Exp_LWR_Short_Unif) =
        (1 - νq ^ g) * Exp_LWR_Short_Unif := by
      have hflip : (fun h : Fin g → ZMod q =>
          (1 - (if ¬ ∃ j : Fin g, IsUnit (h j) then (1 : ℝ) else 0)) * Exp_LWR_Short_Unif) =
          (fun h : Fin g → ZMod q =>
            Exp_LWR_Short_Unif * (1 - (if ¬ ∃ j : Fin g, IsUnit (h j) then (1 : ℝ) else 0))) := by
        funext h; ring
      rw [hflip, lwrUnifEx_mul_left, lwrUnifEx_sub, lwrUnifEx_const, lwrUnifEx_not_hasUnit, mul_comm]
    rw [hconstZ]
    exact lwrUnifEx_const _
  have hSpareRealGood : ∀ s : Fin n → ZMod q, (∃ j : Fin n, IsUnit (s j)) →
      lwrUnifEx (fun Z : Matrix (Fin g) (Fin n) (ZMod q) =>
        lwrPmfEx (lwrIidPMF φ) (fun e₂ : Fin g → ZMod q =>
          lwrUnifEx (fun A_sub : Matrix (Fin m) (Fin n) (ZMod q) =>
            lwrPmfEx (lwrIidPMF φ) (fun e₃ : Fin m → ZMod q =>
              D_spare Z (Z *ᵥ s + e₂) A_sub (A_sub *ᵥ s + e₃))))) =
      (1 - νq ^ g) * lwrPmfEx φ (fun t : ZMod q =>
        lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
          lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
            D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s t + e') i))))) := by
    intro s hsUnit
    let f (t : ZMod q) : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
        lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
          D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s t + e') i))))
    have hstep1 : ∀ (Z : Matrix (Fin g) (Fin n) (ZMod q)) (e₂ : Fin g → ZMod q),
        lwrUnifEx (fun A_sub : Matrix (Fin m) (Fin n) (ZMod q) =>
          lwrPmfEx (lwrIidPMF φ) (fun e₃ : Fin m → ZMod q =>
            D_spare Z (Z *ᵥ s + e₂) A_sub (A_sub *ᵥ s + e₃))) =
        if ∃ j : Fin g, IsUnit ((Z *ᵥ s + e₂) j) then f (e₂ (pickIdx (Z *ᵥ s + e₂))) else 0 := by
      intro Z e₂
      set h := Z *ᵥ s + e₂
      dsimp only [D_spare]
      by_cases hu : IsUnit (h (pickIdx h))
      · have hex : ∃ j : Fin g, IsUnit (h j) := (hpickUnit h).mp hu
        simp only [hu, hex, ↓reduceIte]
        have hheq : Z (pickIdx h) ⬝ᵥ s + e₂ (pickIdx h) = h (pickIdx h) := rfl
        have hu' : IsUnit (Z (pickIdx h) ⬝ᵥ s + e₂ (pickIdx h)) := by rwa [hheq]
        simpa only [hheq] using hrepairReal s (Z (pickIdx h)) (e₂ (pickIdx h)) hu'
      · have hnex : ¬ ∃ j : Fin g, IsUnit (h j) := fun hex => hu ((hpickUnit h).mpr hex)
        simp only [hu, hnex, ↓reduceIte]
        have hzero : lwrPmfEx (lwrIidPMF φ) (fun _ : Fin m → ZMod q => (0 : ℝ)) = 0 := by
          unfold lwrPmfEx; simp
        simp_rw [hzero, lwrUnifEx_const]
    simp_rw [hstep1]
    rw [lwrUnifEx_pmfEx_comm]
    have hreplZ : ∀ e₂ : Fin g → ZMod q,
        lwrUnifEx (fun Z : Matrix (Fin g) (Fin n) (ZMod q) =>
          if ∃ j : Fin g, IsUnit ((Z *ᵥ s + e₂) j) then f (e₂ (pickIdx (Z *ᵥ s + e₂))) else 0) =
        lwrUnifEx (fun h : Fin g → ZMod q =>
          if ∃ j : Fin g, IsUnit (h j) then f (e₂ (pickIdx h)) else 0) :=
      fun e₂ => (lwrUnifEx_mulVec_of_hasUnit hsUnit (fun y =>
        if ∃ j : Fin g, IsUnit ((y + e₂) j) then f (e₂ (pickIdx (y + e₂))) else 0)).trans
        (lwrUnifEx_add_right e₂ (fun h => if ∃ j : Fin g, IsUnit (h j) then f (e₂ (pickIdx h)) else 0))
    simp_rw [hreplZ]
    rw [← lwrUnifEx_pmfEx_comm]
    have hforH : ∀ h : Fin g → ZMod q,
        lwrPmfEx (lwrIidPMF φ) (fun e₂ : Fin g → ZMod q =>
          if ∃ j : Fin g, IsUnit (h j) then f (e₂ (pickIdx h)) else 0) =
        lwrPmfEx φ f * (1 - (if ¬ ∃ j : Fin g, IsUnit (h j) then (1 : ℝ) else 0)) := by
      intro h
      by_cases hex : ∃ j : Fin g, IsUnit (h j)
      · simp only [hex, not_true_eq_false, ↓reduceIte, sub_zero, mul_one]
        exact lwrPmfEx_iid_apply hφ1 (pickIdx h) f
      · simp only [hex, not_false_eq_true, ↓reduceIte, sub_self, mul_zero]
        unfold lwrPmfEx; simp
    rw [show (fun h : Fin g → ZMod q =>
        lwrPmfEx (lwrIidPMF φ) (fun e₂ : Fin g → ZMod q =>
          if ∃ j : Fin g, IsUnit (h j) then f (e₂ (pickIdx h)) else 0)) =
        (fun h : Fin g → ZMod q =>
          lwrPmfEx φ f * (1 - (if ¬ ∃ j : Fin g, IsUnit (h j) then (1 : ℝ) else 0))) from funext hforH]
    rw [lwrUnifEx_mul_left, lwrUnifEx_sub, lwrUnifEx_const, lwrUnifEx_not_hasUnit, mul_comm]
  -- **Step 3: Normal-form reduction (`accepts_normalize`)**
  -- Splitting `A_tot, b_tot` via `split` into `(A₁, b₁), (A₂, b₂), (A₃, b₃)`!
  let splitMatEquiv :
      (Matrix (Fin (g + n)) (Fin n) (ZMod q) × Matrix (Fin g) (Fin n) (ZMod q) × Matrix (Fin m) (Fin n) (ZMod q)) ≃
      Matrix (Fin (m + n + 2 * g)) (Fin n) (ZMod q) :=
    { toFun := fun ⟨A₁, A₂, A₃⟩ i j =>
        match split.symm i with
        | Sum.inl i₁ => A₁ i₁ j
        | Sum.inr (Sum.inl i₂) => A₂ i₂ j
        | Sum.inr (Sum.inr i₃) => A₃ i₃ j
      invFun := fun A =>
        (fun i j => A (split (Sum.inl i)) j,
         fun i j => A (split (Sum.inr (Sum.inl i))) j,
         fun i j => A (split (Sum.inr (Sum.inr i))) j)
      left_inv := fun ⟨A₁, A₂, A₃⟩ => by
        refine Prod.ext (by ext i j; simp) (Prod.ext (by ext i j; simp) (by ext i j; simp))
      right_inv := fun A => by
        ext i j
        dsimp only
        cases h : split.symm i with
        | inl i₁ =>
          have hi : split (Sum.inl i₁) = i := by rw [← h, split.apply_symm_apply]
          dsimp only; rw [hi]
        | inr r => cases r with
          | inl i₂ =>
            have hi : split (Sum.inr (Sum.inl i₂)) = i := by rw [← h, split.apply_symm_apply]
            dsimp only; rw [hi]
          | inr i₃ =>
            have hi : split (Sum.inr (Sum.inr i₃)) = i := by rw [← h, split.apply_symm_apply]
            dsimp only; rw [hi] }
  let splitVecEquiv :
      ((Fin (g + n) → ZMod q) × (Fin g → ZMod q) × (Fin m → ZMod q)) ≃ (Fin (m + n + 2 * g) → ZMod q) :=
    { toFun := fun ⟨b₁, b₂, b₃⟩ i =>
        match split.symm i with
        | Sum.inl i₁ => b₁ i₁
        | Sum.inr (Sum.inl i₂) => b₂ i₂
        | Sum.inr (Sum.inr i₃) => b₃ i₃
      invFun := fun b =>
        (fun i => b (split (Sum.inl i)),
         fun i => b (split (Sum.inr (Sum.inl i))),
         fun i => b (split (Sum.inr (Sum.inr i))))
      left_inv := fun ⟨b₁, b₂, b₃⟩ => by
        refine Prod.ext (by ext i; simp) (Prod.ext (by ext i; simp) (by ext i; simp))
      right_inv := fun b => by
        ext i
        dsimp only
        cases h : split.symm i with
        | inl i₁ =>
          have hi : split (Sum.inl i₁) = i := by rw [← h, split.apply_symm_apply]
          dsimp only; rw [hi]
        | inr r => cases r with
          | inl i₂ =>
            have hi : split (Sum.inr (Sum.inl i₂)) = i := by rw [← h, split.apply_symm_apply]
            dsimp only; rw [hi]
          | inr i₃ =>
            have hi : split (Sum.inr (Sum.inr i₃)) = i := by rw [← h, split.apply_symm_apply]
            dsimp only; rw [hi] }
  -- Substitution bijection for any `A₁` with `(lwrEliminate A₁).succeeded = true`!
  have hsubMatBij : ∀ {r : ℕ} (A₁ : Matrix (Fin (g + n)) (Fin n) (ZMod q)),
      (lwrEliminate A₁).succeeded = true →
      Function.Bijective (fun A : Matrix (Fin r) (Fin n) (ZMod q) => -(A * (lwrEliminate A₁).inverse)) := by
    intro r A₁ hok
    refine Finite.injective_iff_bijective.mp ?_
    refine Function.LeftInverse.injective (g := fun C : Matrix (Fin r) (Fin n) (ZMod q) =>
      -C * A₁.submatrix (lwrEliminate A₁).rows id) fun A => ?_
    simp [Matrix.mul_assoc, lwrEliminate_inverse_mul hok]
  -- Evaluate `Exp_LWE_Unif` = `lwrSpanProbability q n g * (1 - νq ^ g) * Exp_LWR_Short_Unif`!
  have hLweUnifEq : Exp_LWE_Unif =
      lwrSpanProbability q n g * ((1 - νq ^ g) * Exp_LWR_Short_Unif) := by
    dsimp only [Exp_LWE_Unif]
    rw [← lwrUnifEx_bijective splitMatEquiv splitMatEquiv.bijective]
    rw [lwrUnifEx_prod (fun A₁ (A23 : Matrix (Fin g) (Fin n) (ZMod q) × Matrix (Fin m) (Fin n) (ZMod q)) =>
      lwrUnifEx (fun b_tot => D_red (splitMatEquiv (A₁, A23)) b_tot))]
    have hsplitInner : ∀ A₁ : Matrix (Fin (g + n)) (Fin n) (ZMod q),
        lwrUnifEx (fun A23 : Matrix (Fin g) (Fin n) (ZMod q) × Matrix (Fin m) (Fin n) (ZMod q) =>
          lwrUnifEx (fun b_tot => D_red (splitMatEquiv (A₁, A23)) b_tot)) =
        lwrUnifEx (fun A₂ : Matrix (Fin g) (Fin n) (ZMod q) =>
          lwrUnifEx (fun A₃ : Matrix (Fin m) (Fin n) (ZMod q) =>
            lwrUnifEx (fun b₁ : Fin (g + n) → ZMod q =>
              lwrUnifEx (fun b₂ : Fin g → ZMod q =>
                lwrUnifEx (fun b₃ : Fin m → ZMod q =>
                  D_red (splitMatEquiv (A₁, A₂, A₃)) (splitVecEquiv (b₁, b₂, b₃))))))) := by
      intro A₁
      rw [lwrUnifEx_prod (fun A₂ A₃ => lwrUnifEx (fun b_tot => D_red (splitMatEquiv (A₁, A₂, A₃)) b_tot))]
      congr 1; funext A₂; congr 1; funext A₃
      rw [← lwrUnifEx_bijective splitVecEquiv splitVecEquiv.bijective,
          lwrUnifEx_prod (fun b₁ (b23 : (Fin g → ZMod q) × (Fin m → ZMod q)) =>
            D_red (splitMatEquiv (A₁, A₂, A₃)) (splitVecEquiv (b₁, b23)))]
      congr 1; funext b₁
      exact lwrUnifEx_prod (fun b₂ b₃ => D_red (splitMatEquiv (A₁, A₂, A₃)) (splitVecEquiv (b₁, b₂, b₃)))
    simp_rw [hsplitInner]
    have hforA1 : ∀ A₁ : Matrix (Fin (g + n)) (Fin n) (ZMod q),
        lwrUnifEx (fun A₂ : Matrix (Fin g) (Fin n) (ZMod q) =>
          lwrUnifEx (fun A₃ : Matrix (Fin m) (Fin n) (ZMod q) =>
            lwrUnifEx (fun b₁ : Fin (g + n) → ZMod q =>
              lwrUnifEx (fun b₂ : Fin g → ZMod q =>
                lwrUnifEx (fun b₃ : Fin m → ZMod q =>
                  D_red (splitMatEquiv (A₁, A₂, A₃)) (splitVecEquiv (b₁, b₂, b₃))))))) =
        (if (lwrEliminate A₁).succeeded = true then (1 : ℝ) else 0) *
          ((1 - νq ^ g) * Exp_LWR_Short_Unif) := by
      intro A₁
      have hsplitRed : ∀ (A₂ : Matrix (Fin g) (Fin n) (ZMod q)) (A₃ : Matrix (Fin m) (Fin n) (ZMod q))
          (b₁ : Fin (g + n) → ZMod q) (b₂ : Fin g → ZMod q) (b₃ : Fin m → ZMod q),
          D_red (splitMatEquiv (A₁, A₂, A₃)) (splitVecEquiv (b₁, b₂, b₃)) =
          if (lwrEliminate A₁).succeeded = true then
            D_spare (-(A₂ * (lwrEliminate A₁).inverse))
              (-(A₂ * (lwrEliminate A₁).inverse) *ᵥ (b₁ ∘ (lwrEliminate A₁).rows) + b₂)
              (-(A₃ * (lwrEliminate A₁).inverse))
              (-(A₃ * (lwrEliminate A₁).inverse) *ᵥ (b₁ ∘ (lwrEliminate A₁).rows) + b₃)
          else 0 := by
        intro A₂ A₃ b₁ b₂ b₃
        have h1 : (fun i j => splitMatEquiv (A₁, A₂, A₃) (split (Sum.inl i)) j) = A₁ :=
          congrArg Prod.fst (splitMatEquiv.left_inv (A₁, A₂, A₃))
        have h2 : (fun i j => splitMatEquiv (A₁, A₂, A₃) (split (Sum.inr (Sum.inl i))) j) = A₂ :=
          congrArg (Prod.fst ∘ Prod.snd) (splitMatEquiv.left_inv (A₁, A₂, A₃))
        have h3 : (fun i j => splitMatEquiv (A₁, A₂, A₃) (split (Sum.inr (Sum.inr i))) j) = A₃ :=
          congrArg (Prod.snd ∘ Prod.snd) (splitMatEquiv.left_inv (A₁, A₂, A₃))
        have hb1 : (fun i => splitVecEquiv (b₁, b₂, b₃) (split (Sum.inl i))) = b₁ :=
          congrArg Prod.fst (splitVecEquiv.left_inv (b₁, b₂, b₃))
        have hb2 : (fun i => splitVecEquiv (b₁, b₂, b₃) (split (Sum.inr (Sum.inl i)))) = b₂ :=
          congrArg (Prod.fst ∘ Prod.snd) (splitVecEquiv.left_inv (b₁, b₂, b₃))
        have hb3 : (fun i => splitVecEquiv (b₁, b₂, b₃) (split (Sum.inr (Sum.inr i)))) = b₃ :=
          congrArg (Prod.snd ∘ Prod.snd) (splitVecEquiv.left_inv (b₁, b₂, b₃))
        dsimp only [D_red, D_spare, pickIdx]
        rw [h1, h2, h3, hb1, hb2, hb3]
      simp_rw [hsplitRed]
      by_cases hok : (lwrEliminate A₁).succeeded = true
      · simp only [hok, ↓reduceIte, one_mul]
        have hinner3 : ∀ (Ds : Matrix (Fin g) (Fin n) (ZMod q) → (Fin g → ZMod q) →
            Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → ℝ)
            (A₂ : Matrix (Fin g) (Fin n) (ZMod q)) (A₃ : Matrix (Fin m) (Fin n) (ZMod q)),
            lwrUnifEx (fun b₁ : Fin (g + n) → ZMod q =>
              lwrUnifEx (fun b₂ : Fin g → ZMod q =>
                lwrUnifEx (fun b₃ : Fin m → ZMod q =>
                  Ds (-(A₂ * (lwrEliminate A₁).inverse))
                    (-(A₂ * (lwrEliminate A₁).inverse) *ᵥ (b₁ ∘ (lwrEliminate A₁).rows) + b₂)
                    (-(A₃ * (lwrEliminate A₁).inverse))
                    (-(A₃ * (lwrEliminate A₁).inverse) *ᵥ (b₁ ∘ (lwrEliminate A₁).rows) + b₃)))) =
            lwrUnifEx (fun b₂ : Fin g → ZMod q =>
              lwrUnifEx (fun b₃ : Fin m → ZMod q =>
                Ds (-(A₂ * (lwrEliminate A₁).inverse)) b₂ (-(A₃ * (lwrEliminate A₁).inverse)) b₃)) := by
          intro Ds A₂ A₃
          trans lwrUnifEx (fun _b₁ : Fin (g + n) → ZMod q =>
            lwrUnifEx (fun b₂ : Fin g → ZMod q =>
              lwrUnifEx (fun b₃ : Fin m → ZMod q =>
                Ds (-(A₂ * (lwrEliminate A₁).inverse)) b₂ (-(A₃ * (lwrEliminate A₁).inverse)) b₃)))
          · refine congrArg lwrUnifEx (funext fun b₁ => ?_)
            trans lwrUnifEx (fun b₂ : Fin g → ZMod q =>
              lwrUnifEx (fun b₃ : Fin m → ZMod q =>
                Ds (-(A₂ * (lwrEliminate A₁).inverse))
                  (-(A₂ * (lwrEliminate A₁).inverse) *ᵥ (b₁ ∘ (lwrEliminate A₁).rows) + b₂)
                  (-(A₃ * (lwrEliminate A₁).inverse)) b₃))
            · refine congrArg lwrUnifEx (funext fun b₂ => ?_)
              exact lwrUnifEx_add_left
                (-(A₃ * (lwrEliminate A₁).inverse) *ᵥ (b₁ ∘ (lwrEliminate A₁).rows))
                (fun b₃ => Ds (-(A₂ * (lwrEliminate A₁).inverse))
                  (-(A₂ * (lwrEliminate A₁).inverse) *ᵥ (b₁ ∘ (lwrEliminate A₁).rows) + b₂)
                  (-(A₃ * (lwrEliminate A₁).inverse)) b₃)
            · exact lwrUnifEx_add_left
                (-(A₂ * (lwrEliminate A₁).inverse) *ᵥ (b₁ ∘ (lwrEliminate A₁).rows))
                (fun b₂ => lwrUnifEx (fun b₃ =>
                  Ds (-(A₂ * (lwrEliminate A₁).inverse)) b₂ (-(A₃ * (lwrEliminate A₁).inverse)) b₃))
          · exact lwrUnifEx_const _
        have hstepA : lwrUnifEx (fun A₂ : Matrix (Fin g) (Fin n) (ZMod q) =>
            lwrUnifEx (fun A₃ : Matrix (Fin m) (Fin n) (ZMod q) =>
              lwrUnifEx (fun b₁ : Fin (g + n) → ZMod q =>
                lwrUnifEx (fun b₂ : Fin g → ZMod q =>
                  lwrUnifEx (fun b₃ : Fin m → ZMod q =>
                    D_spare (-(A₂ * (lwrEliminate A₁).inverse))
                      (-(A₂ * (lwrEliminate A₁).inverse) *ᵥ (b₁ ∘ (lwrEliminate A₁).rows) + b₂)
                      (-(A₃ * (lwrEliminate A₁).inverse))
                      (-(A₃ * (lwrEliminate A₁).inverse) *ᵥ (b₁ ∘ (lwrEliminate A₁).rows) + b₃)))))) =
            lwrUnifEx (fun A₂ : Matrix (Fin g) (Fin n) (ZMod q) =>
              lwrUnifEx (fun A₃ : Matrix (Fin m) (Fin n) (ZMod q) =>
                lwrUnifEx (fun b₂ : Fin g → ZMod q =>
                  lwrUnifEx (fun b₃ : Fin m → ZMod q =>
                    D_spare (-(A₂ * (lwrEliminate A₁).inverse)) b₂ (-(A₃ * (lwrEliminate A₁).inverse)) b₃)))) :=
          congrArg lwrUnifEx (funext fun A₂ => congrArg lwrUnifEx (funext fun A₃ => hinner3 D_spare A₂ A₃))
        rw [hstepA]
        have hA3 : ∀ (A₂ : Matrix (Fin g) (Fin n) (ZMod q)),
            lwrUnifEx (fun A₃ : Matrix (Fin m) (Fin n) (ZMod q) =>
              lwrUnifEx (fun b₂ => lwrUnifEx (fun b₃ =>
                D_spare (-(A₂ * (lwrEliminate A₁).inverse)) b₂ (-(A₃ * (lwrEliminate A₁).inverse)) b₃))) =
            lwrUnifEx (fun A_sub : Matrix (Fin m) (Fin n) (ZMod q) =>
              lwrUnifEx (fun b₂ => lwrUnifEx (fun b₃ =>
                D_spare (-(A₂ * (lwrEliminate A₁).inverse)) b₂ A_sub b₃))) :=
          fun A₂ => lwrUnifEx_bijective _ (hsubMatBij (r := m) A₁ hok)
            (fun A_sub => lwrUnifEx (fun b₂ => lwrUnifEx (fun b₃ =>
              D_spare (-(A₂ * (lwrEliminate A₁).inverse)) b₂ A_sub b₃)))
        rw [show (fun A₂ : Matrix (Fin g) (Fin n) (ZMod q) =>
            lwrUnifEx (fun A₃ : Matrix (Fin m) (Fin n) (ZMod q) =>
              lwrUnifEx (fun b₂ => lwrUnifEx (fun b₃ =>
                D_spare (-(A₂ * (lwrEliminate A₁).inverse)) b₂ (-(A₃ * (lwrEliminate A₁).inverse)) b₃)))) =
            (fun A₂ : Matrix (Fin g) (Fin n) (ZMod q) =>
              lwrUnifEx (fun A_sub : Matrix (Fin m) (Fin n) (ZMod q) =>
                lwrUnifEx (fun b₂ => lwrUnifEx (fun b₃ =>
                  D_spare (-(A₂ * (lwrEliminate A₁).inverse)) b₂ A_sub b₃)))) from funext hA3]
        rw [lwrUnifEx_bijective _ (hsubMatBij (r := g) A₁ hok)
          (fun Z => lwrUnifEx (fun A_sub => lwrUnifEx (fun b₂ => lwrUnifEx (fun b₃ => D_spare Z b₂ A_sub b₃))))]
        have hswap : lwrUnifEx (fun Z : Matrix (Fin g) (Fin n) (ZMod q) =>
            lwrUnifEx (fun A_sub : Matrix (Fin m) (Fin n) (ZMod q) =>
              lwrUnifEx (fun b₂ : Fin g → ZMod q =>
                lwrUnifEx (fun b₃ : Fin m → ZMod q => D_spare Z b₂ A_sub b₃)))) =
            lwrUnifEx (fun Z => lwrUnifEx (fun b₂ => lwrUnifEx (fun A_sub => lwrUnifEx (fun b₃ => D_spare Z b₂ A_sub b₃)))) := by
          congr 1; funext Z; exact lwrUnifEx_comm _
        rw [hswap, hSpareUnif]
      · simp only [ite_eq_right hok, zero_mul, lwrUnifEx_const]
    simp_rw [hforA1]
    simp_rw [mul_comm _ ((1 - νq ^ g) * Exp_LWR_Short_Unif)]
    rw [lwrUnifEx_mul_left, lwrUnifEx_eliminate_succeeded, mul_comm]
  -- Evaluate `Exp_LWE_Real` = `lwrSpanProbability q n g * Exp_Spare_Real`!
  let Exp_Spare_Real : ℝ :=
    lwrPmfEx (lwrIidPMF φ) (fun s_short : Fin n → ZMod q =>
      lwrUnifEx (fun Z : Matrix (Fin g) (Fin n) (ZMod q) =>
        lwrPmfEx (lwrIidPMF φ) (fun e₂ : Fin g → ZMod q =>
          lwrUnifEx (fun A_sub : Matrix (Fin m) (Fin n) (ZMod q) =>
            lwrPmfEx (lwrIidPMF φ) (fun e₃ : Fin m → ZMod q =>
              D_spare Z (Z *ᵥ s_short + e₂) A_sub (A_sub *ᵥ s_short + e₃))))))
  have hLweRealEq : Exp_LWE_Real = lwrSpanProbability q n g * Exp_Spare_Real := by
    -- Helper to split `lwrPmfEx (lwrIidPMF φ)` on `Fin (m + n + 2 * g)` into `(e₁, e₂, e₃)`!
    have hpmfSplit : ∀ F : (Fin (m + n + 2 * g) → ZMod q) → ℝ,
        lwrPmfEx (lwrIidPMF φ) F =
        lwrPmfEx (lwrIidPMF φ) (fun e₁ : Fin (g + n) → ZMod q =>
          lwrPmfEx (lwrIidPMF φ) (fun e₂ : Fin g → ZMod q =>
            lwrPmfEx (lwrIidPMF φ) (fun e₃ : Fin m → ZMod q => F (splitVecEquiv (e₁, e₂, e₃))))) := by
      intro F
      unfold lwrPmfEx lwrIidPMF
      rw [← Fintype.sum_equiv splitVecEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₃ _ => ?_
      have hprod : (∏ i : Fin (m + n + 2 * g), φ (splitVecEquiv (e₁, e₂, e₃) i)) =
          (∏ i₁ : Fin (g + n), φ (e₁ i₁)) * ((∏ i₂ : Fin g, φ (e₂ i₂)) * (∏ i₃ : Fin m, φ (e₃ i₃))) := by
        rw [← Fintype.prod_equiv split _ _ (fun _ => rfl), Fintype.prod_sum_type, Fintype.prod_sum_type]
        simp [splitVecEquiv]
      rw [hprod]; ring
    dsimp only [Exp_LWE_Real]
    rw [lwrUnifEx_comm]
    have hforS : ∀ s : Fin n → ZMod q,
        lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * g)) (Fin n) (ZMod q) =>
          lwrPmfEx (lwrIidPMF φ) (fun e_tot => D_red A_tot (A_tot *ᵥ s + e_tot))) =
        lwrSpanProbability q n g * Exp_Spare_Real := by
      intro s
      rw [← lwrUnifEx_bijective splitMatEquiv splitMatEquiv.bijective]
      rw [lwrUnifEx_prod (fun A₁ (A23 : Matrix (Fin g) (Fin n) (ZMod q) × Matrix (Fin m) (Fin n) (ZMod q)) =>
        lwrPmfEx (lwrIidPMF φ) (fun e_tot => D_red (splitMatEquiv (A₁, A23)) (splitMatEquiv (A₁, A23) *ᵥ s + e_tot)))]
      have hsplitInnerR : ∀ A₁ : Matrix (Fin (g + n)) (Fin n) (ZMod q),
          lwrUnifEx (fun A23 : Matrix (Fin g) (Fin n) (ZMod q) × Matrix (Fin m) (Fin n) (ZMod q) =>
            lwrPmfEx (lwrIidPMF φ) (fun e_tot =>
              D_red (splitMatEquiv (A₁, A23)) (splitMatEquiv (A₁, A23) *ᵥ s + e_tot))) =
          lwrUnifEx (fun A₂ : Matrix (Fin g) (Fin n) (ZMod q) =>
            lwrUnifEx (fun A₃ : Matrix (Fin m) (Fin n) (ZMod q) =>
              lwrPmfEx (lwrIidPMF φ) (fun e₁ =>
                lwrPmfEx (lwrIidPMF φ) (fun e₂ =>
                  lwrPmfEx (lwrIidPMF φ) (fun e₃ =>
                    D_red (splitMatEquiv (A₁, A₂, A₃))
                      (splitMatEquiv (A₁, A₂, A₃) *ᵥ s + splitVecEquiv (e₁, e₂, e₃))))))) := by
        intro A₁
        rw [lwrUnifEx_prod (fun A₂ A₃ => lwrPmfEx (lwrIidPMF φ) (fun e_tot =>
          D_red (splitMatEquiv (A₁, A₂, A₃)) (splitMatEquiv (A₁, A₂, A₃) *ᵥ s + e_tot)))]
        congr 1; funext A₂; congr 1; funext A₃
        exact hpmfSplit _
      simp_rw [hsplitInnerR]
      have hforA1 : ∀ A₁ : Matrix (Fin (g + n)) (Fin n) (ZMod q),
          lwrUnifEx (fun A₂ : Matrix (Fin g) (Fin n) (ZMod q) =>
            lwrUnifEx (fun A₃ : Matrix (Fin m) (Fin n) (ZMod q) =>
              lwrPmfEx (lwrIidPMF φ) (fun e₁ =>
                lwrPmfEx (lwrIidPMF φ) (fun e₂ =>
                  lwrPmfEx (lwrIidPMF φ) (fun e₃ =>
                    D_red (splitMatEquiv (A₁, A₂, A₃))
                      (splitMatEquiv (A₁, A₂, A₃) *ᵥ s + splitVecEquiv (e₁, e₂, e₃))))))) =
          (if (lwrEliminate A₁).succeeded = true then (1 : ℝ) else 0) * Exp_Spare_Real := by
        intro A₁
        have hsplitRed : ∀ (A₂ : Matrix (Fin g) (Fin n) (ZMod q)) (A₃ : Matrix (Fin m) (Fin n) (ZMod q))
            (e₁ : Fin (g + n) → ZMod q) (e₂ : Fin g → ZMod q) (e₃ : Fin m → ZMod q),
            D_red (splitMatEquiv (A₁, A₂, A₃))
              (splitMatEquiv (A₁, A₂, A₃) *ᵥ s + splitVecEquiv (e₁, e₂, e₃)) =
            if (lwrEliminate A₁).succeeded = true then
              D_spare (-(A₂ * (lwrEliminate A₁).inverse))
                (-(A₂ * (lwrEliminate A₁).inverse) *ᵥ ((A₁ *ᵥ s + e₁) ∘ (lwrEliminate A₁).rows) + (A₂ *ᵥ s + e₂))
                (-(A₃ * (lwrEliminate A₁).inverse))
                (-(A₃ * (lwrEliminate A₁).inverse) *ᵥ ((A₁ *ᵥ s + e₁) ∘ (lwrEliminate A₁).rows) + (A₃ *ᵥ s + e₃))
            else 0 := by
          intro A₂ A₃ e₁ e₂ e₃
          have h1 : (fun i j => splitMatEquiv (A₁, A₂, A₃) (split (Sum.inl i)) j) = A₁ :=
            congrArg Prod.fst (splitMatEquiv.left_inv (A₁, A₂, A₃))
          have h2 : (fun i j => splitMatEquiv (A₁, A₂, A₃) (split (Sum.inr (Sum.inl i))) j) = A₂ :=
            congrArg (Prod.fst ∘ Prod.snd) (splitMatEquiv.left_inv (A₁, A₂, A₃))
          have h3 : (fun i j => splitMatEquiv (A₁, A₂, A₃) (split (Sum.inr (Sum.inr i))) j) = A₃ :=
            congrArg (Prod.snd ∘ Prod.snd) (splitMatEquiv.left_inv (A₁, A₂, A₃))
          have hb1 : (fun i => (splitMatEquiv (A₁, A₂, A₃) *ᵥ s + splitVecEquiv (e₁, e₂, e₃)) (split (Sum.inl i))) =
              A₁ *ᵥ s + e₁ := by
            have he1 : (fun i => splitVecEquiv (e₁, e₂, e₃) (split (Sum.inl i))) = e₁ :=
              congrArg Prod.fst (splitVecEquiv.left_inv (e₁, e₂, e₃))
            ext i
            simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
            rw [← congrFun he1 i]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← congrFun (congrFun h1 i) j]
          have hb2 : (fun i => (splitMatEquiv (A₁, A₂, A₃) *ᵥ s + splitVecEquiv (e₁, e₂, e₃)) (split (Sum.inr (Sum.inl i)))) =
              A₂ *ᵥ s + e₂ := by
            have he2 : (fun i => splitVecEquiv (e₁, e₂, e₃) (split (Sum.inr (Sum.inl i)))) = e₂ :=
              congrArg (Prod.fst ∘ Prod.snd) (splitVecEquiv.left_inv (e₁, e₂, e₃))
            ext i
            simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
            rw [← congrFun he2 i]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← congrFun (congrFun h2 i) j]
          have hb3 : (fun i => (splitMatEquiv (A₁, A₂, A₃) *ᵥ s + splitVecEquiv (e₁, e₂, e₃)) (split (Sum.inr (Sum.inr i)))) =
              A₃ *ᵥ s + e₃ := by
            have he3 : (fun i => splitVecEquiv (e₁, e₂, e₃) (split (Sum.inr (Sum.inr i)))) = e₃ :=
              congrArg (Prod.snd ∘ Prod.snd) (splitVecEquiv.left_inv (e₁, e₂, e₃))
            ext i
            simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
            rw [← congrFun he3 i]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← congrFun (congrFun h3 i) j]
          dsimp only [D_red, D_spare, pickIdx]
          rw [h1, h2, h3, hb1, hb2, hb3]
        simp_rw [hsplitRed]
        by_cases hok : (lwrEliminate A₁).succeeded = true
        · simp only [hok, ↓reduceIte, one_mul]
          -- Cancel `-(A_k * B) *ᵥ ((A₁ *ᵥ s) ∘ rows) + A_k *ᵥ s = 0`!
          have hcancel : ∀ {r : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod q)) (e₁ : Fin (g + n) → ZMod q)
              (e : Fin r → ZMod q),
              -(A * (lwrEliminate A₁).inverse) *ᵥ ((A₁ *ᵥ s + e₁) ∘ (lwrEliminate A₁).rows) + (A *ᵥ s + e) =
              -(A * (lwrEliminate A₁).inverse) *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e := by
            intro r A e₁ e
            have hcomp : (A₁ *ᵥ s + e₁) ∘ (lwrEliminate A₁).rows =
                (A₁ *ᵥ s) ∘ (lwrEliminate A₁).rows + e₁ ∘ (lwrEliminate A₁).rows := rfl
            rw [hcomp, Matrix.mulVec_add, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
                lwrEliminate_solves hok s]
            ext i; simp only [Pi.add_apply, Pi.neg_apply]; ring
          simp_rw [hcancel]
          -- Commute `lwrPmfEx e₁` outside `lwrUnifEx A₂, A₃`, substitute `A₂, A₃` via `hsubMatBij`, then apply `lwrPmfEx_iid_comp`!
          have hcommA : ∀ (F : (Fin (g + n) → ZMod q) → Matrix (Fin g) (Fin n) (ZMod q) →
              Matrix (Fin m) (Fin n) (ZMod q) → ℝ),
              lwrUnifEx (fun A₂ => lwrUnifEx (fun A₃ => lwrPmfEx (lwrIidPMF φ) (fun e₁ => F e₁ A₂ A₃))) =
              lwrPmfEx (lwrIidPMF φ) (fun e₁ => lwrUnifEx (fun A₂ => lwrUnifEx (fun A₃ => F e₁ A₂ A₃))) := by
            intro F
            have h1 : ∀ A₂, lwrUnifEx (fun A₃ => lwrPmfEx (lwrIidPMF φ) (fun e₁ => F e₁ A₂ A₃)) =
                lwrPmfEx (lwrIidPMF φ) (fun e₁ => lwrUnifEx (fun A₃ => F e₁ A₂ A₃)) :=
              fun A₂ => lwrUnifEx_pmfEx_comm (lwrIidPMF φ) _
            simp_rw [h1]
            exact lwrUnifEx_pmfEx_comm (lwrIidPMF φ) _
          rw [hcommA]
          have hforE1 : ∀ e₁ : Fin (g + n) → ZMod q,
              lwrUnifEx (fun A₂ : Matrix (Fin g) (Fin n) (ZMod q) =>
                lwrUnifEx (fun A₃ : Matrix (Fin m) (Fin n) (ZMod q) =>
                  lwrPmfEx (lwrIidPMF φ) (fun e₂ => lwrPmfEx (lwrIidPMF φ) (fun e₃ =>
                    D_spare (-(A₂ * (lwrEliminate A₁).inverse))
                      (-(A₂ * (lwrEliminate A₁).inverse) *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₂)
                      (-(A₃ * (lwrEliminate A₁).inverse))
                      (-(A₃ * (lwrEliminate A₁).inverse) *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₃))))) =
              lwrUnifEx (fun Z : Matrix (Fin g) (Fin n) (ZMod q) =>
                lwrPmfEx (lwrIidPMF φ) (fun e₂ =>
                  lwrUnifEx (fun A_sub : Matrix (Fin m) (Fin n) (ZMod q) =>
                    lwrPmfEx (lwrIidPMF φ) (fun e₃ =>
                      D_spare Z (Z *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₂)
                        A_sub (A_sub *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₃))))) := by
            intro e₁
            have hA3 : ∀ A₂ : Matrix (Fin g) (Fin n) (ZMod q),
                lwrUnifEx (fun A₃ : Matrix (Fin m) (Fin n) (ZMod q) =>
                  lwrPmfEx (lwrIidPMF φ) (fun e₂ => lwrPmfEx (lwrIidPMF φ) (fun e₃ =>
                    D_spare (-(A₂ * (lwrEliminate A₁).inverse))
                      (-(A₂ * (lwrEliminate A₁).inverse) *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₂)
                      (-(A₃ * (lwrEliminate A₁).inverse))
                      (-(A₃ * (lwrEliminate A₁).inverse) *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₃)))) =
                lwrPmfEx (lwrIidPMF φ) (fun e₂ =>
                  lwrUnifEx (fun A_sub : Matrix (Fin m) (Fin n) (ZMod q) =>
                    lwrPmfEx (lwrIidPMF φ) (fun e₃ =>
                      D_spare (-(A₂ * (lwrEliminate A₁).inverse))
                        (-(A₂ * (lwrEliminate A₁).inverse) *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₂)
                        A_sub (A_sub *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₃)))) := by
              intro A₂
              rw [lwrUnifEx_bijective _ (hsubMatBij A₁ hok)
                (fun A_sub => lwrPmfEx (lwrIidPMF φ) (fun e₂ => lwrPmfEx (lwrIidPMF φ) (fun e₃ =>
                  D_spare (-(A₂ * (lwrEliminate A₁).inverse))
                    (-(A₂ * (lwrEliminate A₁).inverse) *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₂)
                    A_sub (A_sub *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₃))))]
              exact lwrUnifEx_pmfEx_comm (lwrIidPMF φ) _
            simp_rw [hA3]
            exact lwrUnifEx_bijective _ (hsubMatBij (r := g) A₁ hok)
              (fun Z => lwrPmfEx (lwrIidPMF φ) (fun e₂ => lwrUnifEx (fun A_sub =>
                lwrPmfEx (lwrIidPMF φ) (fun e₃ =>
                  D_spare Z (Z *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₂)
                    A_sub (A_sub *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₃)))))
          simp_rw [hforE1]
          exact lwrPmfEx_iid_comp hφ1 (lwrEliminate_rows_injective A₁)
            (fun s_short => lwrUnifEx (fun Z => lwrPmfEx (lwrIidPMF φ) (fun e₂ =>
              lwrUnifEx (fun A_sub => lwrPmfEx (lwrIidPMF φ) (fun e₃ =>
                D_spare Z (Z *ᵥ s_short + e₂) A_sub (A_sub *ᵥ s_short + e₃))))))
        · simp only [ite_eq_right hok, zero_mul]
          have hz1 : ∀ (A₂ : Matrix (Fin g) (Fin n) (ZMod q)) (A₃ : Matrix (Fin m) (Fin n) (ZMod q)),
              lwrPmfEx (lwrIidPMF φ) (fun _ : Fin (g + n) → ZMod q =>
                lwrPmfEx (lwrIidPMF φ) (fun _ : Fin g → ZMod q =>
                  lwrPmfEx (lwrIidPMF φ) (fun _ : Fin m → ZMod q => (0 : ℝ)))) = 0 := by
            intro _ _; unfold lwrPmfEx; simp
          rw [show (fun A₂ : Matrix (Fin g) (Fin n) (ZMod q) =>
              lwrUnifEx (fun A₃ : Matrix (Fin m) (Fin n) (ZMod q) =>
                lwrPmfEx (lwrIidPMF φ) (fun _ : Fin (g + n) → ZMod q =>
                  lwrPmfEx (lwrIidPMF φ) (fun _ : Fin g → ZMod q =>
                    lwrPmfEx (lwrIidPMF φ) (fun _ : Fin m → ZMod q => (0 : ℝ)))))) =
              (fun _ => 0) from funext fun A₂ => by
                rw [show (fun A₃ : Matrix (Fin m) (Fin n) (ZMod q) => _) = (fun _ => (0 : ℝ)) from funext (hz1 A₂)]
                exact lwrUnifEx_const 0]
          exact lwrUnifEx_const 0
      simp_rw [hforA1]
      have hflip : (fun A₁ : Matrix (Fin (g + n)) (Fin n) (ZMod q) =>
          (if (lwrEliminate A₁).succeeded = true then (1 : ℝ) else 0) * Exp_Spare_Real) =
          (fun A₁ : Matrix (Fin (g + n)) (Fin n) (ZMod q) =>
            Exp_Spare_Real * (if (lwrEliminate A₁).succeeded = true then (1 : ℝ) else 0)) := by
        funext A₁; ring
      rw [hflip, lwrUnifEx_mul_left, lwrUnifEx_eliminate_succeeded, mul_comm]
    rw [show (fun s : Fin n → ZMod q =>
        lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * g)) (Fin n) (ZMod q) =>
          lwrPmfEx (lwrIidPMF φ) (fun e_tot => D_red A_tot (A_tot *ᵥ s + e_tot)))) =
        (fun _ : Fin n → ZMod q => lwrSpanProbability q n g * Exp_Spare_Real) from funext hforS]
    exact lwrUnifEx_const _
  -- **Step 4: Bound `|Exp_Spare_Real - (1 - νq ^ g) * Exp_LWR_Short_Real| ≤ ν_φ ^ n`**!
  have hνq0 : 0 ≤ νq := by
    dsimp only [νq]
    have hqRPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqPos
    have : (Nat.totient q : ℝ) / (q : ℝ) ≤ 1 :=
      (div_le_one hqRPos).mpr (by exact_mod_cast Nat.totient_le q)
    linarith
  have hνqHalf : νq ≤ 1 / 2 := nonUnit_le_half_of_isPrimePow hpp
  have hbetaPos : 0 < 1 - νq ^ g := by
    have : νq ^ g ≤ (1 / 2 : ℝ) ^ g := pow_le_pow_left₀ hνq0 hνqHalf g
    have : (1 / 2 : ℝ) ^ g ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ g ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hg
        _ = 1 / 2 := pow_one _
    linarith
  have hbetaLe1 : 1 - νq ^ g ≤ 1 := by linarith [pow_nonneg hνq0 g]
  have hSpareDiff : |Exp_Spare_Real - (1 - νq ^ g) * Exp_LWR_Short_Real| ≤ ν_φ ^ n := by
    -- Rewrite `Exp_LWR_Short_Real` via `lwrPmfEx_iid_snoc`
    have htarget : Exp_LWR_Short_Real =
        lwrPmfEx (lwrIidPMF φ) (fun s : Fin n → ZMod q =>
          lwrPmfEx φ (fun t : ZMod q =>
            lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
              lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
                D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s t + e') i)))))) :=
      lwrPmfEx_iid_snoc φ _
    rw [htarget]
    let g1 (s : Fin n → ZMod q) : ℝ :=
      lwrUnifEx (fun Z : Matrix (Fin g) (Fin n) (ZMod q) =>
        lwrPmfEx (lwrIidPMF φ) (fun e₂ : Fin g → ZMod q =>
          lwrUnifEx (fun A_sub : Matrix (Fin m) (Fin n) (ZMod q) =>
            lwrPmfEx (lwrIidPMF φ) (fun e₃ : Fin m → ZMod q =>
              D_spare Z (Z *ᵥ s + e₂) A_sub (A_sub *ᵥ s + e₃)))))
    let g2 (s : Fin n → ZMod q) : ℝ :=
      (1 - νq ^ g) * lwrPmfEx φ (fun t : ZMod q =>
        lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
          lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
            D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s t + e') i)))))
    have hDspare01 : ∀ Z h A b, 0 ≤ D_spare Z h A b ∧ D_spare Z h A b ≤ 1 := by
      intro Z h A b; dsimp only [D_spare]; split_ifs
      · exact ⟨lwrUnifEx_nonneg fun w => hD0 _ w, lwrUnifEx_le_const fun w => hD1 _ w⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hg1_01 : ∀ s, 0 ≤ g1 s ∧ g1 s ≤ 1 := by
      intro s
      refine ⟨lwrUnifEx_nonneg fun Z => Finset.sum_nonneg fun e₂ _ =>
          mul_nonneg (lwrIidPMF_nonneg hφ0 e₂) (lwrUnifEx_nonneg fun A_sub =>
            Finset.sum_nonneg fun e₃ _ => mul_nonneg (lwrIidPMF_nonneg hφ0 e₃) (hDspare01 _ _ _ _).1), ?_⟩
      refine lwrUnifEx_le_const fun Z => ?_
      calc lwrPmfEx (lwrIidPMF φ) (fun e₂ => lwrUnifEx (fun A_sub => lwrPmfEx (lwrIidPMF φ) (fun e₃ => D_spare Z _ A_sub _)))
          ≤ ∑ e₂ : Fin g → ZMod q, lwrIidPMF φ e₂ * 1 := by
            refine Finset.sum_le_sum fun e₂ _ => mul_le_mul_of_nonneg_left ?_ (lwrIidPMF_nonneg hφ0 e₂)
            refine lwrUnifEx_le_const fun A_sub => ?_
            calc lwrPmfEx (lwrIidPMF φ) (fun e₃ => D_spare Z _ A_sub _)
                ≤ ∑ e₃ : Fin m → ZMod q, lwrIidPMF φ e₃ * 1 :=
                  Finset.sum_le_sum fun e₃ _ => mul_le_mul_of_nonneg_left (hDspare01 _ _ _ _).2 (lwrIidPMF_nonneg hφ0 e₃)
              _ = 1 := by simp_rw [mul_one]; exact lwrIidPMF_sum_eq_one hφ1
        _ = 1 := by simp_rw [mul_one]; exact lwrIidPMF_sum_eq_one hφ1
    have hg2_01 : ∀ s, 0 ≤ g2 s ∧ g2 s ≤ 1 := by
      intro s
      have hinner01 : ∀ t : ZMod q,
          0 ≤ lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
            lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q => D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s t + e') i)))) ∧
          lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
            lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q => D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s t + e') i)))) ≤ 1 := by
        intro t
        refine ⟨lwrUnifEx_nonneg fun A' => Finset.sum_nonneg fun e' _ =>
            mul_nonneg (lwrIidPMF_nonneg hψ0 e') (hD0 _ _), ?_⟩
        refine lwrUnifEx_le_const fun A' => ?_
        calc lwrPmfEx (lwrIidPMF ψ) (fun e' => D A' _)
            ≤ ∑ e' : Fin m → ZMod q, lwrIidPMF ψ e' * 1 :=
              Finset.sum_le_sum fun e' _ => mul_le_mul_of_nonneg_left (hD1 _ _) (lwrIidPMF_nonneg hψ0 e')
          _ = 1 := by simp_rw [mul_one]; exact lwrIidPMF_sum_eq_one hψ1
      have hpmf0 : 0 ≤ lwrPmfEx φ (fun t => lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
          lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
            D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s t + e') i))))) :=
        Finset.sum_nonneg fun t _ => mul_nonneg (hφ0 t) (hinner01 t).1
      have hpmf1 : lwrPmfEx φ (fun t => lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
          lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
            D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s t + e') i))))) ≤ 1 := by
        calc _ ≤ ∑ t : ZMod q, φ t * 1 :=
              Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hinner01 t).2 (hφ0 t)
          _ = 1 := by simp [hφ1]
      exact ⟨mul_nonneg hbetaPos.le hpmf0, by nlinarith⟩
    have hdiffEq : Exp_Spare_Real - (1 - νq ^ g) *
        lwrPmfEx (lwrIidPMF φ) (fun s : Fin n → ZMod q => lwrPmfEx φ (fun t : ZMod q =>
          lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
            lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
              D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s t + e') i)))))) =
        ∑ s : Fin n → ZMod q, lwrIidPMF φ s * (g1 s - g2 s) := by
      have h1 : Exp_Spare_Real = ∑ s : Fin n → ZMod q, lwrIidPMF φ s * g1 s := rfl
      have h2 : (1 - νq ^ g) * lwrPmfEx (lwrIidPMF φ) (fun s : Fin n → ZMod q => lwrPmfEx φ (fun t : ZMod q =>
          lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
            lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
              D A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s t + e') i)))))) =
          ∑ s : Fin n → ZMod q, lwrIidPMF φ s * g2 s := by
        unfold lwrPmfEx
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp only [g2, lwrPmfEx]; ring
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hdiffEq]
    calc |∑ s : Fin n → ZMod q, lwrIidPMF φ s * (g1 s - g2 s)|
        ≤ ∑ s : Fin n → ZMod q, |lwrIidPMF φ s * (g1 s - g2 s)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : Fin n → ZMod q, lwrIidPMF φ s * |g1 s - g2 s| := by
          refine Finset.sum_congr rfl fun s _ => by rw [abs_mul, abs_of_nonneg (lwrIidPMF_nonneg hφ0 s)]
      _ ≤ ∑ s : Fin n → ZMod q, lwrIidPMF φ s * (if ¬ ∃ j : Fin n, IsUnit (s j) then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (lwrIidPMF_nonneg hφ0 s)
          by_cases hs : ∃ j : Fin n, IsUnit (s j)
          · have hg12 : g1 s = g2 s := hSpareRealGood s hs
            rw [ite_eq_right (not_not.mpr hs), hg12, sub_self, abs_zero]
          · rw [ite_eq_left hs]
            obtain ⟨h0a, h1a⟩ := hg1_01 s
            obtain ⟨h0b, h1b⟩ := hg2_01 s
            exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ = ν_φ ^ n := lwrPmfEx_iid_not_hasUnit φ
  -- **Step 5: Combine via triangle inequality and prime-power lower bounds**
  set α : ℝ := lwrSpanProbability q n g
  set β : ℝ := 1 - νq ^ g
  set γ : ℝ := 1 - (1 / 2 : ℝ) ^ g
  have hγPos : 0 < γ := by
    have : (1 / 2 : ℝ) ^ g ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ g ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hg
        _ = 1 / 2 := pow_one _
    dsimp only [γ]; linarith
  have hγLeα : γ ≤ α := one_sub_two_pow_le_lwrSpanProbability hpp
  have hγLeβ : γ ≤ β := by
    dsimp only [γ, β]
    linarith [pow_le_pow_left₀ hνq0 hνqHalf g]
  have hαPos : 0 < α := lt_of_lt_of_le hγPos hγLeα
  have hαLe1 : α ≤ 1 := by
    have hgen : ∀ r : ℕ, ∏ i ∈ Finset.range r, (1 - νq ^ (g + i + 1)) ≤ 1 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.prod_range_succ]
        have hterm0 : 0 ≤ 1 - νq ^ (g + r + 1) := by linarith [pow_le_one₀ hνq0 (by linarith : νq ≤ 1) (n := g + r + 1)]
        have hterm1 : 1 - νq ^ (g + r + 1) ≤ 1 := by linarith [pow_nonneg hνq0 (g + r + 1)]
        have hprod0 : 0 ≤ ∏ i ∈ Finset.range r, (1 - νq ^ (g + i + 1)) :=
          Finset.prod_nonneg fun i _ => by linarith [pow_le_one₀ hνq0 (by linarith : νq ≤ 1) (n := g + i + 1)]
        nlinarith
    exact hgen n
  have htri : α * β * |Exp_LWR_Short_Real - Exp_LWR_Short_Unif| ≤
      |Exp_LWE_Real - Exp_LWE_Unif| + α * ν_φ ^ n := by
    have hmul : α * β * |Exp_LWR_Short_Real - Exp_LWR_Short_Unif| =
        |α * (β * Exp_LWR_Short_Real) - α * (β * Exp_LWR_Short_Unif)| := by
      rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos hαPos, abs_of_pos hbetaPos, mul_assoc]
    rw [hmul, ← hLweUnifEq]
    have h1 : |α * (β * Exp_LWR_Short_Real) - Exp_LWE_Unif| ≤
        |α * (β * Exp_LWR_Short_Real) - Exp_LWE_Real| + |Exp_LWE_Real - Exp_LWE_Unif| :=
      abs_sub_le _ _ _
    have h2 : |α * (β * Exp_LWR_Short_Real) - Exp_LWE_Real| ≤ α * ν_φ ^ n := by
      rw [hLweRealEq, ← mul_sub, abs_mul, abs_of_pos hαPos, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hSpareDiff hαPos.le
    linarith
  have hdiv : |Exp_LWR_Short_Real - Exp_LWR_Short_Unif| ≤
      (|Exp_LWE_Real - Exp_LWE_Unif| + ν_φ ^ n) / γ ^ 2 := by
    have hγ2Le : γ ^ 2 ≤ α * β := by nlinarith
    have hαNuLe : α * ν_φ ^ n ≤ ν_φ ^ n := by
      have hνφ0 : 0 ≤ ν_φ := Finset.sum_nonneg fun x _ =>
        mul_nonneg (hφ0 x) (by split_ifs <;> norm_num)
      exact mul_le_of_le_one_left (pow_nonneg hνφ0 n) hαLe1
    have hcomb : γ ^ 2 * |Exp_LWR_Short_Real - Exp_LWR_Short_Unif| ≤
        |Exp_LWE_Real - Exp_LWE_Unif| + ν_φ ^ n := by
      have hle := mul_le_mul_of_nonneg_right hγ2Le (abs_nonneg (Exp_LWR_Short_Real - Exp_LWR_Short_Unif))
      linarith
    exact (le_div_iff₀' (sq_pos_of_pos hγPos)).mpr hcomb
  exact ⟨hDredBounds, hdiv⟩

/-- **Complete Assumption-Free Finite-PMF Theorem 5.2 Security Transfer (General `lwr.xs`)
(`reduceLWR_shortSecret_general_pmf_transfer_closed`)**:
Composes `lwr_short_secret_pmf_game_hybrid_reduction` with `reduceLWR_shortSecret_general_stat_bound`,
`reduceLWR_shortSecret_general_stat_bound_div`, and `translateSecurityBits_closed_linear`
(eliminating `hThm52` and `hLeOne`)! -/
theorem reduceLWR_shortSecret_general_pmf_transfer_closed
    {lwr : LWRParams} {m g prec : ℕ} {lweTargetBits : ℚ}
    [NeZero ((lwr.q / lwr.p) * lwr.p)] [NeZero lwr.p]
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hk2 : 2 ≤ lwr.q / lwr.p)
    (hpp : LWR.isPrimePower lwr.q = true)
    (hn2 : 2 ≤ lwr.n) (hg1 : 1 ≤ g)
    (hmatch : lwr.shortSecretMatchesError prec = true)
    (hnuXiPos : (0 : ℚ) < LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs)
    (hnuXiLt1 : LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs < 1)
    (ψ : ZMod ((lwr.q / lwr.p) * lwr.p) → ℝ)
    (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : ZMod ((lwr.q / lwr.p) * lwr.p), ψ e' = 1)
    (hnuPhi :
      (∑ x : ZMod ((lwr.q / lwr.p) * lwr.p),
        lwrConvolvedErrorPMF lwr.offset ψ x * if ¬ IsUnit x then (1 : ℝ) else 0) ≤
      (LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs : ℝ))
    (D : Matrix (Fin m) (Fin ((lwr.n - 1) + 1)) (ZMod ((lwr.q / lwr.p) * lwr.p)) →
      (Fin m → ZMod lwr.p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let n := lwr.n - 1
    let k := lwr.q / lwr.p
    let q := k * lwr.p
    let φ := lwrConvolvedErrorPMF lwr.offset ψ
    let split := lwrShortSecretRowEquiv m n g
    let D_red (A_tot : Matrix (Fin (m + n + 2 * g)) (Fin n) (ZMod q))
        (b_tot : Fin (m + n + 2 * g) → ZMod q) : ℝ :=
      let A₁ : Matrix (Fin (g + n)) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inl i)) j
      let b₁ : Fin (g + n) → ZMod q := fun i => b_tot (split (Sum.inl i))
      let A₂ : Matrix (Fin g) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inr (Sum.inl i))) j
      let b₂ : Fin g → ZMod q := fun i => b_tot (split (Sum.inr (Sum.inl i)))
      let A₃ : Matrix (Fin m) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inr (Sum.inr i))) j
      let b₃ : Fin m → ZMod q := fun i => b_tot (split (Sum.inr (Sum.inr i)))
      let E := lwrEliminate A₁
      if E.succeeded = true then
        let B := E.inverse
        let b₁' := b₁ ∘ E.rows
        let Z := -(A₂ * B)
        let h := Z *ᵥ b₁' + b₂
        let A_sub := -(A₃ * B)
        let b_sub := A_sub *ᵥ b₁' + b₃
        let j₀ : Fin g := (lwrPivotOrder (N := g - 1) (h ∘ finCongr (by omega)) 0).cast (by omega)
        if IsUnit (h j₀) then
          lwrUnifEx (fun w : Fin m → ZMod lwr.p =>
            D (rowRepairMatrixUnit A_sub ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b_sub) (Z j₀) (h j₀)) w)
        else 0
      else 0
    let Exp_LWR_Short_Real : ℝ :=
      lwrPmfEx (lwrIidPMF φ) (fun s' : Fin (n + 1) → ZMod q =>
        lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
          lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
            D A' (fun i => roundToZMod q lwr.p lwr.offset ((A' *ᵥ s' + e') i)))))
    let Exp_LWR_Short_Unif : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
        lwrUnifEx (fun w : Fin m → ZMod lwr.p => D A' w))
    let Exp_LWE_Real : ℝ :=
      lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * g)) (Fin n) (ZMod q) =>
        lwrUnifEx (fun s : Fin n → ZMod q =>
          lwrPmfEx (lwrIidPMF φ) (fun e_tot : Fin (m + n + 2 * g) → ZMod q =>
            D_red A_tot (A_tot *ᵥ s + e_tot))))
    let Exp_LWE_Unif : ℝ :=
      lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * g)) (Fin n) (ZMod q) =>
        lwrUnifEx (fun b_tot : Fin (m + n + 2 * g) → ZMod q => D_red A_tot b_tot))
    (|Exp_LWE_Real - Exp_LWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Short_Real - Exp_LWR_Short_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits (LWR.reduceLWR lwr (.shortSecret g) prec)
        (Interval.point lweTargetBits) prec).lo : ℝ))) := by
  intro n k q φ split D_red Exp_LWR_Short_Real Exp_LWR_Short_Unif Exp_LWE_Real Exp_LWE_Unif hLwe
  have hpPos : 0 < lwr.p := by omega
  have hkPos : 0 < k := Nat.div_pos hpq hpPos
  have hqEq : q = lwr.q := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)
  have hppNat : IsPrimePow q := by rw [hqEq]; exact (isPrimePower_iff_isPrimePow lwr.q).mp hpp
  have hpmf := (lwr_short_secret_pmf_game_hybrid_reduction hkPos hpPos hppNat hg1 lwr.offset
    ψ hψ0 hψ1 D hD0 hD1).2
  rcases reduceLWR_shortSecret_general_stat_bound (prec := prec) hp2 hpq hdvd hk2 hpp hn2 hg1
      hmatch hnuXiPos hnuXiLt1 with
    ⟨_, hcg, hexp, _, _, hmult, _⟩
  have hstatDiv := reduceLWR_shortSecret_general_stat_bound_div (prec := prec) hp2 hpq hdvd hk2 hpp
      hn2 hg1 hmatch hnuXiPos hnuXiLt1
  have hpowEq : (1 - (1 / 2 : ℝ) ^ g) ^ 2 = (1 - (1 / ((2 : ℝ) ^ g))) ^ 2 := by
    rw [_root_.one_div_pow]
  have hdenPos : 0 < (1 - (1 / ((2 : ℝ) ^ g))) ^ 2 := by
    have h2 : (1 / ((2 : ℝ) ^ g)) ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ g := by exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hg1
      exact one_div_le_one_div_of_le (by norm_num) this
    nlinarith
  have hνφ0 : 0 ≤ ∑ x : ZMod q, φ x * if ¬ IsUnit x then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (lwrConvolvedErrorPMF_nonneg lwr.offset hψ0 x) (by split_ifs <;> norm_num)
  have hνφPow : (∑ x : ZMod q, φ x * if ¬ IsUnit x then (1 : ℝ) else 0) ^ n ≤
      ((LWR.shortSecretNonUnitUpper lwr.q lwr.n k lwr.xs : ℚ) : ℝ) ^ n :=
    pow_le_pow_left₀ hνφ0 hnuPhi n
  have hRed : |Exp_LWR_Short_Real - Exp_LWR_Short_Unif| ≤
      (2 : ℝ) ^ ((LWR.reduceLWR lwr (.shortSecret g) prec).multLossLog2.hi : ℝ) *
        |Exp_LWE_Real - Exp_LWE_Unif| +
      (2 : ℝ) ^ (-((LWR.reduceLWR lwr (.shortSecret g) prec).statFloorLo : ℝ)) := by
    rw [hpowEq, add_div] at hpmf
    have h1 : |Exp_LWE_Real - Exp_LWE_Unif| / (1 - 1 / (2 : ℝ) ^ g) ^ 2 ≤
        (2 : ℝ) ^ ((LWR.reduceLWR lwr (.shortSecret g) prec).multLossLog2.hi : ℝ) *
          |Exp_LWE_Real - Exp_LWE_Unif| := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right hmult (abs_nonneg _)
    have h2 : (∑ x : ZMod q, φ x * if ¬ IsUnit x then (1 : ℝ) else 0) ^ n /
        (1 - 1 / (2 : ℝ) ^ g) ^ 2 ≤
        (2 : ℝ) ^ (-((LWR.reduceLWR lwr (.shortSecret g) prec).statFloorLo : ℝ)) :=
      le_trans (div_le_div_of_nonneg_right hνφPow hdenPos.le) hstatDiv
    linarith
  have hReal01 : 0 ≤ Exp_LWR_Short_Real ∧ Exp_LWR_Short_Real ≤ 1 := by
    have hφ0 := lwrConvolvedErrorPMF_nonneg lwr.offset hψ0
    have hφ1 := lwrConvolvedErrorPMF_sum_eq_one hkPos lwr.offset hψ1
    refine ⟨Finset.sum_nonneg fun s' _ => mul_nonneg (lwrIidPMF_nonneg hφ0 s')
        (lwrUnifEx_nonneg fun A' => Finset.sum_nonneg fun e' _ => mul_nonneg (lwrIidPMF_nonneg hψ0 e') (hD0 _ _)), ?_⟩
    calc Exp_LWR_Short_Real ≤ ∑ s' : Fin (n + 1) → ZMod q, lwrIidPMF φ s' * 1 := by
          refine Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left ?_ (lwrIidPMF_nonneg hφ0 s')
          refine lwrUnifEx_le_const fun A' => ?_
          calc lwrPmfEx (lwrIidPMF ψ) (fun e' => D A' _)
              ≤ ∑ e' : Fin m → ZMod q, lwrIidPMF ψ e' * 1 :=
                Finset.sum_le_sum fun e' _ => mul_le_mul_of_nonneg_left (hD1 _ _) (lwrIidPMF_nonneg hψ0 e')
            _ = 1 := by simp_rw [mul_one]; exact lwrIidPMF_sum_eq_one hψ1
      _ = 1 := by simp_rw [mul_one]; exact lwrIidPMF_sum_eq_one hφ1
  have hUnif01 : 0 ≤ Exp_LWR_Short_Unif ∧ Exp_LWR_Short_Unif ≤ 1 :=
    ⟨lwrUnifEx_nonneg fun A' => lwrUnifEx_nonneg fun w => hD0 A' w,
     lwrUnifEx_le_const fun A' => lwrUnifEx_le_const fun w => hD1 A' w⟩
  have hLeOne : |Exp_LWR_Short_Real - Exp_LWR_Short_Unif| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hReal01.1, hUnif01.2], by linarith [hReal01.2, hUnif01.1]⟩
  exact translateSecurityBits_closed_linear (LWR.reduceLWR lwr (.shortSecret g) prec) lweTargetBits
    hcg hexp hLwe hRed hLeOne

/-- **Zero-Hypothesis Concrete Theorem 5.2 Short-Secret LWR PMF Transfer
(`reduceLWR_shortSecret_pmf_transfer_closed`)**:
For default `lwr.xs = none` and `2 ≤ lwr.q / lwr.p`, discharges `hnuPhi`, `hnuXiPos`, `hnuXiLt1`,
`hThm52`, and `hLeOne` AUTOMATICALLY via `shortSecretNonUnitUpper_none_sound`! -/
theorem reduceLWR_shortSecret_pmf_transfer_closed
    {lwr : LWRParams} {m g prec : ℕ} {lweTargetBits : ℚ}
    [NeZero ((lwr.q / lwr.p) * lwr.p)] [NeZero lwr.p]
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hk2 : 2 ≤ lwr.q / lwr.p)
    (hpp : LWR.isPrimePower lwr.q = true)
    (hn2 : 2 ≤ lwr.n) (hg1 : 1 ≤ g) (hxsNone : lwr.xs = none)
    (ψ : ZMod ((lwr.q / lwr.p) * lwr.p) → ℝ)
    (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : ZMod ((lwr.q / lwr.p) * lwr.p), ψ e' = 1)
    (D : Matrix (Fin m) (Fin ((lwr.n - 1) + 1)) (ZMod ((lwr.q / lwr.p) * lwr.p)) →
      (Fin m → ZMod lwr.p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let n := lwr.n - 1
    let k := lwr.q / lwr.p
    let q := k * lwr.p
    let φ := lwrConvolvedErrorPMF lwr.offset ψ
    let split := lwrShortSecretRowEquiv m n g
    let D_red (A_tot : Matrix (Fin (m + n + 2 * g)) (Fin n) (ZMod q))
        (b_tot : Fin (m + n + 2 * g) → ZMod q) : ℝ :=
      let A₁ : Matrix (Fin (g + n)) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inl i)) j
      let b₁ : Fin (g + n) → ZMod q := fun i => b_tot (split (Sum.inl i))
      let A₂ : Matrix (Fin g) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inr (Sum.inl i))) j
      let b₂ : Fin g → ZMod q := fun i => b_tot (split (Sum.inr (Sum.inl i)))
      let A₃ : Matrix (Fin m) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inr (Sum.inr i))) j
      let b₃ : Fin m → ZMod q := fun i => b_tot (split (Sum.inr (Sum.inr i)))
      let E := lwrEliminate A₁
      if E.succeeded = true then
        let B := E.inverse
        let b₁' := b₁ ∘ E.rows
        let Z := -(A₂ * B)
        let h := Z *ᵥ b₁' + b₂
        let A_sub := -(A₃ * B)
        let b_sub := A_sub *ᵥ b₁' + b₃
        let j₀ : Fin g := (lwrPivotOrder (N := g - 1) (h ∘ finCongr (by omega)) 0).cast (by omega)
        if IsUnit (h j₀) then
          lwrUnifEx (fun w : Fin m → ZMod lwr.p =>
            D (rowRepairMatrixUnit A_sub ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b_sub) (Z j₀) (h j₀)) w)
        else 0
      else 0
    let Exp_LWR_Short_Real : ℝ :=
      lwrPmfEx (lwrIidPMF φ) (fun s' : Fin (n + 1) → ZMod q =>
        lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
          lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
            D A' (fun i => roundToZMod q lwr.p lwr.offset ((A' *ᵥ s' + e') i)))))
    let Exp_LWR_Short_Unif : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
        lwrUnifEx (fun w : Fin m → ZMod lwr.p => D A' w))
    let Exp_LWE_Real : ℝ :=
      lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * g)) (Fin n) (ZMod q) =>
        lwrUnifEx (fun s : Fin n → ZMod q =>
          lwrPmfEx (lwrIidPMF φ) (fun e_tot : Fin (m + n + 2 * g) → ZMod q =>
            D_red A_tot (A_tot *ᵥ s + e_tot))))
    let Exp_LWE_Unif : ℝ :=
      lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * g)) (Fin n) (ZMod q) =>
        lwrUnifEx (fun b_tot : Fin (m + n + 2 * g) → ZMod q => D_red A_tot b_tot))
    (|Exp_LWE_Real - Exp_LWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Short_Real - Exp_LWR_Short_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits (LWR.reduceLWR lwr (.shortSecret g) prec)
        (Interval.point lweTargetBits) prec).lo : ℝ))) := by
  intro n k q φ split D_red Exp_LWR_Short_Real Exp_LWR_Short_Unif Exp_LWE_Real Exp_LWE_Unif hLwe
  have hpPos : 0 < lwr.p := by omega
  have hq2 : 2 ≤ lwr.q := le_trans hp2 hpq
  have hr2 : 2 ≤ LWR.smallestPrimeFactor lwr.q := smallestPrimeFactor_ge_two hq2
  have hqEq : q = lwr.q := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)
  have hppNat : IsPrimePow q := by
    rw [hqEq]; exact (isPrimePower_iff_isPrimePow lwr.q).mp hpp
  have hnuEqHalf : LWR.shortSecretNonUnitUpper lwr.q lwr.n k lwr.xs = 1 / 2 := by
    have hk2' : 2 ≤ k := hk2
    unfold LWR.shortSecretNonUnitUpper
    rw [ite_eq_right (show ¬ LWR.smallestPrimeFactor lwr.q < 2 by omega), hxsNone]
    simp [hk2']
  have hnuXiPos : (0 : ℚ) < LWR.shortSecretNonUnitUpper lwr.q lwr.n k lwr.xs := by
    rw [hnuEqHalf]; norm_num
  have hnuXiLt1 : LWR.shortSecretNonUnitUpper lwr.q lwr.n k lwr.xs < 1 := by
    rw [hnuEqHalf]; norm_num
  have hnuPhi :
      (∑ x : ZMod q, φ x * if ¬ IsUnit x then (1 : ℝ) else 0) ≤
      (LWR.shortSecretNonUnitUpper lwr.q lwr.n k lwr.xs : ℝ) := by
    have h1 := lwrPmfEx_convolvedError lwr.offset ψ
      (fun x : ZMod q => if ¬ IsUnit x then (1 : ℝ) else 0)
    have h2 := shortSecretNonUnitUpper_none_sound (q := q) (n := lwr.n)
      (k := k) (p := lwr.p) rfl hppNat hk2 hpPos lwr.offset ψ hψ0 hψ1
    have h3 : LWR.shortSecretNonUnitUpper q lwr.n k none =
        LWR.shortSecretNonUnitUpper lwr.q lwr.n k lwr.xs := by
      rw [hqEq, hxsNone]
    rw [h3] at h2
    change lwrPmfEx φ (fun x => if ¬ IsUnit x then (1 : ℝ) else 0) ≤ _
    rw [h1]
    unfold lwrUnifEx lwrPmfEx
    simpa only [Fintype.card_fin] using h2
  have hmatch : lwr.shortSecretMatchesError prec = true := by
    simp [LWRParams.shortSecretMatchesError, hxsNone]
  exact reduceLWR_shortSecret_general_pmf_transfer_closed
    hp2 hpq hdvd hk2 hpp hn2 hg1 hmatch hnuXiPos hnuXiLt1 ψ hψ0 hψ1 hnuPhi D hD0 hD1 hLwe

/-- Real short-secret LWR transcript PMF on
`Ω = (Fin (n + 1) → ZMod (k * p)) × Matrix (Fin m) (Fin (n + 1)) (ZMod (k * p)) × (Fin m → ZMod p)`:
samples `s' ← φ^{n+1}`, `A' ← U`, `e' ← ψ^m`, and outputs `(s', A', round(A' s' + e'))`. -/
noncomputable def lwrShortSecretRealPMF {m n k p : ℕ} [NeZero (k * p)] [NeZero p]
    (o : ℤ) (ψ : ZMod (k * p) → ℝ)
    (x : (Fin (n + 1) → ZMod (k * p)) × Matrix (Fin m) (Fin (n + 1)) (ZMod (k * p)) × (Fin m → ZMod p)) : ℝ :=
  let q := k * p
  let φ := lwrConvolvedErrorPMF o ψ
  lwrIidPMF φ x.1 * (1 / (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ)) *
    lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
      if (fun i => roundToZMod q p o ((x.2.1 *ᵥ x.1 + e') i)) = x.2.2 then (1 : ℝ) else 0)

/-- Inner indicator of the Theorem 5.2 normal-form + spare-sample + row-repair simulator on a
single LWE sample `(A_tot, s, e_tot)`. -/
noncomputable def lwrShortSecretSimStep {m n k p g : ℕ} [NeZero (k * p)] [NeZero p]
    (hg : 1 ≤ g)
    (A_tot : Matrix (Fin (m + n + 2 * g)) (Fin n) (ZMod (k * p)))
    (s : Fin n → ZMod (k * p))
    (e_tot : Fin (m + n + 2 * g) → ZMod (k * p))
    (x : (Fin (n + 1) → ZMod (k * p)) × Matrix (Fin m) (Fin (n + 1)) (ZMod (k * p)) × (Fin m → ZMod p)) : ℝ :=
  let q := k * p
  let split := lwrShortSecretRowEquiv m n g
  let A₁ : Matrix (Fin (g + n)) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inl i)) j
  let b_tot := A_tot *ᵥ s + e_tot
  let b₁ : Fin (g + n) → ZMod q := fun i => b_tot (split (Sum.inl i))
  let A₂ : Matrix (Fin g) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inr (Sum.inl i))) j
  let b₂ : Fin g → ZMod q := fun i => b_tot (split (Sum.inr (Sum.inl i)))
  let A₃ : Matrix (Fin m) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inr (Sum.inr i))) j
  let b₃ : Fin m → ZMod q := fun i => b_tot (split (Sum.inr (Sum.inr i)))
  let el := lwrEliminate A₁
  if el.succeeded = true then
    let B := el.inverse
    let b₁' := b₁ ∘ el.rows
    let Z := -(A₂ * B)
    let h := Z *ᵥ b₁' + b₂
    let A_sub := -(A₃ * B)
    let b_sub := A_sub *ᵥ b₁' + b₃
    let j₀ : Fin g := (lwrPivotOrder (N := g - 1) (h ∘ finCongr (by omega)) 0).cast (by omega)
    if IsUnit (h j₀) then
      let s' : Fin (n + 1) → ZMod q :=
        Fin.snoc (fun i => e_tot (split (Sum.inl (el.rows i))))
                 (e_tot (split (Sum.inr (Sum.inl j₀))))
      lwrUnifEx (fun w : Fin m → ZMod p =>
        if (s', rowRepairMatrixUnit A_sub
              ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b_sub) (Z j₀) (h j₀), w) = x
        then (1 : ℝ) else 0)
    else 0
  else 0

/-- Simulated short-secret LWR transcript sub-probability PMF produced by the Theorem 5.2
normal-form + spare-sample + row-repair reduction from LWE samples `(A_tot, A_tot *ᵥ s + e_tot)`. -/
noncomputable def lwrShortSecretSimPMF {m n k p g : ℕ} [NeZero (k * p)] [NeZero p]
    (hg : 1 ≤ g) (o : ℤ) (ψ : ZMod (k * p) → ℝ)
    (x : (Fin (n + 1) → ZMod (k * p)) × Matrix (Fin m) (Fin (n + 1)) (ZMod (k * p)) × (Fin m → ZMod p)) : ℝ :=
  let q := k * p
  let φ := lwrConvolvedErrorPMF o ψ
  lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * g)) (Fin n) (ZMod q) =>
    lwrUnifEx (fun s : Fin n → ZMod q =>
      lwrPmfEx (lwrIidPMF φ) (fun e_tot : Fin (m + n + 2 * g) → ZMod q =>
        lwrShortSecretSimStep hg A_tot s e_tot x)))

/-- **Exact Good-Subspace Pointwise Density Identity for Theorem 5.2 Short-Secret LWR**:
On the good subspace `G = {x = (s', A', w) | ∃ j : Fin n, IsUnit (s' (Fin.castSucc j))}`,
the simulated transcript distribution `lwrShortSecretSimPMF` produced by the Theorem 5.2
normal-form + spare-sample + row-repair reduction (succeeding on `E.succeeded ∧ IsUnit (h j₀)`)
satisfies `Q_sim x = lwrSpanProbability (k * p) n g * (1 - ν_q ^ g) * P_LWR x` IDENTICALLY!
Moreover, `P_LWR` is a probability distribution with bad-subspace mass
`∑ x ∈ Finset.univ \ G, P_LWR x = ν_φ ^ n`, and the simulation abort probability is
`1 - α * β ≤ 1 - (1 - (1 / 2) ^ g) ^ 2`! -/
private theorem lwr_short_secret_sim_pmf_eq_on_good
    {m n k p g : ℕ} [NeZero (k * p)] [NeZero p]
    [DecidablePred (IsUnit : ZMod (k * p) → Prop)]
    (hk : 0 < k) (hp : 0 < p) (hpp : IsPrimePow (k * p)) (hg : 1 ≤ g) (o : ℤ)
    (ψ : ZMod (k * p) → ℝ)
    (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : ZMod (k * p), ψ e' = 1) :
    let q := k * p
    let φ := lwrConvolvedErrorPMF o ψ
    let νq : ℝ := 1 - (Nat.totient q : ℝ) / (q : ℝ)
    let ν_φ : ℝ := ∑ x : ZMod q, φ x * if ¬ IsUnit x then (1 : ℝ) else 0
    let Ω := (Fin (n + 1) → ZMod q) × Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin m → ZMod p)
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin n, IsUnit (x.1 (Fin.castSucc j)))
    let P_LWR : Ω → ℝ := lwrShortSecretRealPMF o ψ
    let Q_sim : Ω → ℝ := lwrShortSecretSimPMF hg o ψ
    (∀ x : Ω, 0 ≤ P_LWR x) ∧
    (∀ x : Ω, 0 ≤ Q_sim x) ∧
    (∑ x : Ω, P_LWR x = 1) ∧
    (∑ x ∈ Finset.univ \ G, P_LWR x = ν_φ ^ n) ∧
    ((1 - (1 / 2 : ℝ) ^ g) ^ 2 ≤ lwrSpanProbability q n g * (1 - νq ^ g)) ∧
    (∀ x ∈ G, Q_sim x = lwrSpanProbability q n g * (1 - νq ^ g) * P_LWR x) := by
  intro q φ νq ν_φ Ω G P_LWR Q_sim
  have hφ0 : ∀ x, 0 ≤ φ x := lwrConvolvedErrorPMF_nonneg o hψ0
  have hφ1 : ∑ x : ZMod q, φ x = 1 := lwrConvolvedErrorPMF_sum_eq_one hk o hψ1
  have hqPos : 0 < q := Nat.mul_pos hk hp
  have hP0 : ∀ x : Ω, 0 ≤ P_LWR x := fun x =>
    mul_nonneg (mul_nonneg (lwrIidPMF_nonneg hφ0 x.1) (by positivity))
      (Finset.sum_nonneg fun e' _ => mul_nonneg (lwrIidPMF_nonneg hψ0 e') (by dsimp only; split_ifs <;> norm_num))
  have hQ0 : ∀ x : Ω, 0 ≤ Q_sim x := fun x =>
    lwrUnifEx_nonneg fun A_tot => lwrUnifEx_nonneg fun s =>
      Finset.sum_nonneg fun e_tot _ => mul_nonneg (lwrIidPMF_nonneg hφ0 e_tot) (by
        unfold lwrShortSecretSimStep
        dsimp only
        split_ifs
        · exact lwrUnifEx_nonneg fun _ => by split_ifs <;> norm_num
        · exact le_rfl
        · exact le_rfl)
  -- Marginal of `P_LWR` over `(A', w)` for fixed `s'` equals `lwrIidPMF φ s'`!
  have hPmarg : ∀ s' : Fin (n + 1) → ZMod q,
      ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ w : Fin m → ZMod p, P_LWR (s', A', w) =
        lwrIidPMF φ s' := by
    intro s'
    have hinner : ∀ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q),
        ∑ w : Fin m → ZMod p, P_LWR (s', A', w) =
          lwrIidPMF φ s' * (1 / (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ)) := by
      intro A'
      dsimp only [P_LWR, lwrShortSecretRealPMF]
      rw [← Finset.mul_sum]
      have hsumW : ∑ w : Fin m → ZMod p,
          lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
            if (fun i => roundToZMod q p o ((A' *ᵥ s' + e') i)) = w then (1 : ℝ) else 0) = 1 := by
        unfold lwrPmfEx
        rw [Finset.sum_comm]
        have heach : ∀ e' : Fin m → ZMod q,
            ∑ w : Fin m → ZMod p,
              lwrIidPMF ψ e' * (if (fun i => roundToZMod q p o ((A' *ᵥ s' + e') i)) = w then (1 : ℝ) else 0) =
            lwrIidPMF ψ e' := by
          intro e'
          rw [← Finset.mul_sum, Finset.sum_eq_single (fun i => roundToZMod q p o ((A' *ᵥ s' + e') i))]
          · rw [ite_eq_left rfl, mul_one]
          · intro w _ hwNe
            rw [ite_eq_right hwNe.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [heach]
        exact lwrIidPMF_sum_eq_one hψ1
      rw [hsumW, mul_one]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcardPos : (0 : ℝ) < (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Matrix (Fin m) (Fin (n + 1)) (ZMod q))
    field_simp [hcardPos.ne']
  have hPsum1 : ∑ x : Ω, P_LWR x = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ s' : Fin (n + 1) → ZMod q,
        ∑ p' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin m → ZMod p), P_LWR (s', p') =
          lwrIidPMF φ s' := by
      intro s'; rw [Fintype.sum_prod_type]; exact hPmarg s'
    simp_rw [h1]
    exact lwrIidPMF_sum_eq_one hφ1
  have hBadMass : ∑ x ∈ Finset.univ \ G, P_LWR x = ν_φ ^ n := by
    have hfilt : ∑ x ∈ Finset.univ \ G, P_LWR x =
        ∑ x : Ω, P_LWR x * (if ¬ ∃ j : Fin n, IsUnit (x.1 (Fin.castSucc j)) then (1 : ℝ) else 0) := by
      have hset : Finset.univ \ G =
          Finset.univ.filter (fun x : Ω => ¬ ∃ j : Fin n, IsUnit (x.1 (Fin.castSucc j))) := by
        ext x; simp [G]
      rw [hset, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hfilt, Fintype.sum_prod_type]
    have h1 : ∀ s' : Fin (n + 1) → ZMod q,
        ∑ p' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin m → ZMod p),
          P_LWR (s', p') * (if ¬ ∃ j : Fin n, IsUnit (s' (Fin.castSucc j)) then (1 : ℝ) else 0) =
        lwrIidPMF φ s' * (if ¬ ∃ j : Fin n, IsUnit (s' (Fin.castSucc j)) then (1 : ℝ) else 0) := by
      intro s'
      rw [← Finset.sum_mul, Fintype.sum_prod_type, hPmarg s']
    simp_rw [h1]
    change lwrPmfEx (lwrIidPMF φ) (fun s' : Fin (n + 1) → ZMod q =>
      if ¬ ∃ j : Fin n, IsUnit (s' (Fin.castSucc j)) then (1 : ℝ) else 0) = ν_φ ^ n
    rw [lwrPmfEx_iid_snoc]
    have hinner : ∀ s : Fin n → ZMod q,
        lwrPmfEx φ (fun t : ZMod q =>
          if ¬ ∃ j : Fin n, IsUnit ((Fin.snoc s t : Fin (n + 1) → ZMod q) (Fin.castSucc j)) then (1 : ℝ) else 0) =
        if ¬ ∃ j : Fin n, IsUnit (s j) then (1 : ℝ) else 0 := by
      intro s
      have hsnoc : ∀ t : ZMod q,
          (if ¬ ∃ j : Fin n, IsUnit ((Fin.snoc s t : Fin (n + 1) → ZMod q) (Fin.castSucc j)) then (1 : ℝ) else 0) =
          if ¬ ∃ j : Fin n, IsUnit (s j) then (1 : ℝ) else 0 := by
        intro t
        have hpt : ∀ j : Fin n, (Fin.snoc s t : Fin (n + 1) → ZMod q) (Fin.castSucc j) = s j :=
          fun j => by simp
        simp only [hpt]
      have hsnocFun : (fun t : ZMod q =>
          if ¬ ∃ j : Fin n, IsUnit ((Fin.snoc s t : Fin (n + 1) → ZMod q) (Fin.castSucc j)) then (1 : ℝ) else 0) =
          (fun _ : ZMod q => if ¬ ∃ j : Fin n, IsUnit (s j) then (1 : ℝ) else 0) :=
        funext hsnoc
      rw [hsnocFun]
      unfold lwrPmfEx
      rw [← Finset.sum_mul, hφ1, one_mul]
    have hinnerFun : (fun s : Fin n → ZMod q =>
        lwrPmfEx φ (fun t : ZMod q =>
          if ¬ ∃ j : Fin n, IsUnit ((Fin.snoc s t : Fin (n + 1) → ZMod q) (Fin.castSucc j)) then (1 : ℝ) else 0)) =
        (fun s : Fin n → ZMod q => if ¬ ∃ j : Fin n, IsUnit (s j) then (1 : ℝ) else 0) :=
      funext hinner
    rw [hinnerFun]
    convert lwrPmfEx_iid_not_hasUnit φ
  -- Lower bound `(1 - (1/2)^g)^2 ≤ α * β`
  have hνq0 : 0 ≤ νq := by
    dsimp only [νq]
    have hqRPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqPos
    have : (Nat.totient q : ℝ) / (q : ℝ) ≤ 1 :=
      (div_le_one hqRPos).mpr (by exact_mod_cast Nat.totient_le q)
    linarith
  have hνqHalf : νq ≤ 1 / 2 := nonUnit_le_half_of_isPrimePow hpp
  have hγPos : 0 < 1 - (1 / 2 : ℝ) ^ g := by
    have : (1 / 2 : ℝ) ^ g ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ g ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hg
        _ = 1 / 2 := pow_one _
    linarith
  have hγLeα : 1 - (1 / 2 : ℝ) ^ g ≤ lwrSpanProbability q n g :=
    one_sub_two_pow_le_lwrSpanProbability hpp
  have hγLeβ : 1 - (1 / 2 : ℝ) ^ g ≤ 1 - νq ^ g := by
    linarith [pow_le_pow_left₀ hνq0 hνqHalf g]
  have hαβGe : (1 - (1 / 2 : ℝ) ^ g) ^ 2 ≤ lwrSpanProbability q n g * (1 - νq ^ g) := by
    nlinarith
  refine ⟨hP0, hQ0, hPsum1, hBadMass, hαβGe, ?_⟩
  -- **Exact pointwise identity `Q_sim x = α * β * P_LWR x` for every `x ∈ G`**!
  intro x hxG
  rcases x with ⟨s'₀, A'₀, w₀⟩
  have hs'₀Unit : ∃ j : Fin n, IsUnit (s'₀ (Fin.castSucc j)) := (Finset.mem_filter.mp hxG).2
  set s₀ : Fin n → ZMod q := Fin.init s'₀
  set t₀ : ZMod q := s'₀ (Fin.last n)
  have hs₀Unit : ∃ j : Fin n, IsUnit (s₀ j) := hs'₀Unit
  have hs₀Snoc : Fin.snoc s₀ t₀ = s'₀ := Fin.snoc_init_self s'₀
  let split := lwrShortSecretRowEquiv m n g
  let pickIdx (h : Fin g → ZMod q) : Fin g :=
    (lwrPivotOrder (N := g - 1) (h ∘ finCongr (by omega)) 0).cast (by omega)
  have hpickUnit : ∀ h : Fin g → ZMod q, IsUnit (h (pickIdx h)) ↔ ∃ j : Fin g, IsUnit (h j) := by
    intro h
    have h1 := isUnit_lwrPivotOrder (N := g - 1) (h ∘ finCongr (by omega))
    have hcastEq : h (pickIdx h) = (h ∘ finCongr (by omega)) (lwrPivotOrder (N := g - 1) (h ∘ finCongr (by omega)) 0) := by
      dsimp only [pickIdx, Function.comp_apply, finCongr]; congr 1
    rw [hcastEq, h1]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j.cast (by omega), hj⟩
    · rintro ⟨j, hj⟩; exact ⟨j.cast (by omega), by simpa [finCongr] using hj⟩
  let D₀ (A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) (w : Fin m → ZMod p) : ℝ :=
    if (A', w) = (A'₀, w₀) then (1 : ℝ) else 0
  have hindFactor : ∀ (s_short : Fin n → ZMod q) (t : ZMod q)
      (A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) (w : Fin m → ZMod p),
      (if (Fin.snoc s_short t, A', w) = (s'₀, A'₀, w₀) then (1 : ℝ) else 0) =
      (if s_short = s₀ then (1 : ℝ) else 0) * (if t = t₀ then (1 : ℝ) else 0) * D₀ A' w := by
    intro s_short t A' w
    dsimp only [D₀]
    by_cases hsEq : s_short = s₀
    · subst hsEq
      by_cases htEq : t = t₀
      · subst htEq
        rw [hs₀Snoc]
        by_cases hAw : (A', w) = (A'₀, w₀)
        · rcases Prod.mk.inj hAw with ⟨rfl, rfl⟩; simp
        · have hne : (s'₀, A', w) ≠ (s'₀, A'₀, w₀) := fun h =>
            hAw (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
          simp [hAw, hne]
      · have hne : (Fin.snoc s₀ t, A', w) ≠ (s'₀, A'₀, w₀) := by
          intro h
          have h1 : Fin.snoc s₀ t = s'₀ := (Prod.mk.inj h).1
          have h2 : t = t₀ := by
            have := congrFun h1 (Fin.last n)
            simpa [t₀] using this
          exact htEq h2
        simp [htEq, hne]
    · have hne : (Fin.snoc s_short t, A', w) ≠ (s'₀, A'₀, w₀) := by
        intro h
        have h1 : Fin.snoc s_short t = s'₀ := (Prod.mk.inj h).1
        have h2 : s_short = s₀ := by
          ext j
          have := congrFun h1 (Fin.castSucc j)
          simpa [s₀, Fin.init] using this
        exact hsEq h2
      simp [hsEq, hne]
  -- Repair identity for fixed `z, t` with `IsUnit (z ⬝ᵥ s₀ + t)` on `D₀`:
  have hrepairReal : ∀ (z : Fin n → ZMod q) (t : ZMod q),
      IsUnit (z ⬝ᵥ s₀ + t) →
      lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
        lwrPmfEx (lwrIidPMF φ) (fun e : Fin m → ZMod q =>
          lwrUnifEx (fun w : Fin m → ZMod p =>
            D₀ (rowRepairMatrixUnit A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - (A *ᵥ s₀ + e))
                z (z ⬝ᵥ s₀ + t)) w))) =
      lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
        lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
          D₀ A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s₀ t + e') i)))) := by
    intro z t hunit
    set h₀ : ZMod q := z ⬝ᵥ s₀ + t
    have hinvMul : Ring.inverse h₀ * h₀ = 1 := Ring.inverse_mul_cancel h₀ hunit
    have hmulInv : h₀ * Ring.inverse h₀ = 1 := by rw [mul_comm]; exact hinvMul
    have h1 : ∀ A : Matrix (Fin m) (Fin n) (ZMod q),
        lwrPmfEx (lwrIidPMF φ) (fun e : Fin m → ZMod q =>
          lwrUnifEx (fun w : Fin m → ZMod p =>
            D₀ (rowRepairMatrixUnit A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - (A *ᵥ s₀ + e)) z h₀) w)) =
        lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
          lwrUnifEx (fun idx : Fin m → Fin k =>
            lwrUnifEx (fun w : Fin m → ZMod p =>
              D₀ (rowRepairMatrixUnit A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
                  (A *ᵥ s₀ + ((fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) + e'))) z h₀) w))) := by
      intro A
      rw [lwrPmfEx_iid_convolvedError]
      exact lwrUnifEx_pmfEx_comm (lwrIidPMF ψ) _
    simp_rw [h1]
    rw [lwrUnifEx_pmfEx_comm, lwrUnifEx_pmfEx_comm]
    refine Finset.sum_congr rfl fun e' _ => congrArg (lwrIidPMF ψ e' * ·) ?_
    have htileVec : Function.Bijective
        (fun wi : (Fin m → ZMod p) × (Fin m → Fin k) =>
          fun i : Fin m => lwrTilingMap k p o (wi.1 i, wi.2 i)) := by
      have h1d := lwr_tiling_bijective hk hp o
      refine ⟨?_, ?_⟩
      · rintro ⟨w₁, i₁⟩ ⟨w₂, i₂⟩ hEq
        have hpair : ∀ l : Fin m, (w₁ l, i₁ l) = (w₂ l, i₂ l) := fun l =>
          h1d.1 (congrFun hEq l)
        exact Prod.ext (funext fun l => (Prod.mk.inj (hpair l)).1)
          (funext fun l => (Prod.mk.inj (hpair l)).2)
      · intro c'
        choose wiF hwf using fun l => h1d.2 (c' l)
        exact ⟨(fun l => (wiF l).1, fun l => (wiF l).2), funext hwf⟩
    have hroundTile : ∀ (w : Fin m → ZMod p) (idx : Fin m → Fin k) (i : Fin m),
        roundToZMod q p o (lwrTilingMap k p o (w i, idx i)) = w i := by
      intro w idx i
      unfold lwrTilingMap
      apply lwr_tiling_round hk hp o (w i) (o / (p : ℤ) - ((idx i).val : ℤ))
      · have hi : ((idx i).val : ℤ) < (k : ℤ) := by exact_mod_cast (idx i).isLt
        linarith
      · have hi : (0 : ℤ) ≤ ((idx i).val : ℤ) := by exact_mod_cast Nat.zero_le (idx i).val
        linarith
    have htileStep : ∀ A : Matrix (Fin m) (Fin n) (ZMod q),
        lwrUnifEx (fun idx : Fin m → Fin k => lwrUnifEx (fun w : Fin m → ZMod p =>
          D₀ (rowRepairMatrixUnit A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
              (A *ᵥ s₀ + ((fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) + e'))) z h₀) w)) =
        lwrUnifEx (fun c' : Fin m → ZMod q =>
          D₀ (rowRepairMatrixUnit A (c' - e' - A *ᵥ s₀) z h₀) (fun i => roundToZMod q p o (c' i))) := by
      intro A
      rw [lwrUnifEx_comm, ← lwrUnifEx_prod]
      refine Eq.trans ?_ (lwrUnifEx_bijective _ htileVec
        (fun c' => D₀ (rowRepairMatrixUnit A (c' - e' - A *ᵥ s₀) z h₀) (fun i => roundToZMod q p o (c' i))))
      congr 1; funext ⟨w, idx⟩
      have hdiff : ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
          (A *ᵥ s₀ + ((fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)) + e'))) =
          (fun i => lwrTilingMap k p o (w i, idx i)) - e' - A *ᵥ s₀ := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply, lwrTilingMap, lwrRoundingErrorZ]; push_cast; ring
      have hwEq : w = fun i => roundToZMod q p o (lwrTilingMap k p o (w i, idx i)) :=
        funext fun i => (hroundTile w idx i).symm
      rw [hdiff]; conv_lhs => arg 2; rw [hwEq]
    simp_rw [htileStep]
    rw [← lwrUnifEx_prod]
    have hPsiId : ∀ (A : Matrix (Fin m) (Fin n) (ZMod q)) (c' : Fin m → ZMod q),
        rowRepairMatrixUnit A (c' - e' - A *ᵥ s₀) z h₀ *ᵥ Fin.snoc s₀ t + e' = c' := by
      intro A c'
      rw [rowRepairMatrixUnit_mulVec A (c' - e' - A *ᵥ s₀) z s₀ hunit rfl]
      ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have hbijA' : Function.Bijective
        (fun Ac : Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q) =>
          rowRepairMatrixUnit Ac.1 (Ac.2 - e' - Ac.1 *ᵥ s₀) z h₀) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, ?_⟩
      · rintro ⟨A₁, c'₁⟩ ⟨A₂, c'₂⟩ hEq
        dsimp only at hEq
        have hc'Eq : c'₁ = c'₂ := by rw [← hPsiId A₁ c'₁, hEq, hPsiId A₂ c'₂]
        subst hc'Eq
        have hcLast : c'₁ - e' - A₁ *ᵥ s₀ = c'₁ - e' - A₂ *ᵥ s₀ := by
          ext i
          have hlast := congrFun (congrFun hEq i) (Fin.last n)
          simp only [rowRepairMatrixUnit, Matrix.of_apply, Fin.snoc_last] at hlast
          have := congrArg (h₀ * ·) hlast
          simpa [← mul_assoc, hmulInv] using this
        have hAEq : A₁ = A₂ := by
          ext i j
          have hj := congrFun (congrFun hEq i) (Fin.castSucc j)
          simp only [rowRepairMatrixUnit, Matrix.of_apply, Fin.snoc_castSucc] at hj
          have hci := congrFun hcLast i
          rw [hci] at hj
          exact add_right_cancel hj
        exact Prod.ext hAEq rfl
      · have hcardMat : ∀ a b : ℕ, Fintype.card (Matrix (Fin a) (Fin b) (ZMod q)) = q ^ (a * b) := by
          intro a b
          rw [← Fintype.card_congr Matrix.of, Fintype.card_fun, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_fin, ZMod.card, ← pow_mul, Nat.mul_comm]
        rw [Fintype.card_prod, hcardMat m n, Fintype.card_fun, Fintype.card_fin, ZMod.card,
            hcardMat m (n + 1), ← pow_add, Nat.mul_add, Nat.mul_one]
    refine Eq.trans ?_ (lwrUnifEx_bijective _ hbijA'
      (fun A' => D₀ A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s₀ t + e') i))))
    congr 1; funext ⟨A, c'⟩; rw [hPsiId A c']
  -- Split equivalences on `m + n + 2 * g` rows
  let splitMatEquiv :
      (Matrix (Fin (g + n)) (Fin n) (ZMod q) × Matrix (Fin g) (Fin n) (ZMod q) × Matrix (Fin m) (Fin n) (ZMod q)) ≃
      Matrix (Fin (m + n + 2 * g)) (Fin n) (ZMod q) :=
    { toFun := fun ⟨A₁, A₂, A₃⟩ i j =>
        match split.symm i with
        | Sum.inl i₁ => A₁ i₁ j
        | Sum.inr (Sum.inl i₂) => A₂ i₂ j
        | Sum.inr (Sum.inr i₃) => A₃ i₃ j
      invFun := fun A =>
        (fun i j => A (split (Sum.inl i)) j,
         fun i j => A (split (Sum.inr (Sum.inl i))) j,
         fun i j => A (split (Sum.inr (Sum.inr i))) j)
      left_inv := fun ⟨A₁, A₂, A₃⟩ => by
        refine Prod.ext (by ext i j; simp) (Prod.ext (by ext i j; simp) (by ext i j; simp))
      right_inv := fun A => by
        ext i j; dsimp only
        cases h : split.symm i with
        | inl i₁ =>
          have hi : split (Sum.inl i₁) = i := by rw [← h, split.apply_symm_apply]
          dsimp only; rw [hi]
        | inr r => cases r with
          | inl i₂ =>
            have hi : split (Sum.inr (Sum.inl i₂)) = i := by rw [← h, split.apply_symm_apply]
            dsimp only; rw [hi]
          | inr i₃ =>
            have hi : split (Sum.inr (Sum.inr i₃)) = i := by rw [← h, split.apply_symm_apply]
            dsimp only; rw [hi] }
  let splitVecEquiv :
      ((Fin (g + n) → ZMod q) × (Fin g → ZMod q) × (Fin m → ZMod q)) ≃ (Fin (m + n + 2 * g) → ZMod q) :=
    { toFun := fun ⟨b₁, b₂, b₃⟩ i =>
        match split.symm i with
        | Sum.inl i₁ => b₁ i₁
        | Sum.inr (Sum.inl i₂) => b₂ i₂
        | Sum.inr (Sum.inr i₃) => b₃ i₃
      invFun := fun b =>
        (fun i => b (split (Sum.inl i)),
         fun i => b (split (Sum.inr (Sum.inl i))),
         fun i => b (split (Sum.inr (Sum.inr i))))
      left_inv := fun ⟨b₁, b₂, b₃⟩ => by
        refine Prod.ext (by ext i; simp) (Prod.ext (by ext i; simp) (by ext i; simp))
      right_inv := fun b => by
        ext i; dsimp only
        cases h : split.symm i with
        | inl i₁ =>
          have hi : split (Sum.inl i₁) = i := by rw [← h, split.apply_symm_apply]
          dsimp only; rw [hi]
        | inr r => cases r with
          | inl i₂ =>
            have hi : split (Sum.inr (Sum.inl i₂)) = i := by rw [← h, split.apply_symm_apply]
            dsimp only; rw [hi]
          | inr i₃ =>
            have hi : split (Sum.inr (Sum.inr i₃)) = i := by rw [← h, split.apply_symm_apply]
            dsimp only; rw [hi] }
  have hsubMatBij : ∀ {r : ℕ} (A₁ : Matrix (Fin (g + n)) (Fin n) (ZMod q)),
      (lwrEliminate A₁).succeeded = true →
      Function.Bijective (fun A : Matrix (Fin r) (Fin n) (ZMod q) => -(A * (lwrEliminate A₁).inverse)) := by
    intro r A₁ hok
    refine Finite.injective_iff_bijective.mp ?_
    refine Function.LeftInverse.injective (g := fun C : Matrix (Fin r) (Fin n) (ZMod q) =>
      -C * A₁.submatrix (lwrEliminate A₁).rows id) fun A => ?_
    simp [Matrix.mul_assoc, lwrEliminate_inverse_mul hok]
  have hpmfSplit : ∀ F : (Fin (m + n + 2 * g) → ZMod q) → ℝ,
      lwrPmfEx (lwrIidPMF φ) F =
      lwrPmfEx (lwrIidPMF φ) (fun e₁ : Fin (g + n) → ZMod q =>
        lwrPmfEx (lwrIidPMF φ) (fun e₂ : Fin g → ZMod q =>
          lwrPmfEx (lwrIidPMF φ) (fun e₃ : Fin m → ZMod q => F (splitVecEquiv (e₁, e₂, e₃))))) := by
    intro F
    unfold lwrPmfEx lwrIidPMF
    rw [← Fintype.sum_equiv splitVecEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₃ _ => ?_
    have hprod : (∏ i : Fin (m + n + 2 * g), φ (splitVecEquiv (e₁, e₂, e₃) i)) =
        (∏ i₁ : Fin (g + n), φ (e₁ i₁)) * ((∏ i₂ : Fin g, φ (e₂ i₂)) * (∏ i₃ : Fin m, φ (e₃ i₃))) := by
      rw [← Fintype.prod_equiv split _ _ (fun _ => rfl), Fintype.prod_sum_type, Fintype.prod_sum_type]
      simp [splitVecEquiv]
    rw [hprod]; ring
  let D_spareX (s_short : Fin n → ZMod q) (e₂ : Fin g → ZMod q)
      (Z : Matrix (Fin g) (Fin n) (ZMod q)) (h : Fin g → ZMod q)
      (A_sub : Matrix (Fin m) (Fin n) (ZMod q)) (b_sub : Fin m → ZMod q) : ℝ :=
    if IsUnit (h (pickIdx h)) then
      lwrUnifEx (fun w : Fin m → ZMod p =>
        if (Fin.snoc s_short (e₂ (pickIdx h)),
            rowRepairMatrixUnit A_sub ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b_sub)
              (Z (pickIdx h)) (h (pickIdx h)), w) = (s'₀, A'₀, w₀)
        then (1 : ℝ) else 0)
    else 0
  let Exp_SpareX : ℝ :=
    lwrPmfEx (lwrIidPMF φ) (fun s_short : Fin n → ZMod q =>
      lwrUnifEx (fun Z : Matrix (Fin g) (Fin n) (ZMod q) =>
        lwrPmfEx (lwrIidPMF φ) (fun e₂ : Fin g → ZMod q =>
          lwrUnifEx (fun A_sub : Matrix (Fin m) (Fin n) (ZMod q) =>
            lwrPmfEx (lwrIidPMF φ) (fun e₃ : Fin m → ZMod q =>
              D_spareX s_short e₂ Z (Z *ᵥ s_short + e₂) A_sub (A_sub *ᵥ s_short + e₃))))))
  -- Step A: `Q_sim (s'₀, A'₀, w₀) = lwrSpanProbability q n g * Exp_SpareX`
  have hQeqSpan : Q_sim (s'₀, A'₀, w₀) = lwrSpanProbability q n g * Exp_SpareX := by
    dsimp only [Q_sim, lwrShortSecretSimPMF]
    rw [lwrUnifEx_comm]
    have hforS : ∀ s : Fin n → ZMod q,
        lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * g)) (Fin n) (ZMod q) =>
          lwrPmfEx (lwrIidPMF φ) (fun e_tot => lwrShortSecretSimStep hg A_tot s e_tot (s'₀, A'₀, w₀))) =
        lwrSpanProbability q n g * Exp_SpareX := by
      intro s
      rw [← lwrUnifEx_bijective splitMatEquiv splitMatEquiv.bijective]
      rw [lwrUnifEx_prod (fun A₁ (A23 : Matrix (Fin g) (Fin n) (ZMod q) × Matrix (Fin m) (Fin n) (ZMod q)) =>
        lwrPmfEx (lwrIidPMF φ) (fun e_tot =>
          lwrShortSecretSimStep hg (splitMatEquiv (A₁, A23)) s e_tot (s'₀, A'₀, w₀)))]
      have hsplitInnerR : ∀ A₁ : Matrix (Fin (g + n)) (Fin n) (ZMod q),
          lwrUnifEx (fun A23 : Matrix (Fin g) (Fin n) (ZMod q) × Matrix (Fin m) (Fin n) (ZMod q) =>
            lwrPmfEx (lwrIidPMF φ) (fun e_tot =>
              lwrShortSecretSimStep hg (splitMatEquiv (A₁, A23)) s e_tot (s'₀, A'₀, w₀))) =
          (if (lwrEliminate A₁).succeeded = true then (1 : ℝ) else 0) * Exp_SpareX := by
        intro A₁
        rw [lwrUnifEx_prod (fun A₂ A₃ => lwrPmfEx (lwrIidPMF φ) (fun e_tot =>
          lwrShortSecretSimStep hg (splitMatEquiv (A₁, A₂, A₃)) s e_tot (s'₀, A'₀, w₀)))]
        have hstep1 : ∀ (A₂ : Matrix (Fin g) (Fin n) (ZMod q)) (A₃ : Matrix (Fin m) (Fin n) (ZMod q)),
            lwrPmfEx (lwrIidPMF φ) (fun e_tot =>
              lwrShortSecretSimStep hg (splitMatEquiv (A₁, A₂, A₃)) s e_tot (s'₀, A'₀, w₀)) =
            lwrPmfEx (lwrIidPMF φ) (fun e₁ : Fin (g + n) → ZMod q =>
              lwrPmfEx (lwrIidPMF φ) (fun e₂ : Fin g → ZMod q =>
                lwrPmfEx (lwrIidPMF φ) (fun e₃ : Fin m → ZMod q =>
                  if (lwrEliminate A₁).succeeded = true then
                    D_spareX (e₁ ∘ (lwrEliminate A₁).rows) e₂
                      (-(A₂ * (lwrEliminate A₁).inverse))
                      (-(A₂ * (lwrEliminate A₁).inverse) *ᵥ ((A₁ *ᵥ s + e₁) ∘ (lwrEliminate A₁).rows) + (A₂ *ᵥ s + e₂))
                      (-(A₃ * (lwrEliminate A₁).inverse))
                      (-(A₃ * (lwrEliminate A₁).inverse) *ᵥ ((A₁ *ᵥ s + e₁) ∘ (lwrEliminate A₁).rows) + (A₃ *ᵥ s + e₃))
                  else 0))) := by
          intro A₂ A₃
          rw [hpmfSplit]
          refine Finset.sum_congr rfl fun e₁ _ => congrArg (lwrIidPMF φ e₁ * ·) ?_
          refine Finset.sum_congr rfl fun e₂ _ => congrArg (lwrIidPMF φ e₂ * ·) ?_
          refine Finset.sum_congr rfl fun e₃ _ => congrArg (lwrIidPMF φ e₃ * ·) ?_
          have h1 : (fun i j => splitMatEquiv (A₁, A₂, A₃) (split (Sum.inl i)) j) = A₁ :=
            congrArg Prod.fst (splitMatEquiv.left_inv (A₁, A₂, A₃))
          have h2 : (fun i j => splitMatEquiv (A₁, A₂, A₃) (split (Sum.inr (Sum.inl i))) j) = A₂ :=
            congrArg (Prod.fst ∘ Prod.snd) (splitMatEquiv.left_inv (A₁, A₂, A₃))
          have h3 : (fun i j => splitMatEquiv (A₁, A₂, A₃) (split (Sum.inr (Sum.inr i))) j) = A₃ :=
            congrArg (Prod.snd ∘ Prod.snd) (splitMatEquiv.left_inv (A₁, A₂, A₃))
          have he1 : (fun i => splitVecEquiv (e₁, e₂, e₃) (split (Sum.inl i))) = e₁ :=
            congrArg Prod.fst (splitVecEquiv.left_inv (e₁, e₂, e₃))
          have he2 : (fun i => splitVecEquiv (e₁, e₂, e₃) (split (Sum.inr (Sum.inl i)))) = e₂ :=
            congrArg (Prod.fst ∘ Prod.snd) (splitVecEquiv.left_inv (e₁, e₂, e₃))
          have he3 : (fun i => splitVecEquiv (e₁, e₂, e₃) (split (Sum.inr (Sum.inr i)))) = e₃ :=
            congrArg (Prod.snd ∘ Prod.snd) (splitVecEquiv.left_inv (e₁, e₂, e₃))
          have hb1 : (fun i => (splitMatEquiv (A₁, A₂, A₃) *ᵥ s + splitVecEquiv (e₁, e₂, e₃)) (split (Sum.inl i))) =
              A₁ *ᵥ s + e₁ := by
            ext i; simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
            rw [← congrFun he1 i]; congr 1
            refine Finset.sum_congr rfl fun j _ => by rw [← congrFun (congrFun h1 i) j]
          have hb2 : (fun i => (splitMatEquiv (A₁, A₂, A₃) *ᵥ s + splitVecEquiv (e₁, e₂, e₃)) (split (Sum.inr (Sum.inl i)))) =
              A₂ *ᵥ s + e₂ := by
            ext i; simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
            rw [← congrFun he2 i]; congr 1
            refine Finset.sum_congr rfl fun j _ => by rw [← congrFun (congrFun h2 i) j]
          have hb3 : (fun i => (splitMatEquiv (A₁, A₂, A₃) *ᵥ s + splitVecEquiv (e₁, e₂, e₃)) (split (Sum.inr (Sum.inr i)))) =
              A₃ *ᵥ s + e₃ := by
            ext i; simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
            rw [← congrFun he3 i]; congr 1
            refine Finset.sum_congr rfl fun j _ => by rw [← congrFun (congrFun h3 i) j]
          unfold lwrShortSecretSimStep
          dsimp only [D_spareX, pickIdx]
          have h1' : (fun i j => splitMatEquiv (A₁, A₂, A₃) (lwrShortSecretRowEquiv m n g (Sum.inl i)) j) = A₁ := h1
          have h2' : (fun i j => splitMatEquiv (A₁, A₂, A₃) (lwrShortSecretRowEquiv m n g (Sum.inr (Sum.inl i))) j) = A₂ := h2
          have h3' : (fun i j => splitMatEquiv (A₁, A₂, A₃) (lwrShortSecretRowEquiv m n g (Sum.inr (Sum.inr i))) j) = A₃ := h3
          have hb1' : (fun i => (splitMatEquiv (A₁, A₂, A₃) *ᵥ s + splitVecEquiv (e₁, e₂, e₃)) (lwrShortSecretRowEquiv m n g (Sum.inl i))) =
              A₁ *ᵥ s + e₁ := hb1
          have hb2' : (fun i => (splitMatEquiv (A₁, A₂, A₃) *ᵥ s + splitVecEquiv (e₁, e₂, e₃)) (lwrShortSecretRowEquiv m n g (Sum.inr (Sum.inl i)))) =
              A₂ *ᵥ s + e₂ := hb2
          have hb3' : (fun i => (splitMatEquiv (A₁, A₂, A₃) *ᵥ s + splitVecEquiv (e₁, e₂, e₃)) (lwrShortSecretRowEquiv m n g (Sum.inr (Sum.inr i)))) =
              A₃ *ᵥ s + e₃ := hb3
          have hs1 : (fun i => splitVecEquiv (e₁, e₂, e₃) (lwrShortSecretRowEquiv m n g (Sum.inl ((lwrEliminate A₁).rows i)))) =
              e₁ ∘ (lwrEliminate A₁).rows := by
            ext i; exact congrFun he1 ((lwrEliminate A₁).rows i)
          have hs2 : ∀ j₀ : Fin g,
              splitVecEquiv (e₁, e₂, e₃) (lwrShortSecretRowEquiv m n g (Sum.inr (Sum.inl j₀))) = e₂ j₀ :=
            fun j₀ => congrFun he2 j₀
          rw [h1', h2', h3', hb1', hb2', hb3']
          simp only [hs1, hs2]
        simp_rw [hstep1]
        by_cases hok : (lwrEliminate A₁).succeeded = true
        · simp only [hok, ↓reduceIte, one_mul]
          have hcancel : ∀ {r : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod q)) (e₁ : Fin (g + n) → ZMod q)
              (e : Fin r → ZMod q),
              -(A * (lwrEliminate A₁).inverse) *ᵥ ((A₁ *ᵥ s + e₁) ∘ (lwrEliminate A₁).rows) + (A *ᵥ s + e) =
              -(A * (lwrEliminate A₁).inverse) *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e := by
            intro r A e₁ e
            have hcomp : (A₁ *ᵥ s + e₁) ∘ (lwrEliminate A₁).rows =
                (A₁ *ᵥ s) ∘ (lwrEliminate A₁).rows + e₁ ∘ (lwrEliminate A₁).rows := rfl
            rw [hcomp, Matrix.mulVec_add, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
                lwrEliminate_solves hok s]
            ext i; simp only [Pi.add_apply, Pi.neg_apply]; ring
          simp_rw [hcancel]
          have hcommA : ∀ (F : (Fin (g + n) → ZMod q) → Matrix (Fin g) (Fin n) (ZMod q) →
              Matrix (Fin m) (Fin n) (ZMod q) → ℝ),
              lwrUnifEx (fun A₂ => lwrUnifEx (fun A₃ => lwrPmfEx (lwrIidPMF φ) (fun e₁ => F e₁ A₂ A₃))) =
              lwrPmfEx (lwrIidPMF φ) (fun e₁ => lwrUnifEx (fun A₂ => lwrUnifEx (fun A₃ => F e₁ A₂ A₃))) := by
            intro F
            have h1 : ∀ A₂, lwrUnifEx (fun A₃ => lwrPmfEx (lwrIidPMF φ) (fun e₁ => F e₁ A₂ A₃)) =
                lwrPmfEx (lwrIidPMF φ) (fun e₁ => lwrUnifEx (fun A₃ => F e₁ A₂ A₃)) :=
              fun A₂ => lwrUnifEx_pmfEx_comm (lwrIidPMF φ) _
            simp_rw [h1]
            exact lwrUnifEx_pmfEx_comm (lwrIidPMF φ) _
          rw [hcommA]
          have hforE1 : ∀ e₁ : Fin (g + n) → ZMod q,
              lwrUnifEx (fun A₂ : Matrix (Fin g) (Fin n) (ZMod q) =>
                lwrUnifEx (fun A₃ : Matrix (Fin m) (Fin n) (ZMod q) =>
                  lwrPmfEx (lwrIidPMF φ) (fun e₂ => lwrPmfEx (lwrIidPMF φ) (fun e₃ =>
                    D_spareX (e₁ ∘ (lwrEliminate A₁).rows) e₂
                      (-(A₂ * (lwrEliminate A₁).inverse))
                      (-(A₂ * (lwrEliminate A₁).inverse) *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₂)
                      (-(A₃ * (lwrEliminate A₁).inverse))
                      (-(A₃ * (lwrEliminate A₁).inverse) *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₃))))) =
              lwrUnifEx (fun Z : Matrix (Fin g) (Fin n) (ZMod q) =>
                lwrPmfEx (lwrIidPMF φ) (fun e₂ =>
                  lwrUnifEx (fun A_sub : Matrix (Fin m) (Fin n) (ZMod q) =>
                    lwrPmfEx (lwrIidPMF φ) (fun e₃ =>
                      D_spareX (e₁ ∘ (lwrEliminate A₁).rows) e₂
                        Z (Z *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₂)
                        A_sub (A_sub *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₃))))) := by
            intro e₁
            have hA3 : ∀ A₂ : Matrix (Fin g) (Fin n) (ZMod q),
                lwrUnifEx (fun A₃ : Matrix (Fin m) (Fin n) (ZMod q) =>
                  lwrPmfEx (lwrIidPMF φ) (fun e₂ => lwrPmfEx (lwrIidPMF φ) (fun e₃ =>
                    D_spareX (e₁ ∘ (lwrEliminate A₁).rows) e₂
                      (-(A₂ * (lwrEliminate A₁).inverse))
                      (-(A₂ * (lwrEliminate A₁).inverse) *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₂)
                      (-(A₃ * (lwrEliminate A₁).inverse))
                      (-(A₃ * (lwrEliminate A₁).inverse) *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₃)))) =
                lwrPmfEx (lwrIidPMF φ) (fun e₂ =>
                  lwrUnifEx (fun A_sub : Matrix (Fin m) (Fin n) (ZMod q) =>
                    lwrPmfEx (lwrIidPMF φ) (fun e₃ =>
                      D_spareX (e₁ ∘ (lwrEliminate A₁).rows) e₂
                        (-(A₂ * (lwrEliminate A₁).inverse))
                        (-(A₂ * (lwrEliminate A₁).inverse) *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₂)
                        A_sub (A_sub *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₃)))) := by
              intro A₂
              rw [lwrUnifEx_bijective _ (hsubMatBij A₁ hok)
                (fun A_sub => lwrPmfEx (lwrIidPMF φ) (fun e₂ => lwrPmfEx (lwrIidPMF φ) (fun e₃ =>
                  D_spareX (e₁ ∘ (lwrEliminate A₁).rows) e₂
                    (-(A₂ * (lwrEliminate A₁).inverse))
                    (-(A₂ * (lwrEliminate A₁).inverse) *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₂)
                    A_sub (A_sub *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₃))))]
              exact lwrUnifEx_pmfEx_comm (lwrIidPMF φ) _
            simp_rw [hA3]
            exact lwrUnifEx_bijective _ (hsubMatBij (r := g) A₁ hok)
              (fun Z => lwrPmfEx (lwrIidPMF φ) (fun e₂ => lwrUnifEx (fun A_sub =>
                lwrPmfEx (lwrIidPMF φ) (fun e₃ =>
                  D_spareX (e₁ ∘ (lwrEliminate A₁).rows) e₂
                    Z (Z *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₂)
                    A_sub (A_sub *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₃)))))
          rw [show (fun e₁ : Fin (g + n) → ZMod q =>
              lwrUnifEx (fun A₂ : Matrix (Fin g) (Fin n) (ZMod q) =>
                lwrUnifEx (fun A₃ : Matrix (Fin m) (Fin n) (ZMod q) =>
                  lwrPmfEx (lwrIidPMF φ) (fun e₂ => lwrPmfEx (lwrIidPMF φ) (fun e₃ =>
                    D_spareX (e₁ ∘ (lwrEliminate A₁).rows) e₂
                      (-(A₂ * (lwrEliminate A₁).inverse))
                      (-(A₂ * (lwrEliminate A₁).inverse) *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₂)
                      (-(A₃ * (lwrEliminate A₁).inverse))
                      (-(A₃ * (lwrEliminate A₁).inverse) *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₃)))))) =
              (fun e₁ : Fin (g + n) → ZMod q =>
                lwrUnifEx (fun Z : Matrix (Fin g) (Fin n) (ZMod q) =>
                  lwrPmfEx (lwrIidPMF φ) (fun e₂ =>
                    lwrUnifEx (fun A_sub : Matrix (Fin m) (Fin n) (ZMod q) =>
                      lwrPmfEx (lwrIidPMF φ) (fun e₃ =>
                        D_spareX (e₁ ∘ (lwrEliminate A₁).rows) e₂
                          Z (Z *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₂)
                          A_sub (A_sub *ᵥ (e₁ ∘ (lwrEliminate A₁).rows) + e₃)))))) from funext hforE1]
          exact lwrPmfEx_iid_comp hφ1 (lwrEliminate_rows_injective A₁)
            (fun s_short => lwrUnifEx (fun Z => lwrPmfEx (lwrIidPMF φ) (fun e₂ =>
              lwrUnifEx (fun A_sub => lwrPmfEx (lwrIidPMF φ) (fun e₃ =>
                D_spareX s_short e₂ Z (Z *ᵥ s_short + e₂) A_sub (A_sub *ᵥ s_short + e₃))))))
        · simp only [ite_eq_right hok, zero_mul]
          have hz1 : ∀ (A₂ : Matrix (Fin g) (Fin n) (ZMod q)) (A₃ : Matrix (Fin m) (Fin n) (ZMod q)),
              lwrPmfEx (lwrIidPMF φ) (fun _ : Fin (g + n) → ZMod q =>
                lwrPmfEx (lwrIidPMF φ) (fun _ : Fin g → ZMod q =>
                  lwrPmfEx (lwrIidPMF φ) (fun _ : Fin m → ZMod q => (0 : ℝ)))) = 0 := by
            intro _ _; unfold lwrPmfEx; simp
          rw [show (fun A₂ : Matrix (Fin g) (Fin n) (ZMod q) =>
              lwrUnifEx (fun A₃ : Matrix (Fin m) (Fin n) (ZMod q) =>
                lwrPmfEx (lwrIidPMF φ) (fun _ : Fin (g + n) → ZMod q =>
                  lwrPmfEx (lwrIidPMF φ) (fun _ : Fin g → ZMod q =>
                    lwrPmfEx (lwrIidPMF φ) (fun _ : Fin m → ZMod q => (0 : ℝ)))))) =
              (fun _ => 0) from funext fun A₂ => by
                rw [show (fun A₃ : Matrix (Fin m) (Fin n) (ZMod q) => _) = (fun _ => (0 : ℝ)) from funext (hz1 A₂)]
                exact lwrUnifEx_const 0]
          exact lwrUnifEx_const 0
      simp_rw [hsplitInnerR]
      have hflip : (fun A₁ : Matrix (Fin (g + n)) (Fin n) (ZMod q) =>
          (if (lwrEliminate A₁).succeeded = true then (1 : ℝ) else 0) * Exp_SpareX) =
          (fun A₁ : Matrix (Fin (g + n)) (Fin n) (ZMod q) =>
            Exp_SpareX * (if (lwrEliminate A₁).succeeded = true then (1 : ℝ) else 0)) := by
        funext A₁; ring
      rw [hflip, lwrUnifEx_mul_left, lwrUnifEx_eliminate_succeeded, mul_comm]
    rw [show (fun s : Fin n → ZMod q =>
        lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * g)) (Fin n) (ZMod q) =>
          lwrPmfEx (lwrIidPMF φ) (fun e_tot => lwrShortSecretSimStep hg A_tot s e_tot (s'₀, A'₀, w₀)))) =
        (fun _ : Fin n → ZMod q => lwrSpanProbability q n g * Exp_SpareX) from funext hforS]
    exact lwrUnifEx_const _
  -- Step B: `Exp_SpareX = (1 - νq ^ g) * P_LWR (s'₀, A'₀, w₀)` (since `s₀` has a unit!)
  have hSpareXEq : Exp_SpareX = (1 - νq ^ g) * P_LWR (s'₀, A'₀, w₀) := by
    change ∑ s_short : Fin n → ZMod q, lwrIidPMF φ s_short *
      lwrUnifEx (fun Z : Matrix (Fin g) (Fin n) (ZMod q) =>
        lwrPmfEx (lwrIidPMF φ) (fun e₂ : Fin g → ZMod q =>
          lwrUnifEx (fun A_sub : Matrix (Fin m) (Fin n) (ZMod q) =>
            lwrPmfEx (lwrIidPMF φ) (fun e₃ : Fin m → ZMod q =>
              D_spareX s_short e₂ Z (Z *ᵥ s_short + e₂) A_sub (A_sub *ᵥ s_short + e₃))))) =
      (1 - νq ^ g) * P_LWR (s'₀, A'₀, w₀)
    rw [Finset.sum_eq_single s₀]
    · -- Only `s_short = s₀` survives! Now evaluate the inner average over `Z, e₂, A_sub, e₃`!
      let f (t : ZMod q) : ℝ :=
        (if t = t₀ then (1 : ℝ) else 0) *
        lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
          lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
            D₀ A' (fun i => roundToZMod q p o ((A' *ᵥ Fin.snoc s₀ t + e') i))))
      have hstep1 : ∀ (Z : Matrix (Fin g) (Fin n) (ZMod q)) (e₂ : Fin g → ZMod q),
          lwrUnifEx (fun A_sub : Matrix (Fin m) (Fin n) (ZMod q) =>
            lwrPmfEx (lwrIidPMF φ) (fun e₃ : Fin m → ZMod q =>
              D_spareX s₀ e₂ Z (Z *ᵥ s₀ + e₂) A_sub (A_sub *ᵥ s₀ + e₃))) =
          if ∃ j : Fin g, IsUnit ((Z *ᵥ s₀ + e₂) j) then f (e₂ (pickIdx (Z *ᵥ s₀ + e₂))) else 0 := by
        intro Z e₂
        set h := Z *ᵥ s₀ + e₂
        dsimp only [D_spareX]
        by_cases hu : IsUnit (h (pickIdx h))
        · have hex : ∃ j : Fin g, IsUnit (h j) := (hpickUnit h).mp hu
          simp_rw [ite_eq_left hu]
          rw [ite_eq_left hex]
          have hfact : ∀ (A_sub : Matrix (Fin m) (Fin n) (ZMod q)) (e₃ : Fin m → ZMod q),
              lwrUnifEx (fun w : Fin m → ZMod p =>
                if (Fin.snoc s₀ (e₂ (pickIdx h)),
                    rowRepairMatrixUnit A_sub ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - (A_sub *ᵥ s₀ + e₃))
                      (Z (pickIdx h)) (h (pickIdx h)), w) = (s'₀, A'₀, w₀)
                then (1 : ℝ) else 0) =
              (if e₂ (pickIdx h) = t₀ then (1 : ℝ) else 0) *
                lwrUnifEx (fun w : Fin m → ZMod p =>
                  D₀ (rowRepairMatrixUnit A_sub ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - (A_sub *ᵥ s₀ + e₃))
                    (Z (pickIdx h)) (h (pickIdx h))) w) := by
            intro A_sub e₃
            have hEqW : (fun w : Fin m → ZMod p =>
                if (Fin.snoc s₀ (e₂ (pickIdx h)),
                    rowRepairMatrixUnit A_sub ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - (A_sub *ᵥ s₀ + e₃))
                      (Z (pickIdx h)) (h (pickIdx h)), w) = (s'₀, A'₀, w₀)
                then (1 : ℝ) else 0) =
                (fun w : Fin m → ZMod p =>
                  (if e₂ (pickIdx h) = t₀ then (1 : ℝ) else 0) *
                    D₀ (rowRepairMatrixUnit A_sub ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - (A_sub *ᵥ s₀ + e₃))
                      (Z (pickIdx h)) (h (pickIdx h))) w) := by
              funext w
              rw [hindFactor, ite_eq_left rfl, one_mul]
            rw [hEqW]
            exact lwrUnifEx_mul_left _ _
          simp_rw [hfact]
          have hpull : ∀ A_sub : Matrix (Fin m) (Fin n) (ZMod q),
              lwrPmfEx (lwrIidPMF φ) (fun e₃ : Fin m → ZMod q =>
                (if e₂ (pickIdx h) = t₀ then (1 : ℝ) else 0) *
                  lwrUnifEx (fun w : Fin m → ZMod p =>
                    D₀ (rowRepairMatrixUnit A_sub ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - (A_sub *ᵥ s₀ + e₃))
                      (Z (pickIdx h)) (h (pickIdx h))) w)) =
              (if e₂ (pickIdx h) = t₀ then (1 : ℝ) else 0) *
                lwrPmfEx (lwrIidPMF φ) (fun e₃ : Fin m → ZMod q =>
                  lwrUnifEx (fun w : Fin m → ZMod p =>
                    D₀ (rowRepairMatrixUnit A_sub ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - (A_sub *ᵥ s₀ + e₃))
                      (Z (pickIdx h)) (h (pickIdx h))) w)) := by
            intro A_sub; unfold lwrPmfEx; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by ring
          simp_rw [hpull]
          rw [lwrUnifEx_mul_left]
          have hheq : Z (pickIdx h) ⬝ᵥ s₀ + e₂ (pickIdx h) = h (pickIdx h) := rfl
          have hu' : IsUnit (Z (pickIdx h) ⬝ᵥ s₀ + e₂ (pickIdx h)) := by rwa [hheq]
          dsimp only [f]
          congr 1
          simpa only [hheq] using hrepairReal (Z (pickIdx h)) (e₂ (pickIdx h)) hu'
        · have hnex : ¬ ∃ j : Fin g, IsUnit (h j) := fun hex => hu ((hpickUnit h).mpr hex)
          simp_rw [ite_eq_right hu]
          rw [ite_eq_right hnex]
          have hzero : lwrPmfEx (lwrIidPMF φ) (fun _ : Fin m → ZMod q => (0 : ℝ)) = 0 := by
            unfold lwrPmfEx; simp
          simp_rw [hzero, lwrUnifEx_const]
      have hstep1Fun : (fun Z : Matrix (Fin g) (Fin n) (ZMod q) =>
          lwrPmfEx (lwrIidPMF φ) (fun e₂ : Fin g → ZMod q =>
            lwrUnifEx (fun A_sub : Matrix (Fin m) (Fin n) (ZMod q) =>
              lwrPmfEx (lwrIidPMF φ) (fun e₃ : Fin m → ZMod q =>
                D_spareX s₀ e₂ Z (Z *ᵥ s₀ + e₂) A_sub (A_sub *ᵥ s₀ + e₃))))) =
          (fun Z : Matrix (Fin g) (Fin n) (ZMod q) =>
            lwrPmfEx (lwrIidPMF φ) (fun e₂ : Fin g → ZMod q =>
              if ∃ j : Fin g, IsUnit ((Z *ᵥ s₀ + e₂) j) then f (e₂ (pickIdx (Z *ᵥ s₀ + e₂))) else 0)) :=
        funext fun Z => congrArg (lwrPmfEx (lwrIidPMF φ)) (funext fun e₂ => hstep1 Z e₂)
      rw [hstep1Fun]
      rw [lwrUnifEx_pmfEx_comm]
      have hreplZ : ∀ e₂ : Fin g → ZMod q,
          lwrUnifEx (fun Z : Matrix (Fin g) (Fin n) (ZMod q) =>
            if ∃ j : Fin g, IsUnit ((Z *ᵥ s₀ + e₂) j) then f (e₂ (pickIdx (Z *ᵥ s₀ + e₂))) else 0) =
          lwrUnifEx (fun h : Fin g → ZMod q =>
            if ∃ j : Fin g, IsUnit (h j) then f (e₂ (pickIdx h)) else 0) :=
        fun e₂ => (lwrUnifEx_mulVec_of_hasUnit hs₀Unit (fun y =>
          if ∃ j : Fin g, IsUnit ((y + e₂) j) then f (e₂ (pickIdx (y + e₂))) else 0)).trans
          (lwrUnifEx_add_right e₂ (fun h => if ∃ j : Fin g, IsUnit (h j) then f (e₂ (pickIdx h)) else 0))
      simp_rw [hreplZ]
      rw [← lwrUnifEx_pmfEx_comm]
      have hforH : ∀ h : Fin g → ZMod q,
          lwrPmfEx (lwrIidPMF φ) (fun e₂ : Fin g → ZMod q =>
            if ∃ j : Fin g, IsUnit (h j) then f (e₂ (pickIdx h)) else 0) =
          lwrPmfEx φ f * (1 - (if ¬ ∃ j : Fin g, IsUnit (h j) then (1 : ℝ) else 0)) := by
        intro h
        by_cases hex : ∃ j : Fin g, IsUnit (h j)
        · rw [ite_eq_right (not_not.mpr hex), sub_zero, mul_one]
          have hfeq : (fun e₂ : Fin g → ZMod q =>
              if ∃ j : Fin g, IsUnit (h j) then f (e₂ (pickIdx h)) else 0) =
              fun e₂ => f (e₂ (pickIdx h)) := funext fun _ => ite_eq_left hex
          rw [hfeq]
          exact lwrPmfEx_iid_apply hφ1 (pickIdx h) f
        · rw [ite_eq_left hex, sub_self, mul_zero]
          have hfeq : (fun e₂ : Fin g → ZMod q =>
              if ∃ j : Fin g, IsUnit (h j) then f (e₂ (pickIdx h)) else 0) =
              fun _ => (0 : ℝ) := funext fun _ => ite_eq_right hex
          rw [hfeq]; unfold lwrPmfEx; simp
      rw [show (fun h : Fin g → ZMod q =>
          lwrPmfEx (lwrIidPMF φ) (fun e₂ : Fin g → ZMod q =>
            if ∃ j : Fin g, IsUnit (h j) then f (e₂ (pickIdx h)) else 0)) =
          (fun h : Fin g → ZMod q =>
            lwrPmfEx φ f * (1 - (if ¬ ∃ j : Fin g, IsUnit (h j) then (1 : ℝ) else 0))) from funext hforH]
      rw [lwrUnifEx_mul_left, lwrUnifEx_sub, lwrUnifEx_const]
      have hnotHasU : lwrUnifEx (fun h : Fin g → ZMod q =>
          if ¬ ∃ j : Fin g, IsUnit (h j) then (1 : ℝ) else 0) = νq ^ g := by
        convert lwrUnifEx_not_hasUnit (n := g) (q := q)
      rw [hnotHasU]
      -- Now evaluate `lwrPmfEx φ f` (only `t = t₀` survives, and in `lwrUnifEx A'` only `A' = A'₀` survives)!
      have hpmfF : lwrPmfEx φ f =
          φ t₀ * ((1 / (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ)) *
            lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
              if (fun i => roundToZMod q p o ((A'₀ *ᵥ s'₀ + e') i)) = w₀ then (1 : ℝ) else 0)) := by
        unfold lwrPmfEx
        rw [Finset.sum_eq_single t₀]
        · dsimp only [f]
          rw [ite_eq_left rfl, one_mul, hs₀Snoc]
          congr 1
          unfold lwrUnifEx
          rw [Finset.sum_eq_single A'₀]
          · congr 1
            refine Finset.sum_congr rfl fun e' _ => congrArg (lwrIidPMF ψ e' * ·) ?_
            dsimp only [D₀]
            by_cases hw : (fun i => roundToZMod q p o ((A'₀ *ᵥ s'₀ + e') i)) = w₀
            · rw [hw]; simp
            · have hne : (A'₀, fun i => roundToZMod q p o ((A'₀ *ᵥ s'₀ + e') i)) ≠ (A'₀, w₀) :=
                fun h => hw (Prod.mk.inj h).2
              rw [ite_eq_right hne, ite_eq_right hw]
          · intro A' _ hANe
            refine Finset.sum_eq_zero fun e' _ => ?_
            have hne : (A', fun i => roundToZMod q p o ((A' *ᵥ s'₀ + e') i)) ≠ (A'₀, w₀) :=
              fun h => hANe (Prod.mk.inj h).1
            dsimp only [D₀]
            rw [ite_eq_right hne, mul_zero]
          · intro h; exact absurd (Finset.mem_univ A'₀) h
        · intro t _ htNe
          dsimp only [f]; rw [ite_eq_right htNe, zero_mul, mul_zero]
        · intro h; exact absurd (Finset.mem_univ t₀) h
      rw [hpmfF]
      have hprodS' : lwrIidPMF φ s₀ * φ t₀ = lwrIidPMF φ s'₀ := by
        unfold lwrIidPMF
        rw [← hs₀Snoc, Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      set invC : ℝ := 1 / (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ)
      set M : ℝ := lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
        if (fun i => roundToZMod q p o ((A'₀ *ᵥ s'₀ + e') i)) = w₀ then (1 : ℝ) else 0)
      have hPval : P_LWR (s'₀, A'₀, w₀) = lwrIidPMF φ s'₀ * invC * M := rfl
      rw [hPval, ← hprodS']
      ring
    · -- Any `s_short ≠ s₀` gives `0` identically!
      intro s_short _ hsNe
      have hz : ∀ (Z : Matrix (Fin g) (Fin n) (ZMod q)) (e₂ : Fin g → ZMod q)
          (A_sub : Matrix (Fin m) (Fin n) (ZMod q)) (e₃ : Fin m → ZMod q),
          D_spareX s_short e₂ Z (Z *ᵥ s_short + e₂) A_sub (A_sub *ᵥ s_short + e₃) = 0 := by
        intro Z e₂ A_sub e₃
        dsimp only [D_spareX]
        split_ifs
        · have h0 : (fun w : Fin m → ZMod p =>
              if (Fin.snoc s_short (e₂ (pickIdx (Z *ᵥ s_short + e₂))),
                  rowRepairMatrixUnit A_sub ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - (A_sub *ᵥ s_short + e₃))
                    (Z (pickIdx (Z *ᵥ s_short + e₂))) ((Z *ᵥ s_short + e₂) (pickIdx (Z *ᵥ s_short + e₂))), w) = (s'₀, A'₀, w₀)
              then (1 : ℝ) else 0) = fun _ => 0 := by
            funext w; rw [hindFactor, ite_eq_right hsNe, zero_mul, zero_mul]
          rw [h0]; exact lwrUnifEx_const 0
        · rfl
      simp_rw [hz]
      simp [lwrPmfEx, lwrUnifEx]
    · intro h; exact absurd (Finset.mem_univ s₀) h
  rw [hQeqSpan, hSpareXEq, mul_assoc]

/-- **Concrete Conditional Good-Subspace Rényi PMF Transfer for Theorem 5.2 (General `lwr.xs`)
(`reduceLWR_shortSecret_general_renyi_pmf_transfer_closed`)**:
Composes `lwr_short_secret_sim_pmf_eq_on_good` with `translateSecurityBitsRenyi_conditional_tailcut_closed`
and `reduceLWR_shortSecret_general_stat_bound`!
On the good subspace `G = {(s', A', w) | ∃ j : Fin (n - 1), IsUnit (s' (Fin.castSucc j))}`:
1. Conditioned on normal-form + spare-sample success (`E.succeeded ∧ IsUnit (h j₀)`, which occurs
   with probability `α * β ≥ (1 - 2^{-g})²`), the simulated transcript matches `P_LWR` identically
   (`Q_sim x = α * β * P_LWR x`, so `P_LWR x / Q_cond x = 1 ≤ 1 + 2^{-statFloor}`), yielding
   `∑_{x ∈ E ∩ G} P_LWR x ≤ 2^{-translateSecurityBitsRenyi.lo}`, AND
2. Unconditionally across all `x ∈ E`, the bad-subspace mass is `ν_φ^{n - 1} ≤ 2^{-statFloor}`,
   yielding the Prest additive-tailcut bound
   `∑_{x ∈ E} P_LWR x ≤ 2^{-statFloor} + 2^{-translateSecurityBitsRenyi.lo}`! -/
theorem reduceLWR_shortSecret_general_renyi_pmf_transfer_closed
    {lwr : LWRParams} {m g prec : ℕ} {lweTargetBits orderA : ℚ}
    [NeZero ((lwr.q / lwr.p) * lwr.p)] [NeZero lwr.p]
    [DecidablePred (IsUnit : ZMod ((lwr.q / lwr.p) * lwr.p) → Prop)]
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hk2 : 2 ≤ lwr.q / lwr.p)
    (hpp : LWR.isPrimePower lwr.q = true)
    (hn2 : 2 ≤ lwr.n) (hg1 : 1 ≤ g)
    (hmatch : lwr.shortSecretMatchesError prec = true)
    (hnuXiPos : (0 : ℚ) < LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs)
    (hnuXiLt1 : LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs < 1)
    (hOrder : 1 < orderA)
    (ψ : ZMod ((lwr.q / lwr.p) * lwr.p) → ℝ)
    (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : ZMod ((lwr.q / lwr.p) * lwr.p), ψ e' = 1)
    (hnuPhi :
      (∑ x : ZMod ((lwr.q / lwr.p) * lwr.p),
        lwrConvolvedErrorPMF lwr.offset ψ x * if ¬ IsUnit x then (1 : ℝ) else 0) ≤
      (LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs : ℝ))
    {ε_LWE : ℝ} (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset ((Fin ((lwr.n - 1) + 1) → ZMod ((lwr.q / lwr.p) * lwr.p)) ×
      Matrix (Fin m) (Fin ((lwr.n - 1) + 1)) (ZMod ((lwr.q / lwr.p) * lwr.p)) ×
      (Fin m → ZMod lwr.p))) :
    let n := lwr.n - 1
    let k := lwr.q / lwr.p
    let q := k * lwr.p
    let red := LWR.reduceLWR lwr (.shortSecret g) prec
    let Ω := (Fin (n + 1) → ZMod q) × Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin m → ZMod lwr.p)
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin n, IsUnit (x.1 (Fin.castSucc j)))
    let P_LWR : Ω → ℝ := lwrShortSecretRealPMF lwr.offset ψ
    let Q_sim : Ω → ℝ := lwrShortSecretSimPMF hg1 lwr.offset ψ
    (∑ x ∈ E ∩ G, Q_sim x ≤ ε_LWE) →
    ((∑ x ∈ E ∩ G, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) ∧
    ((∑ x ∈ E, P_LWR x) ≤
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) +
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) := by
  classical
  intro n k q red Ω G P_LWR Q_sim hGameRaw
  have hpPos : 0 < lwr.p := by omega
  have hkPos : 0 < k := by omega
  have hqEq : q = lwr.q := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)
  have hppNat : IsPrimePow q := by rw [hqEq]; exact (isPrimePower_iff_isPrimePow lwr.q).mp hpp
  obtain ⟨hP0, hQ0, hPsum1, hBadMass, hαβGe, hQeqOnG⟩ :=
    lwr_short_secret_sim_pmf_eq_on_good (m := m) (n := n) (k := k) (p := lwr.p) (g := g)
      hkPos hpPos hppNat hg1 lwr.offset ψ hψ0 hψ1
  rcases reduceLWR_shortSecret_general_stat_bound (prec := prec) hp2 hpq hdvd hk2 hpp hn2 hg1
      hmatch hnuXiPos hnuXiLt1 with
    ⟨_, hGuard, hexp, _, _, hmult, hstat⟩
  set νq : ℝ := 1 - (Nat.totient q : ℝ) / (q : ℝ)
  set c : ℝ := lwrSpanProbability q n g * (1 - νq ^ g)
  have hγPos : 0 < 1 - (1 / 2 : ℝ) ^ g := by
    have : (1 / 2 : ℝ) ^ g ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ g ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hg1
        _ = 1 / 2 := pow_one _
    linarith
  have hcPos : 0 < c := lt_of_lt_of_le (sq_pos_of_pos hγPos) hαβGe
  let Q_cond : Ω → ℝ := fun x => Q_sim x / c
  let G_supp : Finset Ω := G.filter (fun x => 0 < P_LWR x)
  have hGsuppSubG : G_supp ⊆ G := Finset.filter_subset _ _
  have hGsuppSubU : G_supp ⊆ Finset.univ := Finset.subset_univ _
  have hQcondPos : ∀ x ∈ G_supp, 0 < Q_cond x := by
    intro x hx
    have hxG : x ∈ G := hGsuppSubG hx
    have hxP : 0 < P_LWR x := (Finset.mem_filter.mp hx).2
    dsimp only [Q_cond, Q_sim]
    rw [hQeqOnG x hxG, mul_div_cancel_left₀ _ hcPos.ne']
    exact hxP
  have hTailcutG : ∀ x ∈ G_supp, P_LWR x ≤ (1 + (2 : ℝ) ^ (-(red.statFloorLo : ℝ))) * Q_cond x := by
    intro x hx
    have hxG : x ∈ G := hGsuppSubG hx
    have hxP : 0 ≤ P_LWR x := hP0 x
    dsimp only [Q_cond, Q_sim]
    rw [hQeqOnG x hxG, mul_div_cancel_left₀ _ hcPos.ne']
    have hδPos : (0 : ℝ) < (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    dsimp only [P_LWR]
    nlinarith
  have hSumPG : ∑ x ∈ G_supp, P_LWR x ≤ 1 := by
    rw [← hPsum1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hGsuppSubU fun x _ _ => hP0 x
  have hGameG : ∑ x ∈ E ∩ G_supp, Q_cond x ≤
      (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE ^ (red.epsExponent : ℝ) := by
    have hsub : E ∩ G_supp ⊆ E ∩ G := Finset.inter_subset_inter_left hGsuppSubG
    have hQcondNn : ∀ x : Ω, 0 ≤ Q_cond x := fun x => div_nonneg (hQ0 x) hcPos.le
    have hpowEq : (1 - (1 / 2 : ℝ) ^ g) ^ 2 = (1 - 1 / ((2 : ℝ) ^ g)) ^ 2 := by
      rw [_root_.one_div_pow]
    have hinvLe : 1 / c ≤ (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) := by
      calc 1 / c ≤ 1 / (1 - (1 / 2 : ℝ) ^ g) ^ 2 :=
            one_div_le_one_div_of_le (sq_pos_of_pos hγPos) hαβGe
        _ = 1 / (1 - 1 / ((2 : ℝ) ^ g)) ^ 2 := by rw [hpowEq]
        _ ≤ (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) := hmult
    have hexp1 : ε_LWE ^ (red.epsExponent : ℝ) = ε_LWE := by
      rw [hexp, Rat.cast_one, Real.rpow_one]
    rw [hexp1]
    calc ∑ x ∈ E ∩ G_supp, Q_cond x
        ≤ ∑ x ∈ E ∩ G, Q_cond x := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hQcondNn x
      _ = (1 / c) * ∑ x ∈ E ∩ G, Q_sim x := by
          dsimp only [Q_cond]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ (1 / c) * ε_LWE := mul_le_mul_of_nonneg_left hGameRaw (by positivity)
      _ ≤ (2 : ℝ) ^ (red.multLossLog2.hi : ℝ) * ε_LWE := mul_le_mul_of_nonneg_right hinvLe hε
  have hMain := translateSecurityBitsRenyi_conditional_tailcut_closed
    (S := Finset.univ) (G := G_supp) (E := E) red lweTargetBits orderA prec
    hGuard hOrder hGsuppSubU (fun x _ => hP0 x) hQcondPos hTailcutG hSumPG hε hLwe hGameG
  have hSumEG : ∑ x ∈ E ∩ G, P_LWR x = ∑ x ∈ E ∩ G_supp, P_LWR x := by
    symm
    refine Finset.sum_subset (Finset.inter_subset_inter_left hGsuppSubG) ?_
    intro x hxEG hxNot
    have hxG : x ∈ G := (Finset.mem_inter.mp hxEG).2
    have hnotPos : ¬ 0 < P_LWR x := by
      intro hpos
      exact hxNot (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxEG).1, Finset.mem_filter.mpr ⟨hxG, hpos⟩⟩)
    exact le_antisymm (not_lt.mp hnotPos) (hP0 x)
  have hBadTail : ∑ x ∈ Finset.univ \ G_supp, P_LWR x ≤ (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) := by
    have hEqBad : ∑ x ∈ Finset.univ \ G_supp, P_LWR x = ∑ x ∈ Finset.univ \ G, P_LWR x := by
      symm
      refine Finset.sum_subset (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hGsuppSubG) ?_
      intro x hxSdiff hxNot
      have hxG : x ∈ G := by
        by_contra hnotG
        exact hxNot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnotG⟩)
      have hnotPos : ¬ 0 < P_LWR x := by
        intro hpos
        exact (Finset.mem_sdiff.mp hxSdiff).2 (Finset.mem_filter.mpr ⟨hxG, hpos⟩)
      exact le_antisymm (not_lt.mp hnotPos) (hP0 x)
    rw [hEqBad, hBadMass]
    have hνφ0 : 0 ≤ ∑ x : ZMod q, lwrConvolvedErrorPMF lwr.offset ψ x * if ¬ IsUnit x then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (lwrConvolvedErrorPMF_nonneg lwr.offset hψ0 x) (by split_ifs <;> norm_num)
    exact le_trans (pow_le_pow_left₀ hνφ0 hnuPhi n) hstat
  refine ⟨by rw [hSumEG]; exact hMain.1, hMain.2 (Finset.subset_univ E) hBadTail⟩

/-- **Zero-Hypothesis Concrete Conditional Good-Subspace Rényi PMF Transfer for Theorem 5.2
(`reduceLWR_shortSecret_renyi_pmf_transfer_closed`)**:
For default `lwr.xs = none` and `2 ≤ lwr.q / lwr.p`, discharges `hmatch`, `hnuXiPos`, `hnuXiLt1`,
and `hnuPhi` AUTOMATICALLY via `shortSecretNonUnitUpper_none_sound`, matching
`reduceLWR_oneUnknown_renyi_pmf_transfer_closed` and
`reduceLWR_moduleOneUnknown_two_pow_renyi_pmf_transfer_closed`! -/
theorem reduceLWR_shortSecret_renyi_pmf_transfer_closed
    {lwr : LWRParams} {m g prec : ℕ} {lweTargetBits orderA : ℚ}
    [NeZero ((lwr.q / lwr.p) * lwr.p)] [NeZero lwr.p]
    [DecidablePred (IsUnit : ZMod ((lwr.q / lwr.p) * lwr.p) → Prop)]
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hdvd : lwr.q % lwr.p = 0) (hk2 : 2 ≤ lwr.q / lwr.p)
    (hpp : LWR.isPrimePower lwr.q = true)
    (hn2 : 2 ≤ lwr.n) (hg1 : 1 ≤ g) (hxsNone : lwr.xs = none)
    (hOrder : 1 < orderA)
    (ψ : ZMod ((lwr.q / lwr.p) * lwr.p) → ℝ)
    (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : ZMod ((lwr.q / lwr.p) * lwr.p), ψ e' = 1)
    {ε_LWE : ℝ} (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset ((Fin ((lwr.n - 1) + 1) → ZMod ((lwr.q / lwr.p) * lwr.p)) ×
      Matrix (Fin m) (Fin ((lwr.n - 1) + 1)) (ZMod ((lwr.q / lwr.p) * lwr.p)) ×
      (Fin m → ZMod lwr.p))) :
    let n := lwr.n - 1
    let k := lwr.q / lwr.p
    let q := k * lwr.p
    let red := LWR.reduceLWR lwr (.shortSecret g) prec
    let Ω := (Fin (n + 1) → ZMod q) × Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin m → ZMod lwr.p)
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin n, IsUnit (x.1 (Fin.castSucc j)))
    let P_LWR : Ω → ℝ := lwrShortSecretRealPMF lwr.offset ψ
    let Q_sim : Ω → ℝ := lwrShortSecretSimPMF hg1 lwr.offset ψ
    (∑ x ∈ E ∩ G, Q_sim x ≤ ε_LWE) →
    ((∑ x ∈ E ∩ G, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) ∧
    ((∑ x ∈ E, P_LWR x) ≤
      (2 : ℝ) ^ (-(red.statFloorLo : ℝ)) +
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec).lo : ℝ))) := by
  have hpPos : 0 < lwr.p := by omega
  have hq2 : 2 ≤ lwr.q := le_trans hp2 hpq
  have hr2 : 2 ≤ LWR.smallestPrimeFactor lwr.q := smallestPrimeFactor_ge_two hq2
  have hqEq : (lwr.q / lwr.p) * lwr.p = lwr.q := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)
  have hppNat : IsPrimePow ((lwr.q / lwr.p) * lwr.p) := by
    rw [hqEq]; exact (isPrimePower_iff_isPrimePow lwr.q).mp hpp
  have hnuEqHalf : LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs = 1 / 2 := by
    unfold LWR.shortSecretNonUnitUpper
    rw [ite_eq_right (show ¬ LWR.smallestPrimeFactor lwr.q < 2 by omega), hxsNone]
    simp [hk2]
  have hnuXiPos : (0 : ℚ) < LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs := by
    rw [hnuEqHalf]; norm_num
  have hnuXiLt1 : LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs < 1 := by
    rw [hnuEqHalf]; norm_num
  have hnuPhi :
      (∑ x : ZMod ((lwr.q / lwr.p) * lwr.p),
        lwrConvolvedErrorPMF lwr.offset ψ x * if ¬ IsUnit x then (1 : ℝ) else 0) ≤
      (LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs : ℝ) := by
    have h1 := lwrPmfEx_convolvedError lwr.offset ψ
      (fun x : ZMod ((lwr.q / lwr.p) * lwr.p) => if ¬ IsUnit x then (1 : ℝ) else 0)
    have h2 := shortSecretNonUnitUpper_none_sound (q := (lwr.q / lwr.p) * lwr.p) (n := lwr.n)
      (k := lwr.q / lwr.p) (p := lwr.p) rfl hppNat hk2 hpPos lwr.offset ψ hψ0 hψ1
    have h3 : LWR.shortSecretNonUnitUpper ((lwr.q / lwr.p) * lwr.p) lwr.n (lwr.q / lwr.p) none =
        LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs := by
      rw [hqEq, hxsNone]
    rw [h3] at h2
    change lwrPmfEx (lwrConvolvedErrorPMF lwr.offset ψ) (fun x => if ¬ IsUnit x then (1 : ℝ) else 0) ≤ _
    rw [h1]
    unfold lwrUnifEx lwrPmfEx
    simpa only [Fintype.card_fin] using h2
  have hmatch : lwr.shortSecretMatchesError prec = true := by
    simp [LWRParams.shortSecretMatchesError, hxsNone]
  exact reduceLWR_shortSecret_general_renyi_pmf_transfer_closed
    hp2 hpq hdvd hk2 hpp hn2 hg1 hmatch hnuXiPos hnuXiLt1 hOrder ψ hψ0 hψ1 hnuPhi hε hLwe E

/-! #### 8. Proposition 6.1 (`000062-lwr-from-lwe`): Few-More-Unknowns Finite-PMF Game-Hybrid Reduction -/

/-- Modular projection of a narrow integer PMF `ψ : Fin (2 * η + 1) → ℝ` supported on `[-η, η]`
to `ZMod q` (`i : Fin (2 * η + 1)` represents integer `(i.val : ℤ) - η`). -/
def lwrNarrowModPMF {q η : ℕ} (ψ : Fin (2 * η + 1) → ℝ) (x : ZMod q) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * η + 1) =>
    (((i.val : ℤ) - (η : ℤ) : ℤ) : ZMod q) = x), ψ i

private theorem lwrNarrowModPMF_nonneg {q η : ℕ} {ψ : Fin (2 * η + 1) → ℝ}
    (hψ0 : ∀ i, 0 ≤ ψ i) (x : ZMod q) : 0 ≤ lwrNarrowModPMF ψ x :=
  Finset.sum_nonneg fun i _ => hψ0 i

private theorem lwrNarrowModPMF_sum_eq_one {q η : ℕ} [NeZero q] {ψ : Fin (2 * η + 1) → ℝ}
    (hψ1 : ∑ i : Fin (2 * η + 1), ψ i = 1) :
    ∑ x : ZMod q, lwrNarrowModPMF ψ x = 1 := by
  unfold lwrNarrowModPMF
  rw [Finset.sum_fiberwise_of_maps_to (g := fun i : Fin (2 * η + 1) => (((i.val : ℤ) - (η : ℤ) : ℤ) : ZMod q))
    (fun _ _ => Finset.mem_univ _), hψ1]

private theorem lwrPmfEx_narrowMod {q η : ℕ} [NeZero q] (ψ : Fin (2 * η + 1) → ℝ) (F : ZMod q → ℝ) :
    lwrPmfEx (lwrNarrowModPMF ψ) F =
      ∑ i : Fin (2 * η + 1), ψ i * F (((i.val : ℤ) - (η : ℤ) : ℤ) : ZMod q) := by
  unfold lwrPmfEx lwrNarrowModPMF
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun i : Fin (2 * η + 1) => (((i.val : ℤ) - (η : ℤ) : ℤ) : ZMod q))
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- Bernoulli coin PMF on `Bool`: `true` with weight `p`, `false` with weight `1 - p`. -/
def lwrCoinPMF (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private theorem lwrCoinPMF_sum_eq_one (p : ℝ) : ∑ b : Bool, lwrCoinPMF p b = 1 := by
  simp [lwrCoinPMF]

/-- Number of `true` entries in `marks : Fin m → Bool`. -/
def lwrMarkCount {m : ℕ} (marks : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin m => marks i = true).card

private theorem lwrPmfEx_iid_coin_tail {m J : ℕ} (p : ℝ) :
    lwrPmfEx (lwrIidPMF (lwrCoinPMF p)) (fun marks : Fin m → Bool =>
      if J < lwrMarkCount marks then (1 : ℝ) else 0) =
    ∑ j ∈ Finset.Icc (J + 1) m, binomPmfReal m p j := by
  unfold lwrPmfEx
  have hmaps : ∀ marks ∈ (Finset.univ : Finset (Fin m → Bool)),
      lwrMarkCount marks ∈ Finset.range (m + 1) := by
    intro marks _
    rw [Finset.mem_range]
    have hle : lwrMarkCount marks ≤ m := by
      unfold lwrMarkCount
      calc (Finset.univ.filter fun i : Fin m => marks i = true).card
          ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = m := by simp
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ j ∈ Finset.range (m + 1),
      ∑ marks ∈ Finset.univ.filter (fun marks : Fin m → Bool => lwrMarkCount marks = j),
        lwrIidPMF (lwrCoinPMF p) marks * (if J < lwrMarkCount marks then (1 : ℝ) else 0) =
      (if J < j then (1 : ℝ) else 0) * binomPmfReal m p j := by
    intro j hj
    have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hval : ∀ marks ∈ Finset.univ.filter (fun marks : Fin m → Bool => lwrMarkCount marks = j),
        lwrIidPMF (lwrCoinPMF p) marks * (if J < lwrMarkCount marks then (1 : ℝ) else 0) =
        (if J < j then (1 : ℝ) else 0) * (p ^ j * (1 - p) ^ (m - j)) := by
      intro marks hm
      have hcnt : lwrMarkCount marks = j := (Finset.mem_filter.mp hm).2
      rw [hcnt, mul_comm]
      congr 1
      unfold lwrIidPMF lwrCoinPMF
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => marks i = true)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin m => marks i = true),
          (if marks i = true then p else 1 - p) = p ^ j := by
        have hcongr : ∏ i ∈ Finset.univ.filter (fun i : Fin m => marks i = true),
            (if marks i = true then p else 1 - p) =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin m => marks i = true), p :=
          Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        rw [hcongr, Finset.prod_const]; exact congrArg (p ^ ·) hcnt
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ marks i = true),
          (if marks i = true then p else 1 - p) = (1 - p) ^ (m - j) := by
        have hcongr : ∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ marks i = true),
            (if marks i = true then p else 1 - p) =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin m => ¬ marks i = true), (1 - p) :=
          Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        have hcardC : (Finset.univ.filter (fun i : Fin m => ¬ marks i = true)).card = m - j := by
          have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
            (p := fun i : Fin m => marks i = true)
          have htot : (Finset.univ : Finset (Fin m)).card = m := by simp
          unfold lwrMarkCount at hcnt; omega
        rw [hcongr, Finset.prod_const, hcardC]
      rw [h1, h2]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    have hcardFiber : (Finset.univ.filter (fun marks : Fin m → Bool => lwrMarkCount marks = j)).card =
        Nat.choose m j := by
      have hbij : (Finset.univ.filter (fun marks : Fin m → Bool => lwrMarkCount marks = j)).card =
          ((Finset.univ : Finset (Fin m)).powersetCard j).card := by
        refine Finset.card_nbij' (fun marks => Finset.univ.filter (fun i : Fin m => marks i = true))
          (fun S i => decide (i ∈ S)) ?_ ?_ ?_ ?_
        · intro marks hm
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          exact ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).2⟩
        · intro S hS
          rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          unfold lwrMarkCount
          have hfilt : Finset.univ.filter (fun i : Fin m => decide (i ∈ S) = true) = S := by
            ext i; simp
          rw [hfilt, hS.2]
        · intro marks _
          funext i; by_cases h : marks i = true <;> simp [h]
        · intro S _
          ext i; simp
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcardFiber]; unfold binomPmfReal; ring
  rw [Finset.sum_congr rfl hfiber]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (fun j => J < j)]
  have hzero : ∑ j ∈ (Finset.range (m + 1)).filter (fun j => ¬ J < j),
      (if J < j then (1 : ℝ) else 0) * binomPmfReal m p j = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
  have hfilt : (Finset.range (m + 1)).filter (fun j => J < j) = Finset.Icc (J + 1) m := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hzero, add_zero, hfilt]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjGt : J < j := by have := (Finset.mem_Icc.mp hj).1; omega
  simp [hjGt]

/-- Queue-swapping permutation for `widen_errors` (`Corners.lean`): swaps each marked entry with the
front of the queue and pushes the displaced entry onto the back. -/
def lwrSwapMarked {α : Type*} {J : ℕ} :
    {m : ℕ} → (Fin m → Bool) → (Fin m → α) → (Fin (J + 1) → α) → Fin m → α
  | 0, _, x, _ => x
  | _ + 1, marks, x, queue =>
      Fin.cons (if marks 0 then queue 0 else x 0)
        (lwrSwapMarked (Fin.tail marks) (Fin.tail x)
          (if marks 0 then Fin.snoc (Fin.tail queue) (x 0) else queue))

/-- Product PMF over heterogeneous coordinate laws `ρ : ι → α → ℝ`. -/
def lwrPiPMF {ι α : Type*} [Fintype ι] (ρ : ι → α → ℝ) (v : ι → α) : ℝ :=
  ∏ i : ι, ρ i (v i)

private theorem lwrPmfEx_pi_cons {m : ℕ} {α : Type*} [Fintype α]
    (ρ : Fin (m + 1) → α → ℝ) (F : (Fin (m + 1) → α) → ℝ) :
    lwrPmfEx (lwrPiPMF ρ) F =
      lwrPmfEx (ρ 0) (fun a => lwrPmfEx (lwrPiPMF (Fin.tail ρ)) (fun v => F (Fin.cons a v))) := by
  unfold lwrPmfEx lwrPiPMF
  let consEquiv : α × (Fin m → α) ≃ (Fin (m + 1) → α) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun v => (v 0, Fin.tail v)
      left_inv := fun ⟨a, v⟩ => Prod.ext rfl (by ext i; simp [Fin.tail])
      right_inv := fun v => Fin.cons_self_tail v }
  rw [← Fintype.sum_equiv consEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
  ring

private theorem lwrPmfEx_pi_snoc {m : ℕ} {α : Type*} [Fintype α]
    (ρ : Fin (m + 1) → α → ℝ) (F : (Fin (m + 1) → α) → ℝ) :
    lwrPmfEx (lwrPiPMF ρ) F =
      lwrPmfEx (lwrPiPMF (fun j : Fin m => ρ j.castSucc))
        (fun v => lwrPmfEx (ρ (Fin.last m)) (fun a => F (Fin.snoc v a))) := by
  unfold lwrPmfEx lwrPiPMF
  let snocEquiv : (Fin m → α) × α ≃ (Fin (m + 1) → α) :=
    { toFun := fun p => Fin.snoc (α := fun _ => α) p.1 p.2
      invFun := fun v => (fun j => v j.castSucc, v (Fin.last m))
      left_inv := fun ⟨v, a⟩ => Prod.ext (funext fun j => by simp) (by simp)
      right_inv := fun v => funext fun l => Fin.lastCases (by simp) (fun j => by simp) l }
  rw [← Fintype.sum_equiv snocEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ring

private theorem lwrPmfEx_swapMarked {m J : ℕ} {α : Type*} [Fintype α]
    (μ μ₀ : α → ℝ) (_hμ1 : ∑ x : α, μ x = 1) (_hμ₀1 : ∑ x : α, μ₀ x = 1)
    (marks : Fin m → Bool) (ρ : ℕ → α → ℝ)
    (hρ1 : ∀ j, ∑ x : α, ρ j x = 1)
    (hfresh : ∀ j < lwrMarkCount marks, ρ j = μ₀)
    (hdisplaced : ∀ j > J, ρ j = μ) (F : (Fin m → α) → ℝ) :
    lwrPmfEx (lwrIidPMF μ) (fun x : Fin m → α =>
      lwrPmfEx (lwrPiPMF (fun j : Fin (J + 1) => ρ j.val)) (fun queue =>
        F (lwrSwapMarked marks x queue))) =
    lwrPmfEx (lwrPiPMF (fun i : Fin m => if marks i then μ₀ else μ)) F := by
  induction m generalizing ρ with
  | zero =>
    unfold lwrPmfEx lwrIidPMF lwrPiPMF lwrSwapMarked
    have hpiSum : ∑ queue : Fin (J + 1) → α, ∏ j : Fin (J + 1), ρ j.val (queue j) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun j _ => hρ1 j.val
    have hcard0 : ∀ x : Fin 0 → α, x = Fin.elim0 := fun x => funext fun i => i.elim0
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, ← Finset.sum_mul, hpiSum]
    simp [hcard0]
  | succ m ih =>
    have hcnt : lwrMarkCount marks = (if marks 0 then 1 else 0) + lwrMarkCount (Fin.tail marks) := by
      unfold lwrMarkCount
      simp only [Finset.card_filter]
      exact Fin.sum_univ_succ _
    have hpiIid : lwrIidPMF (ι := Fin (m + 1)) μ = lwrPiPMF (fun _ : Fin (m + 1) => μ) := rfl
    rw [hpiIid, lwrPmfEx_pi_cons, lwrPmfEx_pi_cons]
    have htailIid : lwrPiPMF (Fin.tail (fun _ : Fin (m + 1) => μ)) = lwrIidPMF (ι := Fin m) μ := rfl
    rw [htailIid]
    by_cases hm0 : marks 0 = true
    · have hcnt' : lwrMarkCount marks = 1 + lwrMarkCount (Fin.tail marks) := by simpa [hm0] using hcnt
      simp only [hm0, ↓reduceIte, lwrSwapMarked, Fin.cons_zero, Fin.tail_cons]
      have hrest := ih (Fin.tail marks) (fun j => ρ (j + 1)) (fun j => hρ1 (j + 1))
        (fun j hj => hfresh (j + 1) (by omega))
        (fun j hj => hdisplaced (j + 1) (by omega))
      have h0eq : ρ 0 = μ₀ := hfresh 0 (by omega)
      have hJ1eq : ρ (J + 1) = μ := hdisplaced (J + 1) (by omega)
      -- Split `queue` via `lwrPmfEx_pi_cons` (`b = queue 0`, `qTail = Fin.tail queue`) and commute `(a, b)`!
      have hstep : ∀ a : α,
          lwrPmfEx (lwrIidPMF μ) (fun x : Fin m → α =>
            lwrPmfEx (lwrPiPMF (fun j : Fin (J + 1) => ρ j.val)) (fun queue =>
              F (Fin.cons (queue 0) (lwrSwapMarked (Fin.tail marks) x (Fin.snoc (Fin.tail queue) a))))) =
          lwrPmfEx μ₀ (fun b : α =>
            lwrPmfEx (lwrIidPMF μ) (fun x : Fin m → α =>
              lwrPmfEx (lwrPiPMF (fun j : Fin J => ρ (j.val + 1))) (fun qTail =>
                F (Fin.cons b (lwrSwapMarked (Fin.tail marks) x (Fin.snoc qTail a)))))) := by
        intro a
        have hq : ∀ x : Fin m → α,
            lwrPmfEx (lwrPiPMF (fun j : Fin (J + 1) => ρ j.val)) (fun queue =>
              F (Fin.cons (queue 0) (lwrSwapMarked (Fin.tail marks) x (Fin.snoc (Fin.tail queue) a)))) =
            lwrPmfEx μ₀ (fun b : α =>
              lwrPmfEx (lwrPiPMF (fun j : Fin J => ρ (j.val + 1))) (fun qTail =>
                F (Fin.cons b (lwrSwapMarked (Fin.tail marks) x (Fin.snoc qTail a))))) := by
          intro x
          rw [lwrPmfEx_pi_cons]
          simp only [Fin.val_zero, h0eq, Fin.cons_zero]
          rfl
        simp_rw [hq]
        unfold lwrPmfEx
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun qTail _ => by ring
      simp_rw [hstep]
      -- Now commute `a` inside `b` and `x` and `qTail`, then absorb `(qTail, a)` via `lwrPmfEx_pi_snoc`!
      have hcommAB :
          lwrPmfEx μ (fun a : α =>
            lwrPmfEx μ₀ (fun b : α =>
              lwrPmfEx (lwrIidPMF μ) (fun x : Fin m → α =>
                lwrPmfEx (lwrPiPMF (fun j : Fin J => ρ (j.val + 1))) (fun qTail =>
                  F (Fin.cons b (lwrSwapMarked (Fin.tail marks) x (Fin.snoc qTail a))))))) =
          lwrPmfEx μ₀ (fun b : α =>
            lwrPmfEx (lwrIidPMF μ) (fun x : Fin m → α =>
              lwrPmfEx (lwrPiPMF (fun j : Fin J => ρ (j.val + 1))) (fun qTail =>
                lwrPmfEx μ (fun a : α =>
                  F (Fin.cons b (lwrSwapMarked (Fin.tail marks) x (Fin.snoc qTail a))))))) := by
        unfold lwrPmfEx
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qTail _ => ?_
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hcommAB]
      refine Finset.sum_congr rfl fun b _ => congrArg (μ₀ b * ·) ?_
      have hsnoc : ∀ x : Fin m → α,
          lwrPmfEx (lwrPiPMF (fun j : Fin J => ρ (j.val + 1))) (fun qTail =>
            lwrPmfEx μ (fun a : α =>
              F (Fin.cons b (lwrSwapMarked (Fin.tail marks) x (Fin.snoc qTail a))))) =
          lwrPmfEx (lwrPiPMF (fun j : Fin (J + 1) => ρ (j.val + 1))) (fun queue =>
            F (Fin.cons b (lwrSwapMarked (Fin.tail marks) x queue))) := by
        intro x
        rw [lwrPmfEx_pi_snoc (fun j : Fin (J + 1) => ρ (j.val + 1))]
        simp only [Fin.val_castSucc, Fin.val_last, hJ1eq]
      simp_rw [hsnoc]
      exact hrest (fun y => F (Fin.cons b y))
    · simp only [hm0, lwrSwapMarked, Fin.cons_zero, Fin.tail_cons] at hcnt ⊢
      refine Finset.sum_congr rfl fun a _ => congrArg (μ a * ·) ?_
      exact ih (Fin.tail marks) ρ hρ1 (fun j hj => hfresh j (by omega)) hdisplaced (fun y => F (Fin.cons a y))

def lwrFromCols {α β γ R : Type*} (P : Matrix α β R) (A : Matrix α γ R) :
    Matrix α (β ⊕ γ) R :=
  Matrix.of fun i => Sum.elim (P i) (A i)

private theorem lwrFromCols_mulVec {α β γ R : Type*} [Fintype β] [Fintype γ] [Semiring R]
    (P : Matrix α β R) (A : Matrix α γ R) (t : β → R) (s : γ → R) :
    lwrFromCols P A *ᵥ Sum.elim t s = P *ᵥ t + A *ᵥ s := by
  ext i
  simp [lwrFromCols, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- **Step 1 of Proposition 6.1 (Lemma 8.1, `ErrorFree.lean`)**:
Buying `J` error-free samples using `J` extra unknowns (`Fin J ⊕ Fin n`) with total additive loss
`2 * J * ν(q)^{n - J + 1}` (`J * ν(q)^{n - J + 1}` on real, `J * ν(q)^{n - J + 1}` on uniform). -/
private theorem lwr_error_free_pmf_step {m n J q : ℕ} [NeZero q]
    (hJn : J ≤ n)
    (χ : (Fin m → ZMod q) → ℝ) (hχ0 : ∀ e, 0 ≤ χ e) (hχ1 : ∑ e : Fin m → ZMod q, χ e = 1)
    (D₂ : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) → (Fin m → ZMod q) →
      Matrix (Fin J) (Fin J ⊕ Fin n) (ZMod q) → (Fin J → ZMod q) → ℝ)
    (hD0 : ∀ A b Z h, 0 ≤ D₂ A b Z h) (hD1 : ∀ A b Z h, D₂ A b Z h ≤ 1) :
    let basis (X : Matrix (Fin J) (Fin n) (ZMod q)) (Y : Matrix (Fin n) (Fin J) (ZMod q)) :
        Matrix (Fin J ⊕ Fin n) (Fin J ⊕ Fin n) (ZMod q) :=
      Matrix.fromBlocks (1 + X * Y) X Y 1
    let D_red (A : Matrix (Fin m) (Fin n) (ZMod q)) (b : Fin m → ZMod q) : ℝ :=
      lwrUnifEx (fun X : Matrix (Fin J) (Fin n) (ZMod q) =>
        lwrUnifEx (fun Y : Matrix (Fin n) (Fin J) (ZMod q) =>
          lwrUnifEx (fun P : Matrix (Fin m) (Fin J) (ZMod q) =>
            lwrUnifEx (fun t : Fin J → ZMod q =>
              D₂ (lwrFromCols P A * basis X Y) (P *ᵥ t + b)
                ((basis X Y).submatrix Sum.inl id) t))))
    let Exp_Two_Real : ℝ :=
      lwrUnifEx (fun s' : Fin J ⊕ Fin n → ZMod q =>
        lwrUnifEx (fun A' : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
          lwrPmfEx χ (fun e : Fin m → ZMod q =>
            lwrUnifEx (fun Z : Matrix (Fin J) (Fin J ⊕ Fin n) (ZMod q) =>
              D₂ A' (A' *ᵥ s' + e) Z (Z *ᵥ s')))))
    let Exp_Two_Unif : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
        lwrUnifEx (fun b' : Fin m → ZMod q =>
          lwrUnifEx (fun Z : Matrix (Fin J) (Fin J ⊕ Fin n) (ZMod q) =>
            lwrUnifEx (fun t : Fin J → ZMod q => D₂ A' b' Z t))))
    let Exp_LWE_Real : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
        lwrUnifEx (fun s : Fin n → ZMod q =>
          lwrPmfEx χ (fun e : Fin m → ZMod q => D_red A (A *ᵥ s + e))))
    let Exp_LWE_Unif : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
        lwrUnifEx (fun b : Fin m → ZMod q => D_red A b))
    (∀ A b, 0 ≤ D_red A b ∧ D_red A b ≤ 1) ∧
    |Exp_Two_Real - Exp_LWE_Real| ≤ (J : ℝ) * (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ (n - J + 1) ∧
    |Exp_Two_Unif - Exp_LWE_Unif| ≤ (J : ℝ) * (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ (n - J + 1) := by
  intro basis D_red Exp_Two_Real Exp_Two_Unif Exp_LWE_Real Exp_LWE_Unif
  have hDred01 : ∀ A b, 0 ≤ D_red A b ∧ D_red A b ≤ 1 := fun A b =>
    ⟨lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ =>
        lwrUnifEx_nonneg fun _ => hD0 _ _ _ _,
     lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ =>
        lwrUnifEx_le_const fun _ => hD1 _ _ _ _⟩
  -- Every `basis X Y` has an explicit two-sided inverse!
  have hbasisInv : ∀ X Y,
      basis X Y * Matrix.fromBlocks (1 : Matrix (Fin J) (Fin J) (ZMod q)) (-X) (-Y) (1 + Y * X) = 1 ∧
      Matrix.fromBlocks (1 : Matrix (Fin J) (Fin J) (ZMod q)) (-X) (-Y) (1 + Y * X) * basis X Y = 1 := by
    intro X Y
    constructor
    · simp only [basis, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      rw [← Matrix.fromBlocks_one]
      congr 1 <;> abel
    · simp only [basis, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
        Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      rw [← Matrix.fromBlocks_one]
      congr 1 <;> abel
  -- Key bijection for fixed `M = basis X Y` (`addExact_real` & `addExact_random`!):
  let hfromColsEquiv :
      (Matrix (Fin m) (Fin J) (ZMod q) × Matrix (Fin m) (Fin n) (ZMod q)) ≃
      Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) :=
    { toFun := fun p => lwrFromCols p.1 p.2
      invFun := fun A => (A.submatrix id Sum.inl, A.submatrix id Sum.inr)
      left_inv := fun ⟨P, A⟩ => Prod.ext (by ext i j; simp [lwrFromCols]) (by ext i j; simp [lwrFromCols])
      right_inv := fun A => by ext i l; cases l <;> simp [lwrFromCols] }
  let hsumElimEquiv : ((Fin J → ZMod q) × (Fin n → ZMod q)) ≃ (Fin J ⊕ Fin n → ZMod q) :=
    { toFun := fun p => Sum.elim p.1 p.2
      invFun := fun u => (u ∘ Sum.inl, u ∘ Sum.inr)
      left_inv := fun ⟨t, s⟩ => Prod.ext rfl rfl
      right_inv := fun u => funext fun l => by cases l <;> rfl }
  have hExactRealForM : ∀ (X : Matrix (Fin J) (Fin n) (ZMod q)) (Y : Matrix (Fin n) (Fin J) (ZMod q)),
      let M := basis X Y
      lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
        lwrUnifEx (fun s : Fin n → ZMod q =>
          lwrPmfEx χ (fun e : Fin m → ZMod q =>
            lwrUnifEx (fun P : Matrix (Fin m) (Fin J) (ZMod q) =>
              lwrUnifEx (fun t : Fin J → ZMod q =>
                D₂ (lwrFromCols P A * M) (P *ᵥ t + (A *ᵥ s + e)) (M.submatrix Sum.inl id) t))))) =
      lwrUnifEx (fun s' : Fin J ⊕ Fin n → ZMod q =>
        lwrUnifEx (fun A' : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
          lwrPmfEx χ (fun e : Fin m → ZMod q =>
            D₂ A' (A' *ᵥ s' + e) (M.submatrix Sum.inl id) ((M.submatrix Sum.inl id) *ᵥ s')))) := by
    intro X Y M
    set Minv := Matrix.fromBlocks (1 : Matrix (Fin J) (Fin J) (ZMod q)) (-X) (-Y) (1 + Y * X)
    have hMmul : M * Minv = 1 := (hbasisInv X Y).1
    have hMinvM : Minv * M = 1 := (hbasisInv X Y).2
    have h1 : lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
        lwrUnifEx (fun s : Fin n → ZMod q =>
          lwrPmfEx χ (fun e : Fin m → ZMod q =>
            lwrUnifEx (fun P : Matrix (Fin m) (Fin J) (ZMod q) =>
              lwrUnifEx (fun t : Fin J → ZMod q =>
                D₂ (lwrFromCols P A * M) (P *ᵥ t + (A *ᵥ s + e)) (M.submatrix Sum.inl id) t))))) =
        lwrUnifEx (fun t : Fin J → ZMod q =>
          lwrUnifEx (fun s : Fin n → ZMod q =>
            lwrUnifEx (fun P : Matrix (Fin m) (Fin J) (ZMod q) =>
              lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
                lwrPmfEx χ (fun e : Fin m → ZMod q =>
                  D₂ (lwrFromCols P A * M) (lwrFromCols P A *ᵥ Sum.elim t s + e)
                    (M.submatrix Sum.inl id) t))))) := by
      have hcommE : ∀ (A : Matrix (Fin m) (Fin n) (ZMod q)) (s : Fin n → ZMod q),
          lwrPmfEx χ (fun e => lwrUnifEx (fun P => lwrUnifEx (fun t =>
            D₂ (lwrFromCols P A * M) (P *ᵥ t + (A *ᵥ s + e)) (M.submatrix Sum.inl id) t))) =
          lwrUnifEx (fun P => lwrUnifEx (fun t => lwrPmfEx χ (fun e =>
            D₂ (lwrFromCols P A * M) (lwrFromCols P A *ᵥ Sum.elim t s + e)
              (M.submatrix Sum.inl id) t))) := by
        intro A s
        rw [← lwrUnifEx_pmfEx_comm]
        refine congrArg lwrUnifEx (funext fun P => ?_)
        rw [← lwrUnifEx_pmfEx_comm]
        refine congrArg lwrUnifEx (funext fun t => Finset.sum_congr rfl fun e _ => ?_)
        congr 1
        dsimp only
        rw [lwrFromCols_mulVec, add_assoc]
      simp_rw [hcommE]
      rw [lwrUnifEx_comm]
      refine Eq.trans (congrArg lwrUnifEx (funext fun s => ?_)) (lwrUnifEx_comm _)
      rw [lwrUnifEx_comm]
      refine Eq.trans (congrArg lwrUnifEx (funext fun P => lwrUnifEx_comm _)) (lwrUnifEx_comm _)
    rw [h1]
    have hjoinPA : ∀ (t : Fin J → ZMod q) (s : Fin n → ZMod q),
        lwrUnifEx (fun P : Matrix (Fin m) (Fin J) (ZMod q) =>
          lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
            lwrPmfEx χ (fun e : Fin m → ZMod q =>
              D₂ (lwrFromCols P A * M) (lwrFromCols P A *ᵥ Sum.elim t s + e)
                (M.submatrix Sum.inl id) t))) =
        lwrUnifEx (fun Afull : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
          lwrPmfEx χ (fun e : Fin m → ZMod q =>
            D₂ (Afull * M) (Afull *ᵥ Sum.elim t s + e) (M.submatrix Sum.inl id) t)) := by
      intro t s
      rw [← lwrUnifEx_prod]
      exact lwrUnifEx_bijective hfromColsEquiv hfromColsEquiv.bijective
        (fun Afull => lwrPmfEx χ (fun e => D₂ (Afull * M) (Afull *ᵥ Sum.elim t s + e) (M.submatrix Sum.inl id) t))
    simp_rw [hjoinPA]
    rw [← lwrUnifEx_prod]
    have hjoinTS : lwrUnifEx (fun ts : (Fin J → ZMod q) × (Fin n → ZMod q) =>
        lwrUnifEx (fun Afull : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
          lwrPmfEx χ (fun e : Fin m → ZMod q =>
            D₂ (Afull * M) (Afull *ᵥ Sum.elim ts.1 ts.2 + e) (M.submatrix Sum.inl id) ts.1))) =
        lwrUnifEx (fun u : Fin J ⊕ Fin n → ZMod q =>
          lwrUnifEx (fun Afull : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
            lwrPmfEx χ (fun e : Fin m → ZMod q =>
              D₂ (Afull * M) (Afull *ᵥ u + e) (M.submatrix Sum.inl id) (u ∘ Sum.inl)))) := by
      have harg : (fun ts : (Fin J → ZMod q) × (Fin n → ZMod q) =>
          lwrUnifEx (fun Afull : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
            lwrPmfEx χ (fun e : Fin m → ZMod q =>
              D₂ (Afull * M) (Afull *ᵥ Sum.elim ts.1 ts.2 + e) (M.submatrix Sum.inl id) ts.1))) =
          (fun ts : (Fin J → ZMod q) × (Fin n → ZMod q) =>
          lwrUnifEx (fun Afull : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
            lwrPmfEx χ (fun e : Fin m → ZMod q =>
              D₂ (Afull * M) (Afull *ᵥ hsumElimEquiv ts + e) (M.submatrix Sum.inl id) (hsumElimEquiv ts ∘ Sum.inl)))) := rfl
      rw [harg]
      exact lwrUnifEx_bijective hsumElimEquiv hsumElimEquiv.bijective
        (fun u : Fin J ⊕ Fin n → ZMod q =>
          lwrUnifEx (fun Afull : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
            lwrPmfEx χ (fun e : Fin m → ZMod q =>
              D₂ (Afull * M) (Afull *ᵥ u + e) (M.submatrix Sum.inl id) (u ∘ Sum.inl))))
    rw [hjoinTS]
    have hmulVecBij : Function.Bijective (fun s' : Fin J ⊕ Fin n → ZMod q => M *ᵥ s') :=
      ⟨Function.LeftInverse.injective (g := (Minv *ᵥ ·)) (fun s' => by dsimp only; rw [Matrix.mulVec_mulVec, hMinvM, Matrix.one_mulVec]),
       fun u => ⟨Minv *ᵥ u, by dsimp only; rw [Matrix.mulVec_mulVec, hMmul, Matrix.one_mulVec]⟩⟩
    rw [← lwrUnifEx_bijective _ hmulVecBij]
    refine congrArg lwrUnifEx (funext fun s' => ?_)
    have hmulMatBij : Function.Bijective (fun Afull : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) => Afull * M) :=
      ⟨Function.LeftInverse.injective (g := (· * Minv)) (fun A => by dsimp only; rw [Matrix.mul_assoc, hMmul, Matrix.mul_one]),
       fun A' => ⟨A' * Minv, by dsimp only; rw [Matrix.mul_assoc, hMinvM, Matrix.mul_one]⟩⟩
    have htop : (M *ᵥ s') ∘ Sum.inl = (M.submatrix Sum.inl id) *ᵥ s' := by
      ext i; simp [Matrix.mulVec, dotProduct]
    have hrewrite : (fun Afull : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
        lwrPmfEx χ (fun e : Fin m → ZMod q => D₂ (Afull * M) (Afull *ᵥ (M *ᵥ s') + e) (M.submatrix Sum.inl id) ((M *ᵥ s') ∘ Sum.inl))) =
        (fun Afull : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
        lwrPmfEx χ (fun e : Fin m → ZMod q => D₂ (Afull * M) ((Afull * M) *ᵥ s' + e) (M.submatrix Sum.inl id) ((M.submatrix Sum.inl id) *ᵥ s'))) := by
      funext Afull; rw [Matrix.mulVec_mulVec, htop]
    rw [hrewrite]
    exact lwrUnifEx_bijective _ hmulMatBij
      (fun A' => lwrPmfEx χ (fun e => D₂ A' (A' *ᵥ s' + e) (M.submatrix Sum.inl id) ((M.submatrix Sum.inl id) *ᵥ s')))
  have hExactUnifForM : ∀ (X : Matrix (Fin J) (Fin n) (ZMod q)) (Y : Matrix (Fin n) (Fin J) (ZMod q)),
      let M := basis X Y
      lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
        lwrUnifEx (fun b : Fin m → ZMod q =>
          lwrUnifEx (fun P : Matrix (Fin m) (Fin J) (ZMod q) =>
            lwrUnifEx (fun t : Fin J → ZMod q =>
              D₂ (lwrFromCols P A * M) (P *ᵥ t + b) (M.submatrix Sum.inl id) t)))) =
      lwrUnifEx (fun A' : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
        lwrUnifEx (fun b' : Fin m → ZMod q =>
          lwrUnifEx (fun t : Fin J → ZMod q => D₂ A' b' (M.submatrix Sum.inl id) t))) := by
    intro X Y M
    set Minv := Matrix.fromBlocks (1 : Matrix (Fin J) (Fin J) (ZMod q)) (-X) (-Y) (1 + Y * X)
    have hMmul : M * Minv = 1 := (hbasisInv X Y).1
    have hMinvM : Minv * M = 1 := (hbasisInv X Y).2
    have hshiftB : ∀ (A : Matrix (Fin m) (Fin n) (ZMod q)) (P : Matrix (Fin m) (Fin J) (ZMod q)) (t : Fin J → ZMod q),
        lwrUnifEx (fun b : Fin m → ZMod q => D₂ (lwrFromCols P A * M) (P *ᵥ t + b) (M.submatrix Sum.inl id) t) =
        lwrUnifEx (fun b' : Fin m → ZMod q => D₂ (lwrFromCols P A * M) b' (M.submatrix Sum.inl id) t) :=
      fun A P t => lwrUnifEx_add_left (P *ᵥ t) (fun b' => D₂ (lwrFromCols P A * M) b' (M.submatrix Sum.inl id) t)
    have hcomm : lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
        lwrUnifEx (fun b : Fin m → ZMod q =>
          lwrUnifEx (fun P : Matrix (Fin m) (Fin J) (ZMod q) =>
            lwrUnifEx (fun t : Fin J → ZMod q =>
              D₂ (lwrFromCols P A * M) (P *ᵥ t + b) (M.submatrix Sum.inl id) t)))) =
        lwrUnifEx (fun P : Matrix (Fin m) (Fin J) (ZMod q) =>
          lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
            lwrUnifEx (fun b' : Fin m → ZMod q =>
              lwrUnifEx (fun t : Fin J → ZMod q =>
                D₂ (lwrFromCols P A * M) b' (M.submatrix Sum.inl id) t)))) := by
      have h1 : ∀ A : Matrix (Fin m) (Fin n) (ZMod q),
          lwrUnifEx (fun b => lwrUnifEx (fun P => lwrUnifEx (fun t =>
            D₂ (lwrFromCols P A * M) (P *ᵥ t + b) (M.submatrix Sum.inl id) t))) =
          lwrUnifEx (fun P => lwrUnifEx (fun t => lwrUnifEx (fun b =>
            D₂ (lwrFromCols P A * M) (P *ᵥ t + b) (M.submatrix Sum.inl id) t))) := by
        intro A
        rw [lwrUnifEx_comm]
        exact congrArg lwrUnifEx (funext fun P => lwrUnifEx_comm _)
      simp_rw [h1, hshiftB]
      rw [lwrUnifEx_comm]
      exact congrArg lwrUnifEx (funext fun P => congrArg lwrUnifEx (funext fun A => lwrUnifEx_comm _))
    rw [hcomm, ← lwrUnifEx_prod]
    have hmulMatBij : Function.Bijective (fun Afull : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) => Afull * M) :=
      ⟨Function.LeftInverse.injective (g := (· * Minv)) (fun A => by dsimp only; rw [Matrix.mul_assoc, hMmul, Matrix.mul_one]),
       fun A' => ⟨A' * Minv, by dsimp only; rw [Matrix.mul_assoc, hMinvM, Matrix.mul_one]⟩⟩
    exact (lwrUnifEx_bijective hfromColsEquiv hfromColsEquiv.bijective
      (fun Afull => lwrUnifEx (fun b' => lwrUnifEx (fun t => D₂ (Afull * M) b' (M.submatrix Sum.inl id) t)))).trans
      (lwrUnifEx_bijective _ hmulMatBij
        (fun A' => lwrUnifEx (fun b' => lwrUnifEx (fun t => D₂ A' b' (M.submatrix Sum.inl id) t))))
  have hTopClose : ∀ G : Matrix (Fin J) (Fin J ⊕ Fin n) (ZMod q) → ℝ,
      (∀ Z, 0 ≤ G Z ∧ G Z ≤ 1) →
      |lwrUnifEx G - lwrUnifEx (fun X : Matrix (Fin J) (Fin n) (ZMod q) =>
        lwrUnifEx (fun Y : Matrix (Fin n) (Fin J) (ZMod q) =>
          G ((basis X Y).submatrix Sum.inl id)))| ≤
      (J : ℝ) * (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ (n - J + 1) := by
    intro G hG01
    have hsplitZ : lwrUnifEx G =
        lwrUnifEx (fun X : Matrix (Fin J) (Fin n) (ZMod q) =>
          lwrUnifEx (fun W : Matrix (Fin J) (Fin J) (ZMod q) => G (lwrFromCols W X))) := by
      let zEquiv : (Matrix (Fin J) (Fin n) (ZMod q) × Matrix (Fin J) (Fin J) (ZMod q)) ≃
          Matrix (Fin J) (Fin J ⊕ Fin n) (ZMod q) :=
        { toFun := fun p => lwrFromCols p.2 p.1
          invFun := fun Z => (Z.submatrix id Sum.inr, Z.submatrix id Sum.inl)
          left_inv := fun ⟨X, W⟩ => Prod.ext (by ext i j; simp [lwrFromCols]) (by ext i j; simp [lwrFromCols])
          right_inv := fun Z => by ext i l; cases l <;> simp [lwrFromCols] }
      exact (lwrUnifEx_bijective zEquiv zEquiv.bijective G).symm.trans
        (lwrUnifEx_prod (fun X W => G (lwrFromCols W X)))
    rw [hsplitZ, ← lwrUnifEx_sub]
    have habs : |lwrUnifEx (fun X : Matrix (Fin J) (Fin n) (ZMod q) =>
        lwrUnifEx (fun W : Matrix (Fin J) (Fin J) (ZMod q) => G (lwrFromCols W X)) -
        lwrUnifEx (fun Y : Matrix (Fin n) (Fin J) (ZMod q) => G ((basis X Y).submatrix Sum.inl id)))| ≤
        lwrUnifEx (fun X : Matrix (Fin J) (Fin n) (ZMod q) =>
          |lwrUnifEx (fun W : Matrix (Fin J) (Fin J) (ZMod q) => G (lwrFromCols W X)) -
           lwrUnifEx (fun Y : Matrix (Fin n) (Fin J) (ZMod q) => G ((basis X Y).submatrix Sum.inl id))|) := by
      unfold lwrUnifEx
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    refine le_trans habs (le_trans ?_ (lwrUnifPr_no_rightInverse (q := q) hJn))
    apply lwrUnifEx_mono
    intro X
    by_cases hinv : ∃ X' : Matrix (Fin n) (Fin J) (ZMod q), X * X' = 1
    · rw [ite_eq_right (not_not.mpr hinv)]
      rcases hinv with ⟨X', hXX'⟩
      have htopEq : ∀ Y : Matrix (Fin n) (Fin J) (ZMod q),
          (basis X Y).submatrix Sum.inl id = lwrFromCols (1 + X * Y) X := by
        intro Y; ext i l; cases l <;> simp [basis, lwrFromCols]
      simp_rw [htopEq]
      let φ : Matrix (Fin n) (Fin J) (ZMod q) →+ Matrix (Fin J) (Fin J) (ZMod q) :=
        { toFun := fun Y => X * Y
          map_zero' := Matrix.mul_zero X
          map_add' := fun Y₁ Y₂ => Matrix.mul_add X Y₁ Y₂ }
      have hsurj : Function.Surjective φ := fun Z =>
        ⟨X' * Z, by change X * (X' * Z) = Z; rw [← Matrix.mul_assoc, hXX', Matrix.one_mul]⟩
      have hphiEq : (fun Y : Matrix (Fin n) (Fin J) (ZMod q) => G (lwrFromCols (1 + X * Y) X)) =
          (fun Y => G (lwrFromCols (1 + φ Y) X)) := rfl
      rw [hphiEq, lwrUnifEx_additive_surj φ hsurj (fun Z => G (lwrFromCols (1 + Z) X)),
          lwrUnifEx_add_left (1 : Matrix (Fin J) (Fin J) (ZMod q)) (fun W => G (lwrFromCols W X)),
          sub_self, abs_zero]
    · rw [ite_eq_left hinv]
      have h0a : 0 ≤ lwrUnifEx (fun W : Matrix (Fin J) (Fin J) (ZMod q) => G (lwrFromCols W X)) :=
        lwrUnifEx_nonneg fun W => (hG01 _).1
      have h1a : lwrUnifEx (fun W : Matrix (Fin J) (Fin J) (ZMod q) => G (lwrFromCols W X)) ≤ 1 :=
        lwrUnifEx_le_const fun W => (hG01 _).2
      have h0b : 0 ≤ lwrUnifEx (fun Y : Matrix (Fin n) (Fin J) (ZMod q) => G ((basis X Y).submatrix Sum.inl id)) :=
        lwrUnifEx_nonneg fun Y => (hG01 _).1
      have h1b : lwrUnifEx (fun Y : Matrix (Fin n) (Fin J) (ZMod q) => G ((basis X Y).submatrix Sum.inl id)) ≤ 1 :=
        lwrUnifEx_le_const fun Y => (hG01 _).2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨hDred01, ?_, ?_⟩
  · let G_real (Z : Matrix (Fin J) (Fin J ⊕ Fin n) (ZMod q)) : ℝ :=
      lwrUnifEx (fun s' : Fin J ⊕ Fin n → ZMod q =>
        lwrUnifEx (fun A' : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
          lwrPmfEx χ (fun e : Fin m → ZMod q => D₂ A' (A' *ᵥ s' + e) Z (Z *ᵥ s'))))
    have hG01 : ∀ Z, 0 ≤ G_real Z ∧ G_real Z ≤ 1 := fun Z =>
      ⟨lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ =>
          Finset.sum_nonneg fun e _ => mul_nonneg (hχ0 e) (hD0 _ _ _ _),
       lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ => by
         calc lwrPmfEx χ (fun e => D₂ _ _ _ _) ≤ ∑ e : Fin m → ZMod q, χ e * 1 :=
               Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hD1 _ _ _ _) (hχ0 e)
           _ = 1 := by simp [hχ1]⟩
    have hTwoEq : Exp_Two_Real = lwrUnifEx G_real := by
      dsimp only [Exp_Two_Real, G_real]
      have h1 : ∀ (s' : Fin J ⊕ Fin n → ZMod q) (A' : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q)),
          lwrPmfEx χ (fun e => lwrUnifEx (fun Z => D₂ A' (A' *ᵥ s' + e) Z (Z *ᵥ s'))) =
          lwrUnifEx (fun Z => lwrPmfEx χ (fun e => D₂ A' (A' *ᵥ s' + e) Z (Z *ᵥ s'))) :=
        fun s' A' => (lwrUnifEx_pmfEx_comm χ _).symm
      simp_rw [h1]
      have h2 : ∀ s' : Fin J ⊕ Fin n → ZMod q,
          lwrUnifEx (fun A' => lwrUnifEx (fun Z => lwrPmfEx χ (fun e => D₂ A' (A' *ᵥ s' + e) Z (Z *ᵥ s')))) =
          lwrUnifEx (fun Z => lwrUnifEx (fun A' => lwrPmfEx χ (fun e => D₂ A' (A' *ᵥ s' + e) Z (Z *ᵥ s')))) :=
        fun s' => lwrUnifEx_comm _
      simp_rw [h2]
      exact lwrUnifEx_comm _
    have hLweEq : Exp_LWE_Real = lwrUnifEx (fun X : Matrix (Fin J) (Fin n) (ZMod q) =>
        lwrUnifEx (fun Y : Matrix (Fin n) (Fin J) (ZMod q) =>
          G_real ((basis X Y).submatrix Sum.inl id))) := by
      dsimp only [Exp_LWE_Real, D_red, G_real]
      have hpull : ∀ (A : Matrix (Fin m) (Fin n) (ZMod q)) (s : Fin n → ZMod q),
          lwrPmfEx χ (fun e => lwrUnifEx (fun X => lwrUnifEx (fun Y => lwrUnifEx (fun P => lwrUnifEx (fun t =>
            D₂ (lwrFromCols P A * basis X Y) (P *ᵥ t + (A *ᵥ s + e)) ((basis X Y).submatrix Sum.inl id) t))))) =
          lwrUnifEx (fun X => lwrUnifEx (fun Y => lwrPmfEx χ (fun e => lwrUnifEx (fun P => lwrUnifEx (fun t =>
            D₂ (lwrFromCols P A * basis X Y) (P *ᵥ t + (A *ᵥ s + e)) ((basis X Y).submatrix Sum.inl id) t))))) := by
        intro A s
        rw [← lwrUnifEx_pmfEx_comm]
        exact congrArg lwrUnifEx (funext fun X => (lwrUnifEx_pmfEx_comm χ _).symm)
      simp_rw [hpull]
      have hswapS : ∀ A : Matrix (Fin m) (Fin n) (ZMod q),
          lwrUnifEx (fun s => lwrUnifEx (fun X => lwrUnifEx (fun Y =>
            lwrPmfEx χ (fun e => lwrUnifEx (fun P => lwrUnifEx (fun t =>
              D₂ (lwrFromCols P A * basis X Y) (P *ᵥ t + (A *ᵥ s + e)) ((basis X Y).submatrix Sum.inl id) t)))))) =
          lwrUnifEx (fun X => lwrUnifEx (fun Y => lwrUnifEx (fun s =>
            lwrPmfEx χ (fun e => lwrUnifEx (fun P => lwrUnifEx (fun t =>
              D₂ (lwrFromCols P A * basis X Y) (P *ᵥ t + (A *ᵥ s + e)) ((basis X Y).submatrix Sum.inl id) t)))))) := by
        intro A
        rw [lwrUnifEx_comm]
        exact congrArg lwrUnifEx (funext fun X => lwrUnifEx_comm _)
      simp_rw [hswapS]
      rw [lwrUnifEx_comm]
      refine congrArg lwrUnifEx (funext fun X => ?_)
      rw [lwrUnifEx_comm]
      exact congrArg lwrUnifEx (funext fun Y => hExactRealForM X Y)
    rw [hTwoEq, hLweEq]
    exact hTopClose G_real hG01
  · let G_unif (Z : Matrix (Fin J) (Fin J ⊕ Fin n) (ZMod q)) : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
        lwrUnifEx (fun b' : Fin m → ZMod q =>
          lwrUnifEx (fun t : Fin J → ZMod q => D₂ A' b' Z t)))
    have hG01 : ∀ Z, 0 ≤ G_unif Z ∧ G_unif Z ≤ 1 := fun Z =>
      ⟨lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ => hD0 _ _ _ _,
       lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ => hD1 _ _ _ _⟩
    have hTwoEq : Exp_Two_Unif = lwrUnifEx G_unif := by
      dsimp only [Exp_Two_Unif, G_unif]
      have h1 : ∀ A', lwrUnifEx (fun b' => lwrUnifEx (fun Z => lwrUnifEx (fun t => D₂ A' b' Z t))) =
          lwrUnifEx (fun Z => lwrUnifEx (fun b' => lwrUnifEx (fun t => D₂ A' b' Z t))) :=
        fun A' => lwrUnifEx_comm _
      simp_rw [h1]
      exact lwrUnifEx_comm _
    have hLweEq : Exp_LWE_Unif = lwrUnifEx (fun X : Matrix (Fin J) (Fin n) (ZMod q) =>
        lwrUnifEx (fun Y : Matrix (Fin n) (Fin J) (ZMod q) =>
          G_unif ((basis X Y).submatrix Sum.inl id))) := by
      dsimp only [Exp_LWE_Unif, D_red, G_unif]
      have hswapB : ∀ A : Matrix (Fin m) (Fin n) (ZMod q),
          lwrUnifEx (fun b => lwrUnifEx (fun X => lwrUnifEx (fun Y => lwrUnifEx (fun P => lwrUnifEx (fun t =>
            D₂ (lwrFromCols P A * basis X Y) (P *ᵥ t + b) ((basis X Y).submatrix Sum.inl id) t))))) =
          lwrUnifEx (fun X => lwrUnifEx (fun Y => lwrUnifEx (fun b => lwrUnifEx (fun P => lwrUnifEx (fun t =>
            D₂ (lwrFromCols P A * basis X Y) (P *ᵥ t + b) ((basis X Y).submatrix Sum.inl id) t))))) := by
        intro A
        rw [lwrUnifEx_comm]
        exact congrArg lwrUnifEx (funext fun X => lwrUnifEx_comm _)
      simp_rw [hswapB]
      rw [lwrUnifEx_comm]
      refine congrArg lwrUnifEx (funext fun X => ?_)
      rw [lwrUnifEx_comm]
      exact congrArg lwrUnifEx (funext fun Y => hExactUnifForM X Y)
    rw [hTwoEq, hLweEq]
    exact hTopClose G_unif hG01

/-- Explicit black-box Step-1 (Theorem 3.4 row-repair) reduction operator used in Proposition 6.1. -/
def lwrOneUnknownRed {m n k p : ℕ} [NeZero (k * p)] [NeZero p]
    (D : Matrix (Fin m) (Fin (n + 1)) (ZMod (k * p)) → (Fin m → ZMod p) → ℝ)
    (A : Matrix (Fin m) (Fin n) (ZMod (k * p))) (b : Fin m → ZMod (k * p)) : ℝ :=
  lwrUnifEx (fun w : Fin m → ZMod p =>
    lwrUnifEx (fun z : Fin n → ZMod (k * p) =>
      D (rowRepairMatrix A ((fun i => (k : ZMod (k * p)) * ((w i).val : ZMod (k * p))) - b) z) w))

/-- Uniform shift-interval modular PMF on `ZMod (k * p)` used in Step 2 of Proposition 6.1 (`widen_errors`). -/
def lwrWidenErrorsShiftMod (k p η : ℕ) [NeZero (k * p)] (o : ℤ) (x : ZMod (k * p)) : ℝ :=
  let last : ℤ := o / (p : ℤ)
  let d : ℕ := k - 2 * η
  let shiftVal (s : Fin d) : ℤ := last - (η : ℤ) - (s.val : ℤ)
  (1 / (d : ℝ)) * ∑ _s ∈ Finset.univ.filter (fun s : Fin d => ((shiftVal s : ℤ) : ZMod (k * p)) = x), (1 : ℝ)

/-- Corner residual modular PMF on `ZMod (k * p)` used in Step 2 of Proposition 6.1 (`widen_errors`). -/
def lwrWidenErrorsCornersMod (k p η : ℕ) [NeZero (k * p)] (o : ℤ)
    (ψ : Fin (2 * η + 1) → ℝ) (x : ZMod (k * p)) : ℝ :=
  let d : ℕ := k - 2 * η
  let pCorner : ℝ := ((2 * η : ℕ) : ℝ) / (k : ℝ)
  let convMass (i : Fin k) : ℝ :=
    (1 / (d : ℝ)) * ∑ e : Fin (2 * η + 1),
      ψ e * if ∃ s : Fin d, s.val + (2 * η - e.val) = i.val then (1 : ℝ) else 0
  let cornersPMF (i : Fin k) : ℝ :=
    if 0 < η then ((1 / (k : ℝ)) - ((d : ℝ) / (k : ℝ)) * convMass i) / pCorner
    else if i.val = 0 then 1 else 0
  ∑ i ∈ Finset.univ.filter (fun i : Fin k => ((lwrRoundingErrorZ p o i : ℤ) : ZMod (k * p)) = x), cornersPMF i

/-- Explicit black-box Step-2 (`widen_errors`) reduction operator for Proposition 6.1. -/
def lwrWidenErrorsRed {m κ_dim k p J η : ℕ} [NeZero (k * p)]
    (o : ℤ) (ψ : Fin (2 * η + 1) → ℝ)
    (D₁ : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p)) → (Fin m → ZMod (k * p)) → ℝ)
    (A : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p))) (b : Fin m → ZMod (k * p))
    (Z : Matrix (Fin J) (Fin κ_dim) (ZMod (k * p))) (h : Fin J → ZMod (k * p)) : ℝ :=
  let pCorner : ℝ := ((2 * η : ℕ) : ℝ) / (k : ℝ)
  let shiftMod := lwrWidenErrorsShiftMod k p η o
  let cornersMod := lwrWidenErrorsCornersMod k p η o ψ
  let addErrEx (marks : Fin m → Bool) (rows : Fin m → (Fin κ_dim → ZMod (k * p)) × ZMod (k * p)) : ℝ :=
    lwrPmfEx (lwrPiPMF (fun i : Fin m => if marks i then cornersMod else shiftMod)) (fun extra =>
      D₁ (Matrix.of fun i => (rows i).1) (fun i => (rows i).2 + extra i))
  if hJ : 1 ≤ J then
    lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks : Fin m → Bool =>
      addErrEx marks (lwrSwapMarked (J := J - 1) marks (fun i => (A i, b i))
        (fun j => (Z (j.cast (by omega)), h (j.cast (by omega))))))
  else 0

/-- Explicit black-box LWE distinguisher constructed from any LWR distinguisher `D` in
Proposition 6.1 (`fewMoreUnknowns`): composes Step 1 (`lwrOneUnknownRed`), Step 2
(`lwrWidenErrorsRed`), column reindexing `Fin J ⊕ Fin n ≃ Fin (n + J)`, and Step 3
(`ErrorFree` invertible basis scrambler). -/
def lwrFewMoreRed {m n k p J η : ℕ} [NeZero (k * p)] [NeZero p]
    (o : ℤ) (ψ : Fin (2 * η + 1) → ℝ)
    (D : Matrix (Fin m) (Fin ((n + J) + 1)) (ZMod (k * p)) → (Fin m → ZMod p) → ℝ)
    (A : Matrix (Fin m) (Fin n) (ZMod (k * p))) (b : Fin m → ZMod (k * p)) : ℝ :=
  let D₁ := lwrOneUnknownRed (n := n + J) D
  let D₂_fin := lwrWidenErrorsRed (J := J) o ψ D₁
  let colEquiv : Fin J ⊕ Fin n ≃ Fin (n + J) := (Equiv.sumComm (Fin J) (Fin n)).trans finSumFinEquiv
  let D₂ (A' : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod (k * p))) (b' : Fin m → ZMod (k * p))
      (Z : Matrix (Fin J) (Fin J ⊕ Fin n) (ZMod (k * p))) (h : Fin J → ZMod (k * p)) : ℝ :=
    D₂_fin (fun i j => A' i (colEquiv.symm j)) b' (fun i j => Z i (colEquiv.symm j)) h
  let basis (X : Matrix (Fin J) (Fin n) (ZMod (k * p))) (Y : Matrix (Fin n) (Fin J) (ZMod (k * p))) :
      Matrix (Fin J ⊕ Fin n) (Fin J ⊕ Fin n) (ZMod (k * p)) :=
    Matrix.fromBlocks (1 + X * Y) X Y 1
  lwrUnifEx (fun X : Matrix (Fin J) (Fin n) (ZMod (k * p)) =>
    lwrUnifEx (fun Y : Matrix (Fin n) (Fin J) (ZMod (k * p)) =>
      lwrUnifEx (fun P : Matrix (Fin m) (Fin J) (ZMod (k * p)) =>
        lwrUnifEx (fun t : Fin J → ZMod (k * p) =>
          D₂ (lwrFromCols P A * basis X Y) (P *ᵥ t + b)
            ((basis X Y).submatrix Sum.inl id) t))))

/-- **Step 2 of Proposition 6.1 (`Corners.lean`)**:
Widening `m` narrow-error samples (on `[-η, η]` with `2η < k`) into `m` rounding-interval samples
(`interval k (o / p)`) using `J` error-free samples (`1 ≤ J`), preserving uniform instances EXACTLY
and incurring real loss at most `Pr[Bin(m, 2η/k) > J]`! -/
private theorem lwr_widen_errors_pmf_step {m κ_dim k p J η : ℕ} [NeZero (k * p)] [NeZero p]
    (hk : 0 < k) (hJ1 : 1 ≤ J) (h2eta : 2 * η < k) (o : ℤ)
    (ψ : Fin (2 * η + 1) → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * η + 1), ψ i = 1)
    (D₁ : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p)) → (Fin m → ZMod (k * p)) → ℝ)
    (hD0 : ∀ A b, 0 ≤ D₁ A b) (hD1 : ∀ A b, D₁ A b ≤ 1) :
    let D₂ := lwrWidenErrorsRed (J := J) o ψ D₁
    (∀ A b Z h, 0 ≤ D₂ A b Z h ∧ D₂ A b Z h ≤ 1) ∧
    (lwrUnifEx (fun A : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p)) =>
      lwrUnifEx (fun b : Fin m → ZMod (k * p) =>
        lwrUnifEx (fun Z : Matrix (Fin J) (Fin κ_dim) (ZMod (k * p)) =>
          lwrUnifEx (fun h : Fin J → ZMod (k * p) => D₂ A b Z h)))) =
     lwrUnifEx (fun A : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p)) =>
      lwrUnifEx (fun b : Fin m → ZMod (k * p) => D₁ A b))) ∧
    |lwrUnifEx (fun s : Fin κ_dim → ZMod (k * p) =>
      lwrUnifEx (fun A : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p)) =>
        lwrUnifEx (fun idx : Fin m → Fin k =>
          D₁ A (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod (k * p)))))) -
     lwrUnifEx (fun s : Fin κ_dim → ZMod (k * p) =>
      lwrUnifEx (fun A : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p)) =>
        lwrPmfEx (lwrIidPMF (lwrNarrowModPMF (q := k * p) ψ)) (fun e : Fin m → ZMod (k * p) =>
          lwrUnifEx (fun Z : Matrix (Fin J) (Fin κ_dim) (ZMod (k * p)) =>
            D₂ A (A *ᵥ s + e) Z (Z *ᵥ s)))))| ≤
    ∑ j ∈ Finset.Icc (J + 1) m, binomPmfReal m (((2 * η : ℕ) : ℝ) / (k : ℝ)) j := by
  classical
  set last : ℤ := o / (p : ℤ)
  set pCorner : ℝ := ((2 * η : ℕ) : ℝ) / (k : ℝ)
  set d : ℕ := k - 2 * η
  have hdPos : 0 < d := by omega
  have hkRPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdRPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdPos
  have h1mpEq : 1 - pCorner = (d : ℝ) / (k : ℝ) := by
    have hkd : (d : ℝ) + ((2 * η : ℕ) : ℝ) = (k : ℝ) := by
      have : 2 * η ≤ k := by omega
      exact_mod_cast Nat.sub_add_cancel this
    dsimp only [pCorner]
    field_simp [hkRPos.ne']
    linarith
  -- Construct `shiftPMF` (uniform on `Fin d` representing `last - η - s.val`) and `cornersPMF` on `Fin k`!
  let shiftVal (s : Fin d) : ℤ := last - (η : ℤ) - (s.val : ℤ)
  let shiftMod (x : ZMod (k * p)) : ℝ :=
    (1 / (d : ℝ)) * ∑ s ∈ Finset.univ.filter (fun s : Fin d => ((shiftVal s : ℤ) : ZMod (k * p)) = x), (1 : ℝ)
  have hshiftMod0 : ∀ x, 0 ≤ shiftMod x := fun x =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => zero_le_one)
  have hshiftMod1 : ∑ x : ZMod (k * p), shiftMod x = 1 := by
    unfold shiftMod
    rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to
      (g := fun s : Fin d => ((shiftVal s : ℤ) : ZMod (k * p))) (fun _ _ => Finset.mem_univ _)]
    simp [hdRPos.ne']
  -- Integer convolution mass at `i : Fin k` (representing `last - i.val`):
  let convMass (i : Fin k) : ℝ :=
    (1 / (d : ℝ)) * ∑ e : Fin (2 * η + 1),
      ψ e * if ∃ s : Fin d, s.val + (2 * η - e.val) = i.val then (1 : ℝ) else 0
  have hconvLe : ∀ i : Fin k, 0 ≤ convMass i ∧ convMass i ≤ 1 / (d : ℝ) := by
    intro i
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ =>
        mul_nonneg (hψ0 e) (by split_ifs <;> norm_num)), ?_⟩
    have hsumLe : ∑ e : Fin (2 * η + 1),
        ψ e * (if ∃ s : Fin d, s.val + (2 * η - e.val) = i.val then (1 : ℝ) else 0) ≤ 1 := by
      calc _ ≤ ∑ e : Fin (2 * η + 1), ψ e * 1 :=
            Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hψ0 e)
        _ = 1 := by simp [hψ1]
    calc convMass i ≤ (1 / (d : ℝ)) * 1 := mul_le_mul_of_nonneg_left hsumLe (by positivity)
      _ = 1 / (d : ℝ) := mul_one _
  have hconvSum : ∑ i : Fin k, convMass i = 1 := by
    unfold convMass
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hforE : ∀ e : Fin (2 * η + 1),
        ∑ i : Fin k, ψ e * (if ∃ s : Fin d, s.val + (2 * η - e.val) = i.val then (1 : ℝ) else 0) =
        ψ e * (d : ℝ) := by
      intro e
      rw [← Finset.mul_sum]
      congr 1
      have heLe : e.val ≤ 2 * η := Nat.le_of_lt_succ e.isLt
      have hcard : (Finset.univ.filter (fun i : Fin k => ∃ s : Fin d, s.val + (2 * η - e.val) = i.val)).card = d := by
        have hbij : (Finset.univ.filter (fun i : Fin k => ∃ s : Fin d, s.val + (2 * η - e.val) = i.val)).card =
            (Finset.univ : Finset (Fin d)).card := by
          refine Finset.card_nbij'
            (fun i => if hi : ∃ s : Fin d, s.val + (2 * η - e.val) = i.val then Classical.choose hi else ⟨0, hdPos⟩)
            (fun s => ⟨s.val + (2 * η - e.val), by have := s.isLt; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro s _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, rfl⟩⟩
          · intro i hi
            have hex := (Finset.mem_filter.mp hi).2
            simp only [dite_eq_left hex]
            exact Fin.ext (Classical.choose_spec hex)
          · intro s _
            have hex : ∃ s' : Fin d, s'.val + (2 * η - e.val) =
                (⟨s.val + (2 * η - e.val), by have := s.isLt; omega⟩ : Fin k).val := ⟨s, rfl⟩
            simp only [dite_eq_left hex]
            have hspec := Classical.choose_spec hex
            exact Fin.ext (by dsimp only at hspec; omega)
        rw [hbij]; simp
      rw [Finset.sum_boole, hcard]
    simp_rw [hforE]
    rw [← Finset.sum_mul, hψ1, one_mul, one_div_mul_cancel hdRPos.ne']
  -- Define `cornersPMF : Fin k → ℝ`!
  let cornersPMF (i : Fin k) : ℝ :=
    if h : 0 < η then ((1 / (k : ℝ)) - ((d : ℝ) / (k : ℝ)) * convMass i) / pCorner
    else if i.val = 0 then 1 else 0
  have hcorners0 : ∀ i : Fin k, 0 ≤ cornersPMF i := by
    intro i; dsimp only [cornersPMF]
    split_ifs with hη
    · have hpPos : 0 < pCorner := by dsimp only [pCorner]; positivity
      have hnum : 0 ≤ (1 / (k : ℝ)) - ((d : ℝ) / (k : ℝ)) * convMass i := by
        have hle := (hconvLe i).2
        have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (d : ℝ) / (k : ℝ) by positivity)
        have hsimp : ((d : ℝ) / (k : ℝ)) * (1 / (d : ℝ)) = 1 / (k : ℝ) := by field_simp [hdRPos.ne', hkRPos.ne']
        linarith
      exact div_nonneg hnum hpPos.le
    · norm_num
    · norm_num
  have hcorners1 : ∑ i : Fin k, cornersPMF i = 1 := by
    dsimp only [cornersPMF]
    split_ifs with hη
    · have hpPos : 0 < pCorner := by dsimp only [pCorner]; positivity
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hconvSum, mul_one,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div_cancel hkRPos.ne', ← h1mpEq, sub_sub_cancel, div_self hpPos.ne']
    · rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
      · simp
      · intro i _ hne; have : i.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ (⟨0, hk⟩ : Fin k)) h
  have hmix : ∀ i : Fin k,
      pCorner * cornersPMF i + (1 - pCorner) * convMass i = 1 / (k : ℝ) := by
    intro i
    dsimp only [cornersPMF]
    by_cases hη : 0 < η
    · have hpPos : 0 < pCorner := by dsimp only [pCorner]; positivity
      rw [dite_eq_left hη, mul_div_cancel₀ _ hpPos.ne', h1mpEq]; ring
    · have hη0 : η = 0 := by omega
      have hp0 : pCorner = 0 := by dsimp only [pCorner]; simp [hη0]
      have hdEq : d = k := by omega
      rw [dite_eq_right hη, hp0, zero_mul, sub_zero, zero_add, one_mul]
      unfold convMass
      have hforE : ∀ e : Fin (2 * η + 1),
          ψ e * (if ∃ s : Fin d, s.val + (2 * η - e.val) = i.val then (1 : ℝ) else 0) = ψ e := by
        intro e
        have he0 : e.val = 0 := by have := e.isLt; omega
        have hiLt : i.val < d := by rw [hdEq]; exact i.isLt
        have hex : ∃ s : Fin d, s.val + (2 * η - e.val) = i.val := ⟨⟨i.val, hiLt⟩, by dsimp only; omega⟩
        simp [hex]
      simp_rw [hforE]
      rw [hψ1, mul_one, hdEq]
  -- Modular corners PMF on `ZMod (k * p)`:
  let cornersMod (x : ZMod (k * p)) : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin k => ((lwrRoundingErrorZ p o i : ℤ) : ZMod (k * p)) = x), cornersPMF i
  have hcornersMod0 : ∀ x, 0 ≤ cornersMod x := fun x => Finset.sum_nonneg fun i _ => hcorners0 i
  have hcornersMod1 : ∑ x : ZMod (k * p), cornersMod x = 1 := by
    unfold cornersMod
    rw [Finset.sum_fiberwise_of_maps_to (g := fun i : Fin k => ((lwrRoundingErrorZ p o i : ℤ) : ZMod (k * p)))
      (fun _ _ => Finset.mem_univ _), hcorners1]
  -- Mixture identity over `ZMod (k * p)` (`interval_is_mixture`!):
  have hmixMod : ∀ F : ZMod (k * p) → ℝ,
      lwrUnifEx (fun i : Fin k => F ((lwrRoundingErrorZ p o i : ℤ) : ZMod (k * p))) =
      lwrPmfEx (lwrCoinPMF pCorner) (fun marked =>
        if marked then lwrPmfEx cornersMod F
        else lwrPmfEx (lwrNarrowModPMF (q := k * p) ψ) (fun e => lwrPmfEx shiftMod (fun s => F (e + s)))) := by
    intro F
    have h1 : lwrPmfEx cornersMod F = ∑ i : Fin k, cornersPMF i * F ((lwrRoundingErrorZ p o i : ℤ) : ZMod (k * p)) := by
      unfold lwrPmfEx cornersMod
      simp_rw [Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin k => ((lwrRoundingErrorZ p o i : ℤ) : ZMod (k * p)))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    have h2 : lwrPmfEx (lwrNarrowModPMF (q := k * p) ψ) (fun e => lwrPmfEx shiftMod (fun s => F (e + s))) =
        ∑ i : Fin k, convMass i * F ((lwrRoundingErrorZ p o i : ℤ) : ZMod (k * p)) := by
      rw [lwrPmfEx_narrowMod]
      have hshift : ∀ e : Fin (2 * η + 1),
          lwrPmfEx shiftMod (fun s => F ((((e.val : ℤ) - (η : ℤ) : ℤ) : ZMod (k * p)) + s)) =
          (1 / (d : ℝ)) * ∑ s : Fin d, F ((((e.val : ℤ) - (η : ℤ) + shiftVal s : ℤ) : ZMod (k * p))) := by
        intro e
        unfold lwrPmfEx shiftMod
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_mul, one_mul]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Fin d => ((shiftVal s : ℤ) : ZMod (k * p)))
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s hs => ?_
        rw [← (Finset.mem_filter.mp hs).2]; push_cast; rfl
      simp_rw [hshift]
      have hmatchE : ∀ e : Fin (2 * η + 1),
          ∑ s : Fin d, F ((((e.val : ℤ) - (η : ℤ) + shiftVal s : ℤ) : ZMod (k * p))) =
          ∑ i : Fin k, (if ∃ s : Fin d, s.val + (2 * η - e.val) = i.val then (1 : ℝ) else 0) *
            F ((lwrRoundingErrorZ p o i : ℤ) : ZMod (k * p)) := by
        intro e
        have heLe : e.val ≤ 2 * η := Nat.le_of_lt_succ e.isLt
        symm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin k => ∃ s : Fin d, s.val + (2 * η - e.val) = i.val)]
        have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ ∃ s : Fin d, s.val + (2 * η - e.val) = i.val),
            (if ∃ s : Fin d, s.val + (2 * η - e.val) = i.val then (1 : ℝ) else 0) *
              F ((lwrRoundingErrorZ p o i : ℤ) : ZMod (k * p)) = 0 :=
          Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        rw [hz, add_zero]
        refine Finset.sum_nbij'
          (fun i => if hi : ∃ s : Fin d, s.val + (2 * η - e.val) = i.val then Classical.choose hi else ⟨0, hdPos⟩)
          (fun s => ⟨s.val + (2 * η - e.val), by have := s.isLt; omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro s _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, rfl⟩⟩
        · intro i hi
          have hex := (Finset.mem_filter.mp hi).2
          simp only [dite_eq_left hex]
          exact Fin.ext (Classical.choose_spec hex)
        · intro s _
          have hex : ∃ s' : Fin d, s'.val + (2 * η - e.val) = (⟨s.val + (2 * η - e.val), by have := s.isLt; omega⟩ : Fin k).val :=
            ⟨s, rfl⟩
          simp only [dite_eq_left hex]
          have hspec := Classical.choose_spec hex
          exact Fin.ext (by dsimp only at hspec; omega)
        · intro i hi
          have hex := (Finset.mem_filter.mp hi).2
          simp only [ite_eq_left hex, one_mul, dite_eq_left hex]
          have hspec := Classical.choose_spec hex
          congr 1; congr 1
          unfold lwrRoundingErrorZ shiftVal
          have : (i.val : ℤ) = ((Classical.choose hex).val : ℤ) + (2 * (η : ℤ) - (e.val : ℤ)) := by omega
          dsimp only [last] at this ⊢; linarith
      simp_rw [hmatchE]
      unfold convMass
      calc ∑ e : Fin (2 * η + 1), ψ e * ((1 / (d : ℝ)) *
              ∑ i : Fin k, (if ∃ s : Fin d, s.val + (2 * η - e.val) = i.val then (1 : ℝ) else 0) *
                F ((lwrRoundingErrorZ p o i : ℤ) : ZMod (k * p)))
          = ∑ e : Fin (2 * η + 1), ∑ i : Fin k, (1 / (d : ℝ)) *
              (ψ e * (if ∃ s : Fin d, s.val + (2 * η - e.val) = i.val then (1 : ℝ) else 0)) *
              F ((lwrRoundingErrorZ p o i : ℤ) : ZMod (k * p)) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin k, ∑ e : Fin (2 * η + 1), (1 / (d : ℝ)) *
              (ψ e * (if ∃ s : Fin d, s.val + (2 * η - e.val) = i.val then (1 : ℝ) else 0)) *
              F ((lwrRoundingErrorZ p o i : ℤ) : ZMod (k * p)) := Finset.sum_comm
        _ = ∑ i : Fin k, ((1 / (d : ℝ)) * ∑ e : Fin (2 * η + 1),
              ψ e * (if ∃ s : Fin d, s.val + (2 * η - e.val) = i.val then (1 : ℝ) else 0)) *
              F ((lwrRoundingErrorZ p o i : ℤ) : ZMod (k * p)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hcoinExp :
        lwrPmfEx (lwrCoinPMF pCorner) (fun marked =>
          if marked then lwrPmfEx cornersMod F
          else lwrPmfEx (lwrNarrowModPMF (q := k * p) ψ) (fun e => lwrPmfEx shiftMod (fun s => F (e + s)))) =
        pCorner * lwrPmfEx cornersMod F +
          (1 - pCorner) * lwrPmfEx (lwrNarrowModPMF (q := k * p) ψ) (fun e => lwrPmfEx shiftMod (fun s => F (e + s))) := by
      unfold lwrPmfEx lwrCoinPMF
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [hcoinExp, h1, h2]
    unfold lwrUnifEx
    rw [Fintype.card_fin, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm := hmix i
    calc 1 / (k : ℝ) * F ((lwrRoundingErrorZ p o i : ℤ) : ZMod (k * p))
        = (pCorner * cornersPMF i + (1 - pCorner) * convMass i) *
            F ((lwrRoundingErrorZ p o i : ℤ) : ZMod (k * p)) := by rw [hm]
      _ = pCorner * (cornersPMF i * F ((lwrRoundingErrorZ p o i : ℤ) : ZMod (k * p))) +
            (1 - pCorner) * (convMass i * F ((lwrRoundingErrorZ p o i : ℤ) : ZMod (k * p))) := by ring
  -- Define `D₂` using `lwrSwapMarked` + `addError`!
  let J' := J - 1
  have hJeq : J' + 1 = J := by omega
  let rowPMF (s : Fin κ_dim → ZMod (k * p)) (errPMF : ZMod (k * p) → ℝ)
      (row : (Fin κ_dim → ZMod (k * p)) × ZMod (k * p)) : ℝ :=
    (1 / (Fintype.card (Fin κ_dim → ZMod (k * p)) : ℝ)) * errPMF (row.2 - row.1 ⬝ᵥ s)
  let addErrEx (marks : Fin m → Bool) (rows : Fin m → (Fin κ_dim → ZMod (k * p)) × ZMod (k * p)) : ℝ :=
    lwrPmfEx (lwrPiPMF (fun i : Fin m => if marks i then cornersMod else shiftMod)) (fun extra =>
      D₁ (Matrix.of fun i => (rows i).1) (fun i => (rows i).2 + extra i))
  let D₂ (A : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p))) (b : Fin m → ZMod (k * p))
      (Z : Matrix (Fin J) (Fin κ_dim) (ZMod (k * p))) (h : Fin J → ZMod (k * p)) : ℝ :=
    lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks : Fin m → Bool =>
      addErrEx marks (lwrSwapMarked (J := J') marks (fun i => (A i, b i))
        (fun j => (Z (j.cast hJeq), h (j.cast hJeq)))))
  have hpCorner01 : 0 ≤ pCorner ∧ pCorner ≤ 1 := by
    refine ⟨by dsimp only [pCorner]; positivity, ?_⟩
    dsimp only [pCorner]
    rw [div_le_one hkRPos]
    exact_mod_cast (show 2 * η ≤ k by omega)
  have hcoin0 : ∀ b, 0 ≤ lwrCoinPMF pCorner b := fun b => by
    cases b <;> simp [lwrCoinPMF, hpCorner01.1, hpCorner01.2]
  have hD₂01 : ∀ A b Z h, 0 ≤ D₂ A b Z h ∧ D₂ A b Z h ≤ 1 := by
    intro A b Z h
    have hadd01 : ∀ marks rows, 0 ≤ addErrEx marks rows ∧ addErrEx marks rows ≤ 1 := by
      intro marks rows
      have hpi0 : ∀ extra, 0 ≤ lwrPiPMF (fun i => if marks i then cornersMod else shiftMod) extra := fun extra =>
        Finset.prod_nonneg fun i _ => by
          dsimp only
          by_cases hm : marks i = true
          · rw [ite_eq_left hm]; exact hcornersMod0 _
          · rw [ite_eq_right hm]; exact hshiftMod0 _
      have hpi1 : ∑ extra : Fin m → ZMod (k * p), lwrPiPMF (fun i => if marks i then cornersMod else shiftMod) extra = 1 := by
        unfold lwrPiPMF; rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun i _ => by
          by_cases hm : marks i = true
          · rw [ite_eq_left hm]; exact hcornersMod1
          · rw [ite_eq_right hm]; exact hshiftMod1
      refine ⟨Finset.sum_nonneg fun extra _ => mul_nonneg (hpi0 extra) (hD0 _ _), ?_⟩
      calc addErrEx marks rows ≤ ∑ extra : Fin m → ZMod (k * p),
            lwrPiPMF (fun i => if marks i then cornersMod else shiftMod) extra * 1 :=
            Finset.sum_le_sum fun extra _ => mul_le_mul_of_nonneg_left (hD1 _ _) (hpi0 extra)
        _ = 1 := by simp_rw [mul_one]; exact hpi1
    refine ⟨Finset.sum_nonneg fun marks _ => mul_nonneg (lwrIidPMF_nonneg hcoin0 marks) (hadd01 _ _).1, ?_⟩
    calc D₂ A b Z h ≤ ∑ marks : Fin m → Bool, lwrIidPMF (lwrCoinPMF pCorner) marks * 1 :=
          Finset.sum_le_sum fun marks _ => mul_le_mul_of_nonneg_left (hadd01 _ _).2 (lwrIidPMF_nonneg hcoin0 marks)
      _ = 1 := by simp_rw [mul_one]; exact lwrIidPMF_sum_eq_one (lwrCoinPMF_sum_eq_one pCorner)
  -- Helper: row-wise representation of LWE samples with error PMF `errPMF`!
  have hrowPMF_sum : ∀ (s : Fin κ_dim → ZMod (k * p)) (errPMF : ZMod (k * p) → ℝ),
      (∑ e : ZMod (k * p), errPMF e = 1) →
      ∑ row : (Fin κ_dim → ZMod (k * p)) × ZMod (k * p), rowPMF s errPMF row = 1 := by
    intro s errPMF herr1
    unfold rowPMF
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin κ_dim → ZMod (k * p),
        ∑ b : ZMod (k * p), (1 / (Fintype.card (Fin κ_dim → ZMod (k * p)) : ℝ)) * errPMF (b - a ⬝ᵥ s) =
        1 / (Fintype.card (Fin κ_dim → ZMod (k * p)) : ℝ) := by
      intro a
      rw [← Finset.mul_sum, Fintype.sum_bijective (fun b : ZMod (k * p) => b - a ⬝ᵥ s)
        (Equiv.subRight _).bijective _ _ (fun _ => rfl), herr1, mul_one]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hrowsEx : ∀ {r : ℕ} (s : Fin κ_dim → ZMod (k * p)) (errPMF : Fin r → ZMod (k * p) → ℝ)
      (F : (Fin r → (Fin κ_dim → ZMod (k * p)) × ZMod (k * p)) → ℝ),
      lwrPmfEx (lwrPiPMF (fun i : Fin r => rowPMF s (errPMF i))) F =
      lwrUnifEx (fun A : Matrix (Fin r) (Fin κ_dim) (ZMod (k * p)) =>
        lwrPmfEx (lwrPiPMF errPMF) (fun e : Fin r → ZMod (k * p) => F (fun i => (A i, (A *ᵥ s + e) i)))) := by
    intro r s errPMF F
    let rowEquiv : (Matrix (Fin r) (Fin κ_dim) (ZMod (k * p)) × (Fin r → ZMod (k * p))) ≃
        (Fin r → (Fin κ_dim → ZMod (k * p)) × ZMod (k * p)) :=
      { toFun := fun p i => (p.1 i, (p.1 *ᵥ s + p.2) i)
        invFun := fun rows => (Matrix.of fun i => (rows i).1, fun i => (rows i).2 - (rows i).1 ⬝ᵥ s)
        left_inv := fun ⟨A, e⟩ => Prod.ext (by ext i j; rfl) (by ext i; simp [Matrix.mulVec])
        right_inv := fun rows => funext fun i => Prod.ext rfl (by simp [Matrix.mulVec]) }
    unfold lwrPmfEx lwrPiPMF lwrUnifEx rowPMF
    rw [← Fintype.sum_equiv rowEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hcardMat : (Fintype.card (Matrix (Fin r) (Fin κ_dim) (ZMod (k * p))) : ℝ) =
        (Fintype.card (Fin κ_dim → ZMod (k * p)) : ℝ) ^ r := by
      rw [← Fintype.card_congr Matrix.of, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [hcardMat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [rowEquiv, Equiv.coe_fn_mk, Pi.add_apply, Matrix.mulVec, add_sub_cancel_left]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, _root_.one_div_pow]
    ring
  -- Helper: adding `extra` shifts the error distribution!
  have haddErr : ∀ (s : Fin κ_dim → ZMod (k * p)) (marks : Fin m → Bool)
      (errA errB : ZMod (k * p) → ℝ),
      lwrPmfEx (lwrPiPMF (fun i : Fin m => rowPMF s (if marks i then errB else errA))) (addErrEx marks) =
      lwrUnifEx (fun A : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p)) =>
        lwrPmfEx (lwrPiPMF (fun i : Fin m =>
          fun x : ZMod (k * p) =>
            if marks i then ∑ e : ZMod (k * p), errB e * cornersMod (x - e)
            else ∑ e : ZMod (k * p), errA e * shiftMod (x - e))) (fun e => D₁ A (A *ᵥ s + e))) := by
    intro s marks errA errB
    rw [hrowsEx s (fun i => if marks i then errB else errA) (addErrEx marks)]
    refine congrArg lwrUnifEx (funext fun A => ?_)
    unfold addErrEx lwrPmfEx lwrPiPMF
    have hconv : ∀ (e : Fin m → ZMod (k * p)),
        (∏ i : Fin m, (if marks i = true then errB else errA) (e i)) *
          ∑ extra : Fin m → ZMod (k * p), (∏ i : Fin m, (if marks i = true then cornersMod else shiftMod) (extra i)) *
            D₁ (Matrix.of fun i => A i) (fun i => (A *ᵥ s + e) i + extra i) =
        ∑ extra : Fin m → ZMod (k * p),
          (∏ i : Fin m, (if marks i = true then errB else errA) (e i) *
            (if marks i = true then cornersMod else shiftMod) (extra i)) *
            D₁ A (A *ᵥ s + (e + extra)) := by
      intro e
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun extra _ => ?_
      rw [Finset.prod_mul_distrib, ← mul_assoc]
      have hMat : (Matrix.of fun i => A i) = A := rfl
      rw [hMat]
      congr 2; ext i; simp only [Pi.add_apply]; ring
    have hshiftTot : ∀ e : Fin m → ZMod (k * p),
        ∑ extra : Fin m → ZMod (k * p),
          (∏ i : Fin m, (if marks i = true then errB else errA) (e i) *
            (if marks i = true then cornersMod else shiftMod) (extra i)) *
            D₁ A (A *ᵥ s + (e + extra)) =
        ∑ tot : Fin m → ZMod (k * p),
          (∏ i : Fin m, (if marks i = true then errB else errA) (e i) *
            (if marks i = true then cornersMod else shiftMod) (tot i - e i)) *
            D₁ A (A *ᵥ s + tot) := by
      intro e
      refine Fintype.sum_bijective (fun extra : Fin m → ZMod (k * p) => e + extra)
        (Equiv.addLeft e).bijective _ _ fun extra => ?_
      congr 1; congr 1
      funext i
      simp only [Pi.add_apply, add_sub_cancel_left]
    have hstep1 : ∑ e : Fin m → ZMod (k * p),
        (∏ i : Fin m, (if marks i = true then errB else errA) (e i)) *
          ∑ extra : Fin m → ZMod (k * p), (∏ i : Fin m, (if marks i = true then cornersMod else shiftMod) (extra i)) *
            D₁ (Matrix.of fun i => A i) (fun i => (A *ᵥ s + e) i + extra i) =
        ∑ e : Fin m → ZMod (k * p), ∑ tot : Fin m → ZMod (k * p),
          (∏ i : Fin m, (if marks i = true then errB else errA) (e i) *
            (if marks i = true then cornersMod else shiftMod) (tot i - e i)) *
            D₁ A (A *ᵥ s + tot) :=
      Finset.sum_congr rfl fun e _ => (hconv e).trans (hshiftTot e)
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun tot _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [← Fintype.prod_sum (fun i e => (if marks i = true then errB else errA) e *
        (if marks i = true then cornersMod else shiftMod) (tot i - e))]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only
    by_cases hm : marks i = true <;> simp [hm]
  -- Show local `D₂` coincides with the public `lwrWidenErrorsRed (J := J) o ψ D₁`!
  have hShiftEq : lwrWidenErrorsShiftMod k p η o = shiftMod := by
    funext x; unfold lwrWidenErrorsShiftMod shiftMod; rfl
  have hCornersEq : lwrWidenErrorsCornersMod k p η o ψ = cornersMod := by
    funext x; unfold lwrWidenErrorsCornersMod cornersMod
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [cornersPMF, convMass, pCorner, d]
    by_cases hη : 0 < η
    · simp only [hη, ↓reduceIte, ↓reduceDIte]
    · simp only [hη, ↓reduceIte, ↓reduceDIte]
  have hD₂Eq : lwrWidenErrorsRed (J := J) o ψ D₁ = D₂ := by
    funext A b Z h
    unfold lwrWidenErrorsRed
    rw [dite_eq_left hJ1]
    simp only [hShiftEq, hCornersEq]
    rfl
  change (∀ A b Z h, 0 ≤ lwrWidenErrorsRed (J := J) o ψ D₁ A b Z h ∧
      lwrWidenErrorsRed (J := J) o ψ D₁ A b Z h ≤ 1) ∧ _ ∧ _
  rw [hD₂Eq]
  -- Now prove BOTH Uniform exactness AND Real closeness!
  refine ⟨hD₂01, ?_, ?_⟩
  · -- **Uniform exactness** (apply `lwrPmfEx_swapMarked` with `μ = μ₀ = uniform row`!)
    let unifZ : ZMod (k * p) → ℝ := fun _ => 1 / (Fintype.card (ZMod (k * p)) : ℝ)
    have hunifZ1 : ∑ x : ZMod (k * p), unifZ x = 1 := by
      unfold unifZ
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    have hD₂Unif :
        lwrUnifEx (fun A : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p)) =>
          lwrUnifEx (fun b : Fin m → ZMod (k * p) =>
            lwrUnifEx (fun Z : Matrix (Fin J) (Fin κ_dim) (ZMod (k * p)) =>
              lwrUnifEx (fun h : Fin J → ZMod (k * p) => D₂ A b Z h)))) =
        lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks : Fin m → Bool =>
          lwrPmfEx (lwrIidPMF (rowPMF 0 unifZ)) (fun x : Fin m → (Fin κ_dim → ZMod (k * p)) × ZMod (k * p) =>
            lwrPmfEx (lwrPiPMF (fun _ : Fin (J' + 1) => rowPMF 0 unifZ)) (fun queue =>
              addErrEx marks (lwrSwapMarked marks x queue)))) := by
      dsimp only [D₂]
      have hp1 : ∀ (A : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p))) (b : Fin m → ZMod (k * p))
          (Z : Matrix (Fin J) (Fin κ_dim) (ZMod (k * p))),
          lwrUnifEx (fun h : Fin J → ZMod (k * p) => lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks =>
            addErrEx marks (lwrSwapMarked (J := J') marks (fun i => (A i, b i)) (fun j => (Z (j.cast hJeq), h (j.cast hJeq)))))) =
          lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks => lwrUnifEx (fun h : Fin J → ZMod (k * p) =>
            addErrEx marks (lwrSwapMarked (J := J') marks (fun i => (A i, b i)) (fun j => (Z (j.cast hJeq), h (j.cast hJeq)))))) :=
        fun _ _ _ => lwrUnifEx_pmfEx_comm _ _
      simp_rw [hp1]
      have hp2 : ∀ (A : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p))) (b : Fin m → ZMod (k * p)),
          lwrUnifEx (fun Z : Matrix (Fin J) (Fin κ_dim) (ZMod (k * p)) =>
            lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks => lwrUnifEx (fun h : Fin J → ZMod (k * p) =>
              addErrEx marks (lwrSwapMarked (J := J') marks (fun i => (A i, b i)) (fun j => (Z (j.cast hJeq), h (j.cast hJeq))))))) =
          lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks =>
            lwrUnifEx (fun Z : Matrix (Fin J) (Fin κ_dim) (ZMod (k * p)) => lwrUnifEx (fun h : Fin J → ZMod (k * p) =>
              addErrEx marks (lwrSwapMarked (J := J') marks (fun i => (A i, b i)) (fun j => (Z (j.cast hJeq), h (j.cast hJeq))))))) :=
        fun _ _ => lwrUnifEx_pmfEx_comm _ _
      simp_rw [hp2]
      have hp3 : ∀ (A : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p))),
          lwrUnifEx (fun b : Fin m → ZMod (k * p) =>
            lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks =>
              lwrUnifEx (fun Z : Matrix (Fin J) (Fin κ_dim) (ZMod (k * p)) => lwrUnifEx (fun h : Fin J → ZMod (k * p) =>
                addErrEx marks (lwrSwapMarked (J := J') marks (fun i => (A i, b i)) (fun j => (Z (j.cast hJeq), h (j.cast hJeq)))))))) =
          lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks =>
            lwrUnifEx (fun b : Fin m → ZMod (k * p) =>
              lwrUnifEx (fun Z : Matrix (Fin J) (Fin κ_dim) (ZMod (k * p)) => lwrUnifEx (fun h : Fin J → ZMod (k * p) =>
                addErrEx marks (lwrSwapMarked (J := J') marks (fun i => (A i, b i)) (fun j => (Z (j.cast hJeq), h (j.cast hJeq)))))))) :=
        fun _ => lwrUnifEx_pmfEx_comm _ _
      simp_rw [hp3]
      rw [lwrUnifEx_pmfEx_comm]
      refine Finset.sum_congr rfl fun marks _ => congrArg (lwrIidPMF (lwrCoinPMF pCorner) marks * ·) ?_
      have hunifEqRows : ∀ {r : ℕ} (G : Matrix (Fin r) (Fin κ_dim) (ZMod (k * p)) → (Fin r → ZMod (k * p)) → ℝ),
          lwrUnifEx (fun A : Matrix (Fin r) (Fin κ_dim) (ZMod (k * p)) => lwrUnifEx (fun b : Fin r → ZMod (k * p) => G A b)) =
          lwrPmfEx (lwrPiPMF (fun _ : Fin r => rowPMF 0 unifZ))
            (fun rows => G (Matrix.of fun i => (rows i).1) (fun i => (rows i).2)) := by
        intro r G
        rw [hrowsEx 0 (fun _ => unifZ)]
        refine congrArg lwrUnifEx (funext fun A => ?_)
        unfold lwrUnifEx lwrPmfEx lwrPiPMF unifZ
        simp only [Matrix.mulVec_zero, zero_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          _root_.one_div_pow, Fintype.card_fun, Nat.cast_pow, ← Finset.mul_sum]
        rfl
      dsimp only
      rw [hunifEqRows (fun A b => lwrUnifEx (fun Z : Matrix (Fin J) (Fin κ_dim) (ZMod (k * p)) =>
        lwrUnifEx (fun h : Fin J → ZMod (k * p) =>
          addErrEx marks (lwrSwapMarked (J := J') marks (fun i => (A i, b i)) (fun j => (Z (j.cast hJeq), h (j.cast hJeq)))))))]
      refine Finset.sum_congr rfl fun x _ => congrArg (lwrPiPMF (fun _ => rowPMF 0 unifZ) x * ·) ?_
      dsimp only
      have hxEq : (fun i => ((Matrix.of fun i => (x i).1) i, (x i).2)) = x := funext fun i => Prod.ext rfl rfl
      rw [hxEq]
      rw [hunifEqRows (fun Z h => addErrEx marks (lwrSwapMarked (J := J') marks x (fun j => (Z (j.cast hJeq), h (j.cast hJeq)))))]
      let qEquiv : (Fin (J' + 1) → (Fin κ_dim → ZMod (k * p)) × ZMod (k * p)) ≃
          (Fin J → (Fin κ_dim → ZMod (k * p)) × ZMod (k * p)) :=
        Equiv.arrowCongr (finCongr hJeq) (Equiv.refl _)
      unfold lwrPmfEx lwrPiPMF
      symm
      refine Fintype.sum_equiv qEquiv _ _ fun queue => ?_
      congr 1
      exact Fintype.prod_equiv (finCongr hJeq)
        (fun j : Fin (J' + 1) => rowPMF 0 unifZ (queue j))
        (fun j : Fin J => rowPMF 0 unifZ (qEquiv queue j))
        fun j => by simp [qEquiv]
    rw [hD₂Unif]
    have hmarkUnif : ∀ marks : Fin m → Bool,
        lwrPmfEx (lwrIidPMF (rowPMF 0 unifZ)) (fun x =>
          lwrPmfEx (lwrPiPMF (fun _ : Fin (J' + 1) => rowPMF 0 unifZ)) (fun queue =>
            addErrEx marks (lwrSwapMarked marks x queue))) =
        lwrUnifEx (fun A : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p)) =>
          lwrUnifEx (fun b : Fin m → ZMod (k * p) => D₁ A b)) := by
      intro marks
      rw [lwrPmfEx_swapMarked (J := J') (rowPMF 0 unifZ) (rowPMF 0 unifZ)
        (hrowPMF_sum 0 unifZ hunifZ1) (hrowPMF_sum 0 unifZ hunifZ1)
        marks (fun _ => rowPMF 0 unifZ) (fun _ => hrowPMF_sum 0 unifZ hunifZ1)
        (fun _ _ => rfl) (fun _ _ => rfl)]
      have hite : (fun i : Fin m => if marks i = true then rowPMF 0 unifZ else rowPMF 0 unifZ) =
          (fun i : Fin m => rowPMF 0 (if marks i = true then unifZ else unifZ)) := by
        funext i; by_cases h : marks i = true <;> simp [h]
      rw [hite, haddErr 0 marks unifZ unifZ]
      refine congrArg lwrUnifEx (funext fun A => ?_)
      have habsorb : ∀ (i : Fin m) (x : ZMod (k * p)),
          (if marks i = true then ∑ e : ZMod (k * p), unifZ e * cornersMod (x - e)
           else ∑ e : ZMod (k * p), unifZ e * shiftMod (x - e)) = unifZ x := by
        intro i x
        have hsub : ∀ (μ : ZMod (k * p) → ℝ), (∑ y : ZMod (k * p), μ y = 1) →
            ∑ e : ZMod (k * p), unifZ e * μ (x - e) = unifZ x := by
          intro μ hμ1
          unfold unifZ
          rw [← Finset.mul_sum, Fintype.sum_bijective (fun e : ZMod (k * p) => x - e)
            (Equiv.subLeft x).bijective _ _ (fun _ => rfl), hμ1, mul_one]
        by_cases h : marks i = true
        · rw [ite_eq_left h]; exact hsub cornersMod hcornersMod1
        · rw [ite_eq_right h]; exact hsub shiftMod hshiftMod1
      have hpiEq : (fun i : Fin m => fun x : ZMod (k * p) =>
          if marks i = true then ∑ e : ZMod (k * p), unifZ e * cornersMod (x - e)
          else ∑ e : ZMod (k * p), unifZ e * shiftMod (x - e)) = (fun _ : Fin m => unifZ) := by
        funext i x; exact habsorb i x
      rw [hpiEq]
      unfold lwrPmfEx lwrPiPMF lwrUnifEx unifZ
      simp only [Matrix.mulVec_zero, zero_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        _root_.one_div_pow, Fintype.card_fun, Nat.cast_pow, ← Finset.mul_sum]
    simp_rw [hmarkUnif]
    unfold lwrPmfEx
    rw [← Finset.sum_mul, lwrIidPMF_sum_eq_one (lwrCoinPMF_sum_eq_one pCorner), one_mul]
  · -- **Real closeness** (`≤ Pr[Bin(m, 2η/k) > J]`)!
    let delta0 (x : ZMod (k * p)) : ℝ := if x = 0 then 1 else 0
    have hdelta01 : ∑ x : ZMod (k * p), delta0 x = 1 := by simp [delta0]
    let ψMod : ZMod (k * p) → ℝ := lwrNarrowModPMF (q := k * p) ψ
    have hψMod0 : ∀ x, 0 ≤ ψMod x := lwrNarrowModPMF_nonneg hψ0
    have hψMod1 : ∑ x : ZMod (k * p), ψMod x = 1 := lwrNarrowModPMF_sum_eq_one hψ1
    let targetAt (s : Fin κ_dim → ZMod (k * p)) (marks : Fin m → Bool) : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p)) =>
        lwrPmfEx (lwrPiPMF (fun i : Fin m =>
          fun x : ZMod (k * p) =>
            if marks i then ∑ e : ZMod (k * p), delta0 e * cornersMod (x - e)
            else ∑ e : ZMod (k * p), ψMod e * shiftMod (x - e))) (fun e => D₁ A (A *ᵥ s + e)))
    let simAt (s : Fin κ_dim → ZMod (k * p)) (marks : Fin m → Bool) : ℝ :=
      lwrPmfEx (lwrIidPMF (rowPMF s ψMod)) (fun x : Fin m → (Fin κ_dim → ZMod (k * p)) × ZMod (k * p) =>
        lwrPmfEx (lwrPiPMF (fun _ : Fin (J' + 1) => rowPMF s delta0)) (fun queue =>
          addErrEx marks (lwrSwapMarked marks x queue)))
    have hTargetEq :
        lwrUnifEx (fun s : Fin κ_dim → ZMod (k * p) =>
          lwrUnifEx (fun A : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p)) =>
            lwrUnifEx (fun idx : Fin m → Fin k =>
              D₁ A (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod (k * p)))))) =
        lwrUnifEx (fun s : Fin κ_dim → ZMod (k * p) =>
          lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks => targetAt s marks)) := by
      refine congrArg lwrUnifEx (funext fun s => ?_)
      rw [← lwrUnifEx_pmfEx_comm]
      refine congrArg lwrUnifEx (funext fun A => ?_)
      let errAt (marked : Bool) (x : ZMod (k * p)) : ℝ :=
        if marked then ∑ e : ZMod (k * p), delta0 e * cornersMod (x - e)
        else ∑ e : ZMod (k * p), ψMod e * shiftMod (x - e)
      have hcoord : ∀ x : ZMod (k * p),
          (1 / (k : ℝ)) * ∑ i : Fin k, (if ((lwrRoundingErrorZ p o i : ℤ) : ZMod (k * p)) = x then (1 : ℝ) else 0) =
          lwrPmfEx (lwrCoinPMF pCorner) (fun marked => errAt marked x) := by
        intro x
        have h1 := hmixMod (fun y => if y = x then (1 : ℝ) else 0)
        unfold lwrUnifEx at h1
        rw [Fintype.card_fin] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun marked _ => congrArg (lwrCoinPMF pCorner marked * ·) ?_
        cases marked
        · simp only [Bool.false_eq_true, ↓reduceIte, errAt]
          unfold lwrPmfEx
          refine Finset.sum_congr rfl fun e _ => congrArg (ψMod e * ·) ?_
          dsimp only
          rw [Finset.sum_eq_single (x - e)]
          · simp
          · intro y _ hyNe
            have hne : e + y ≠ x := fun h => hyNe (by linear_combination h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [↓reduceIte, errAt]
          have hL : lwrPmfEx cornersMod (fun y => if y = x then (1 : ℝ) else 0) = cornersMod x := by
            unfold lwrPmfEx
            rw [Finset.sum_eq_single x]
            · simp
            · intro y _ hyNe; simp [hyNe]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hR : ∑ e : ZMod (k * p), delta0 e * cornersMod (x - e) = cornersMod x := by
            unfold delta0
            rw [Finset.sum_eq_single (0 : ZMod (k * p))]
            · simp
            · intro e _ heNe; simp [heNe]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hL, hR]
      have hlhs : lwrUnifEx (fun idx : Fin m → Fin k =>
          D₁ A (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod (k * p)))) =
          ∑ e : Fin m → ZMod (k * p),
            (∏ i : Fin m, (1 / (k : ℝ)) * ∑ idx : Fin k,
              (if ((lwrRoundingErrorZ p o idx : ℤ) : ZMod (k * p)) = e i then (1 : ℝ) else 0)) *
            D₁ A (A *ᵥ s + e) := by
        have hstep : ∀ idx : Fin m → Fin k,
            D₁ A (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod (k * p))) =
            ∑ e : Fin m → ZMod (k * p),
              (∏ i : Fin m, (if ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod (k * p)) = e i then (1 : ℝ) else 0)) *
              D₁ A (A *ᵥ s + e) := by
          intro idx
          rw [Finset.sum_eq_single (fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod (k * p)))]
          · simp
          · intro e _ hne
            have hex : ∃ i, ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod (k * p)) ≠ e i := by
              by_contra h; push Not at h; exact hne (funext fun i => (h i).symm)
            rcases hex with ⟨i₀, hi₀⟩
            rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        unfold lwrUnifEx
        simp_rw [hstep]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_mul, ← mul_assoc]
        congr 1
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
            Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            _root_.one_div_pow, Fintype.prod_sum]
      rw [hlhs]
      simp_rw [hcoord]
      have hprod : ∀ e : Fin m → ZMod (k * p),
          (∏ i : Fin m, lwrPmfEx (lwrCoinPMF pCorner) (fun marked => errAt marked (e i))) =
          ∑ marks : Fin m → Bool, (∏ i : Fin m, lwrCoinPMF pCorner (marks i)) *
            (∏ i : Fin m, errAt (marks i) (e i)) := by
        intro e
        unfold lwrPmfEx
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun marks _ => Finset.prod_mul_distrib
      simp_rw [hprod, Finset.sum_mul]
      rw [Finset.sum_comm]
      unfold lwrPmfEx lwrIidPMF lwrPiPMF
      refine Finset.sum_congr rfl fun marks _ => ?_
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    have hSimEq :
        lwrUnifEx (fun s : Fin κ_dim → ZMod (k * p) =>
          lwrUnifEx (fun A : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p)) =>
            lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod (k * p) =>
              lwrUnifEx (fun Z : Matrix (Fin J) (Fin κ_dim) (ZMod (k * p)) =>
                D₂ A (A *ᵥ s + e) Z (Z *ᵥ s))))) =
        lwrUnifEx (fun s : Fin κ_dim → ZMod (k * p) =>
          lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks => simAt s marks)) := by
      refine congrArg lwrUnifEx (funext fun s => ?_)
      dsimp only [D₂, simAt]
      have hp1 : ∀ (A : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p))) (e : Fin m → ZMod (k * p)),
          lwrUnifEx (fun Z : Matrix (Fin J) (Fin κ_dim) (ZMod (k * p)) =>
            lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks =>
              addErrEx marks (lwrSwapMarked (J := J') marks (fun i => (A i, (A *ᵥ s + e) i))
                (fun j => (Z (j.cast hJeq), (Z *ᵥ s) (j.cast hJeq)))))) =
          lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks =>
            lwrUnifEx (fun Z : Matrix (Fin J) (Fin κ_dim) (ZMod (k * p)) =>
              addErrEx marks (lwrSwapMarked (J := J') marks (fun i => (A i, (A *ᵥ s + e) i))
                (fun j => (Z (j.cast hJeq), (Z *ᵥ s) (j.cast hJeq)))))) :=
        fun _ _ => lwrUnifEx_pmfEx_comm _ _
      simp_rw [hp1]
      have hp2 : ∀ (A : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p))),
          lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod (k * p) =>
            lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks =>
              lwrUnifEx (fun Z : Matrix (Fin J) (Fin κ_dim) (ZMod (k * p)) =>
                addErrEx marks (lwrSwapMarked (J := J') marks (fun i => (A i, (A *ᵥ s + e) i))
                  (fun j => (Z (j.cast hJeq), (Z *ᵥ s) (j.cast hJeq))))))) =
          lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks =>
            lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod (k * p) =>
              lwrUnifEx (fun Z : Matrix (Fin J) (Fin κ_dim) (ZMod (k * p)) =>
                addErrEx marks (lwrSwapMarked (J := J') marks (fun i => (A i, (A *ᵥ s + e) i))
                  (fun j => (Z (j.cast hJeq), (Z *ᵥ s) (j.cast hJeq))))))) := by
        intro A
        unfold lwrPmfEx; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun marks _ => Finset.sum_congr rfl fun e _ => by ring
      simp_rw [hp2]
      rw [lwrUnifEx_pmfEx_comm]
      refine Finset.sum_congr rfl fun marks _ => congrArg (lwrIidPMF (lwrCoinPMF pCorner) marks * ·) ?_
      have hA : lwrPmfEx (lwrIidPMF (rowPMF s ψMod)) (fun x =>
          lwrPmfEx (lwrPiPMF (fun _ : Fin (J' + 1) => rowPMF s delta0)) (fun queue =>
            addErrEx marks (lwrSwapMarked marks x queue))) =
          lwrUnifEx (fun A : Matrix (Fin m) (Fin κ_dim) (ZMod (k * p)) =>
            lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod (k * p) =>
              lwrPmfEx (lwrPiPMF (fun _ : Fin (J' + 1) => rowPMF s delta0)) (fun queue =>
                addErrEx marks (lwrSwapMarked marks (fun i => (A i, (A *ᵥ s + e) i)) queue)))) :=
        hrowsEx s (fun _ => ψMod) _
      dsimp only
      symm
      rw [hA]
      refine congrArg lwrUnifEx (funext fun A => Finset.sum_congr rfl fun e _ =>
        congrArg (lwrIidPMF ψMod e * ·) ?_)
      dsimp only
      rw [hrowsEx s (fun _ => delta0)]
      have hdelta : ∀ Z' : Matrix (Fin (J' + 1)) (Fin κ_dim) (ZMod (k * p)),
          lwrPmfEx (lwrPiPMF (fun _ : Fin (J' + 1) => delta0)) (fun e₀ =>
            addErrEx marks (lwrSwapMarked marks (fun i => (A i, (A *ᵥ s + e) i))
              (fun j => (Z' j, (Z' *ᵥ s + e₀) j)))) =
          addErrEx marks (lwrSwapMarked marks (fun i => (A i, (A *ᵥ s + e) i))
            (fun j => (Z' j, (Z' *ᵥ s) j))) := by
        intro Z'
        unfold lwrPmfEx lwrPiPMF delta0
        rw [Finset.sum_eq_single (0 : Fin (J' + 1) → ZMod (k * p))]
        · simp
        · intro e₀ _ hne
          have hex : ∃ j, e₀ j ≠ 0 := by
            by_contra h; push Not at h; exact hne (funext h)
          rcases hex with ⟨j₀, hj₀⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hdelta]
      let zEquiv : Matrix (Fin J) (Fin κ_dim) (ZMod (k * p)) ≃ Matrix (Fin (J' + 1)) (Fin κ_dim) (ZMod (k * p)) :=
        { toFun := fun Z j k => Z (j.cast hJeq) k
          invFun := fun Z' j k => Z' (j.cast hJeq.symm) k
          left_inv := fun Z => by ext i j; rfl
          right_inv := fun Z' => by ext i j; rfl }
      exact (lwrUnifEx_bijective zEquiv zEquiv.bijective _).symm
    have hGoodMarks : ∀ (s : Fin κ_dim → ZMod (k * p)) (marks : Fin m → Bool),
        lwrMarkCount marks ≤ J → simAt s marks = targetAt s marks := by
      intro s marks hle
      dsimp only [simAt, targetAt]
      have hswap := lwrPmfEx_swapMarked (J := J') (rowPMF s ψMod) (rowPMF s delta0)
        (hrowPMF_sum s ψMod hψMod1) (hrowPMF_sum s delta0 hdelta01)
        marks (fun j => if j ≤ J' then rowPMF s delta0 else rowPMF s ψMod)
        (fun j => by split_ifs <;> [exact hrowPMF_sum s delta0 hdelta01; exact hrowPMF_sum s ψMod hψMod1])
        (fun j hj => by rw [ite_eq_left (by omega : j ≤ J')])
        (fun j hj => by rw [ite_eq_right (by omega : ¬ j ≤ J')])
        (addErrEx marks)
      have hpiEq : (fun j : Fin (J' + 1) => if j.val ≤ J' then rowPMF s delta0 else rowPMF s ψMod) =
          (fun _ : Fin (J' + 1) => rowPMF s delta0) := by
        funext j; rw [ite_eq_left (Nat.le_of_lt_succ j.isLt)]
      rw [hpiEq] at hswap
      rw [hswap]
      have hite : (fun i : Fin m => if marks i = true then rowPMF s delta0 else rowPMF s ψMod) =
          (fun i : Fin m => rowPMF s (if marks i = true then delta0 else ψMod)) := by
        funext i; by_cases h : marks i = true <;> simp [h]
      rw [hite]
      exact haddErr s marks ψMod delta0
    have hBounds01 : ∀ (s : Fin κ_dim → ZMod (k * p)) (marks : Fin m → Bool),
        0 ≤ targetAt s marks ∧ targetAt s marks ≤ 1 ∧ 0 ≤ simAt s marks ∧ simAt s marks ≤ 1 := by
      intro s marks
      have hadd01 : ∀ rows, 0 ≤ addErrEx marks rows ∧ addErrEx marks rows ≤ 1 := by
        intro rows
        have hpi0 : ∀ extra, 0 ≤ lwrPiPMF (fun i => if marks i then cornersMod else shiftMod) extra := fun extra =>
          Finset.prod_nonneg fun i _ => by
            dsimp only
            by_cases hm : marks i = true
            · rw [ite_eq_left hm]; exact hcornersMod0 _
            · rw [ite_eq_right hm]; exact hshiftMod0 _
        have hpi1 : ∑ extra : Fin m → ZMod (k * p), lwrPiPMF (fun i => if marks i then cornersMod else shiftMod) extra = 1 := by
          unfold lwrPiPMF; rw [← Fintype.prod_sum]
          exact Finset.prod_eq_one fun i _ => by
            by_cases hm : marks i = true
            · rw [ite_eq_left hm]; exact hcornersMod1
            · rw [ite_eq_right hm]; exact hshiftMod1
        refine ⟨Finset.sum_nonneg fun extra _ => mul_nonneg (hpi0 extra) (hD0 _ _), ?_⟩
        calc addErrEx marks rows ≤ ∑ extra : Fin m → ZMod (k * p),
              lwrPiPMF (fun i => if marks i then cornersMod else shiftMod) extra * 1 :=
              Finset.sum_le_sum fun extra _ => mul_le_mul_of_nonneg_left (hD1 _ _) (hpi0 extra)
          _ = 1 := by simp_rw [mul_one]; exact hpi1
      have hrow0 : ∀ (errPMF : ZMod (k * p) → ℝ), (∀ x, 0 ≤ errPMF x) → ∀ row, 0 ≤ rowPMF s errPMF row :=
        fun errPMF h0 row => mul_nonneg (by positivity) (h0 _)
      have hdelta0 : ∀ x, 0 ≤ delta0 x := fun x => by dsimp only [delta0]; split_ifs <;> norm_num
      have hconv0 : ∀ i x, 0 ≤ (if marks i = true then ∑ e : ZMod (k * p), delta0 e * cornersMod (x - e)
          else ∑ e : ZMod (k * p), ψMod e * shiftMod (x - e)) := fun i x => by
        by_cases h : marks i = true
        · rw [ite_eq_left h]; exact Finset.sum_nonneg fun e _ => mul_nonneg (hdelta0 e) (hcornersMod0 _)
        · rw [ite_eq_right h]; exact Finset.sum_nonneg fun e _ => mul_nonneg (hψMod0 e) (hshiftMod0 _)
      have hconv1 : ∀ i, ∑ x : ZMod (k * p), (if marks i = true then ∑ e : ZMod (k * p), delta0 e * cornersMod (x - e)
          else ∑ e : ZMod (k * p), ψMod e * shiftMod (x - e)) = 1 := by
        intro i
        by_cases h : marks i = true
        · simp_rw [ite_eq_left h]
          rw [Finset.sum_comm]
          have : ∀ e, ∑ x : ZMod (k * p), delta0 e * cornersMod (x - e) = delta0 e := fun e => by
            rw [← Finset.mul_sum, Fintype.sum_bijective (fun x : ZMod (k * p) => x - e)
              (Equiv.subRight e).bijective _ _ (fun _ => rfl), hcornersMod1, mul_one]
          simp_rw [this]; exact hdelta01
        · simp_rw [ite_eq_right h]
          rw [Finset.sum_comm]
          have : ∀ e, ∑ x : ZMod (k * p), ψMod e * shiftMod (x - e) = ψMod e := fun e => by
            rw [← Finset.mul_sum, Fintype.sum_bijective (fun x : ZMod (k * p) => x - e)
              (Equiv.subRight e).bijective _ _ (fun _ => rfl), hshiftMod1, mul_one]
          simp_rw [this]; exact hψMod1
      refine ⟨lwrUnifEx_nonneg fun A => Finset.sum_nonneg fun e _ =>
          mul_nonneg (Finset.prod_nonneg fun i _ => hconv0 i (e i)) (hD0 _ _),
        lwrUnifEx_le_const fun A => by
          calc lwrPmfEx _ (fun e => D₁ A (A *ᵥ s + e)) ≤ ∑ e : Fin m → ZMod (k * p), lwrPiPMF _ e * 1 :=
                Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hD1 _ _)
                  (Finset.prod_nonneg fun i _ => hconv0 i (e i))
            _ = 1 := by
                simp_rw [mul_one]; unfold lwrPiPMF
                rw [← Fintype.prod_sum (fun i x =>
                  if marks i = true then ∑ e : ZMod (k * p), delta0 e * cornersMod (x - e)
                  else ∑ e : ZMod (k * p), ψMod e * shiftMod (x - e))]
                exact Finset.prod_eq_one fun i _ => hconv1 i,
        Finset.sum_nonneg fun x _ => mul_nonneg (lwrIidPMF_nonneg (hrow0 ψMod hψMod0) x)
          (Finset.sum_nonneg fun queue _ => mul_nonneg
            (Finset.prod_nonneg fun j _ => hrow0 delta0 hdelta0 (queue j)) (hadd01 _).1), ?_⟩
      calc simAt s marks ≤ ∑ x, lwrIidPMF (rowPMF s ψMod) x * 1 := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (lwrIidPMF_nonneg (hrow0 ψMod hψMod0) x)
            calc lwrPmfEx _ _ ≤ ∑ queue, lwrPiPMF (fun _ : Fin (J' + 1) => rowPMF s delta0) queue * 1 :=
                  Finset.sum_le_sum fun queue _ => mul_le_mul_of_nonneg_left (hadd01 _).2
                    (Finset.prod_nonneg fun j _ => hrow0 delta0 hdelta0 (queue j))
              _ = 1 := by
                  simp_rw [mul_one]; unfold lwrPiPMF; rw [← Fintype.prod_sum]
                  exact Finset.prod_eq_one fun _ _ => hrowPMF_sum s delta0 hdelta01
        _ = 1 := by simp_rw [mul_one]; exact lwrIidPMF_sum_eq_one (hrowPMF_sum s ψMod hψMod1)
    rw [hTargetEq, hSimEq, ← lwrUnifEx_sub]
    have habs : |lwrUnifEx (fun s : Fin κ_dim → ZMod (k * p) =>
        lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks => targetAt s marks) -
        lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks => simAt s marks))| ≤
        lwrUnifEx (fun s : Fin κ_dim → ZMod (k * p) =>
          |lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks => targetAt s marks) -
           lwrPmfEx (lwrIidPMF (lwrCoinPMF pCorner)) (fun marks => simAt s marks)|) := by
      unfold lwrUnifEx
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    refine le_trans habs (lwrUnifEx_le_const fun s => ?_)
    rw [← lwrPmfEx_iid_coin_tail (m := m) (J := J) pCorner]
    unfold lwrPmfEx
    rw [← Finset.sum_sub_distrib]
    calc |∑ marks : Fin m → Bool, (lwrIidPMF (lwrCoinPMF pCorner) marks * targetAt s marks -
            lwrIidPMF (lwrCoinPMF pCorner) marks * simAt s marks)|
        ≤ ∑ marks : Fin m → Bool, |lwrIidPMF (lwrCoinPMF pCorner) marks * targetAt s marks -
            lwrIidPMF (lwrCoinPMF pCorner) marks * simAt s marks| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ marks : Fin m → Bool, lwrIidPMF (lwrCoinPMF pCorner) marks * |targetAt s marks - simAt s marks| := by
          refine Finset.sum_congr rfl fun marks _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg (lwrIidPMF_nonneg hcoin0 marks)]
      _ ≤ ∑ marks : Fin m → Bool, lwrIidPMF (lwrCoinPMF pCorner) marks *
            (if J < lwrMarkCount marks then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun marks _ => mul_le_mul_of_nonneg_left ?_ (lwrIidPMF_nonneg hcoin0 marks)
          by_cases hgt : J < lwrMarkCount marks
          · rw [ite_eq_left hgt]
            obtain ⟨h0a, h1a, h0b, h1b⟩ := hBounds01 s marks
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · rw [ite_eq_right hgt, hGoodMarks s marks (not_lt.mp hgt), sub_self, abs_zero]

/-- Boundedness `0 ≤ lwrFewMoreRed o ψ D A b ≤ 1` directly from `0 ≤ D ≤ 1`. -/
theorem lwrFewMoreRed_bounds
    {m n k p J η : ℕ} [NeZero (k * p)] [NeZero p]
    (hk : 0 < k) (hJ1 : 1 ≤ J) (h2eta : 2 * η < k) (o : ℤ)
    (ψ : Fin (2 * η + 1) → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * η + 1), ψ i = 1)
    (D : Matrix (Fin m) (Fin ((n + J) + 1)) (ZMod (k * p)) → (Fin m → ZMod p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1)
    (A : Matrix (Fin m) (Fin n) (ZMod (k * p))) (b : Fin m → ZMod (k * p)) :
    0 ≤ lwrFewMoreRed (J := J) o ψ D A b ∧ lwrFewMoreRed (J := J) o ψ D A b ≤ 1 := by
  let D₁ := lwrOneUnknownRed (n := n + J) D
  have hD₁0 : ∀ A' b', 0 ≤ D₁ A' b' := fun A' b' =>
    lwrUnifEx_nonneg fun w => lwrUnifEx_nonneg fun z => hD0 _ w
  have hD₁1 : ∀ A' b', D₁ A' b' ≤ 1 := fun A' b' =>
    lwrUnifEx_le_const fun w => lwrUnifEx_le_const fun z => hD1 _ w
  have hD₂01 := (lwr_widen_errors_pmf_step (κ_dim := n + J) hk hJ1 h2eta o ψ hψ0 hψ1 D₁ hD₁0 hD₁1).1
  unfold lwrFewMoreRed
  exact ⟨lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ =>
      lwrUnifEx_nonneg fun _ => (hD₂01 _ _ _ _).1,
    lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ =>
      lwrUnifEx_le_const fun _ => (hD₂01 _ _ _ _).2⟩

/-- **Complete Assumption-Free Finite-PMF Game-Hybrid Reduction of Proposition 6.1
(`lwr_few_more_unknowns_pmf_game_hybrid_reduction`)**:
For `q = k * p` (`k, p > 0`), `1 ≤ J ≤ n`, narrow error PMF `ψ : Fin (2 * η + 1) → ℝ` on `[-η, η]`
with `2η < k`, and ANY `[0, 1]`-valued distinguisher `D` for `LWR(n + J + 1, m, k * p, p, o)`,
the explicit black-box LWE distinguisher `D_red := lwrFewMoreRed (J := J) o ψ D` for
`LWE(n, m, k * p, ψ)` is `[0, 1]`-valued and satisfies:
`|Exp_LWR_Real(D) - Exp_LWR_Unif(D)| ≤ |Exp_LWE_Real(D_red) - Exp_LWE_Unif(D_red)| + τ + (2 J + 1) ν(q)^{n - J + 1}`
where `τ = ∑_{j = J + 1}^m binomPmfReal m (2η / k) j`! -/
theorem lwr_few_more_unknowns_pmf_game_hybrid_reduction
    {m n k p J η : ℕ} [NeZero (k * p)] [NeZero p]
    (hk : 0 < k) (hp : 0 < p) (hJ1 : 1 ≤ J) (hJn : J ≤ n) (h2eta : 2 * η < k) (o : ℤ)
    (ψ : Fin (2 * η + 1) → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * η + 1), ψ i = 1)
    (D : Matrix (Fin m) (Fin ((n + J) + 1)) (ZMod (k * p)) → (Fin m → ZMod p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let q := k * p
    let ψMod := lwrNarrowModPMF (q := q) ψ
    let pCornerR : ℝ := ((2 * η : ℕ) : ℝ) / (k : ℝ)
    let νq : ℝ := 1 - (Nat.totient q : ℝ) / (q : ℝ)
    let D_red := lwrFewMoreRed (J := J) o ψ D
    let Exp_LWR_Real : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin m) (Fin ((n + J) + 1)) (ZMod q) =>
        lwrUnifEx (fun s' : Fin ((n + J) + 1) → ZMod q =>
          D A' (fun i => roundToZMod q p o ((A' *ᵥ s') i))))
    let Exp_LWR_Unif : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin m) (Fin ((n + J) + 1)) (ZMod q) =>
        lwrUnifEx (fun w : Fin m → ZMod p => D A' w))
    let Exp_LWE_Real : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
        lwrUnifEx (fun s : Fin n → ZMod q =>
          lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod q => D_red A (A *ᵥ s + e))))
    let Exp_LWE_Unif : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
        lwrUnifEx (fun b : Fin m → ZMod q => D_red A b))
    (∀ A b, 0 ≤ D_red A b ∧ D_red A b ≤ 1) ∧
    |Exp_LWR_Real - Exp_LWR_Unif| ≤
      |Exp_LWE_Real - Exp_LWE_Unif| +
        (∑ j ∈ Finset.Icc (J + 1) m, binomPmfReal m pCornerR j) +
        ((2 * J + 1 : ℕ) : ℝ) * νq ^ (n - J + 1) := by
  intro q ψMod pCornerR νq D_red Exp_LWR_Real Exp_LWR_Unif Exp_LWE_Real Exp_LWE_Unif
  -- Step 1: Theorem 3.4 at dimension `n + J`
  have hThm34 := lwr_pmf_game_hybrid_reduction (m := m) (n := n + J) hk hp o D hD0 hD1
  let D₁ := lwrOneUnknownRed (n := n + J) D
  have hD₁0 : ∀ A b, 0 ≤ D₁ A b := fun A b =>
    lwrUnifEx_nonneg fun w => lwrUnifEx_nonneg fun z => hD0 _ w
  have hD₁1 : ∀ A b, D₁ A b ≤ 1 := fun A b =>
    lwrUnifEx_le_const fun w => lwrUnifEx_le_const fun z => hD1 _ w
  -- Step 2: Widen errors (`lwr_widen_errors_pmf_step`) at dimension `n + J`
  let D₂_fin := lwrWidenErrorsRed (J := J) o ψ D₁
  obtain ⟨hD₂01, hWidenUnif, hWidenReal⟩ :=
    lwr_widen_errors_pmf_step (κ_dim := n + J) hk hJ1 h2eta o ψ hψ0 hψ1 D₁ hD₁0 hD₁1
  -- Reindex `Fin J ⊕ Fin n ≃ Fin (n + J)` via `Equiv.sumComm` + `finSumFinEquiv`!
  let colEquiv : Fin J ⊕ Fin n ≃ Fin (n + J) := (Equiv.sumComm (Fin J) (Fin n)).trans finSumFinEquiv
  let D₂ (A : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q)) (b : Fin m → ZMod q)
      (Z : Matrix (Fin J) (Fin J ⊕ Fin n) (ZMod q)) (h : Fin J → ZMod q) : ℝ :=
    D₂_fin (fun i j => A i (colEquiv.symm j)) b (fun i j => Z i (colEquiv.symm j)) h
  have hD₂0 : ∀ A b Z h, 0 ≤ D₂ A b Z h := fun A b Z h => (hD₂01 _ _ _ _).1
  have hD₂1 : ∀ A b Z h, D₂ A b Z h ≤ 1 := fun A b Z h => (hD₂01 _ _ _ _).2
  -- Step 3: Error-free samples (`lwr_error_free_pmf_step`)!
  have hχ0 : ∀ e : Fin m → ZMod q, 0 ≤ lwrIidPMF ψMod e := lwrIidPMF_nonneg (lwrNarrowModPMF_nonneg hψ0)
  have hχ1 : ∑ e : Fin m → ZMod q, lwrIidPMF ψMod e = 1 :=
    lwrIidPMF_sum_eq_one (lwrNarrowModPMF_sum_eq_one hψ1)
  have hEF := lwr_error_free_pmf_step hJn (lwrIidPMF ψMod) hχ0 hχ1 D₂ hD₂0 hD₂1
  -- Stitch the 3 bounds via triangle inequality (with explicit `D_red = lwrFewMoreRed (J := J) o ψ D`)!
  refine ⟨hEF.1, ?_⟩
  -- Check that `D₁` matches `hThm34`'s `D_red` and reindexing preserves expectations!
  have hReindexReal :
      lwrUnifEx (fun s : Fin (n + J) → ZMod q =>
        lwrUnifEx (fun A : Matrix (Fin m) (Fin (n + J)) (ZMod q) =>
          lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod q =>
            lwrUnifEx (fun Z : Matrix (Fin J) (Fin (n + J)) (ZMod q) =>
              D₂_fin A (A *ᵥ s + e) Z (Z *ᵥ s))))) =
      lwrUnifEx (fun s' : Fin J ⊕ Fin n → ZMod q =>
        lwrUnifEx (fun A' : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
          lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod q =>
            lwrUnifEx (fun Z : Matrix (Fin J) (Fin J ⊕ Fin n) (ZMod q) =>
              D₂ A' (A' *ᵥ s' + e) Z (Z *ᵥ s'))))) := by
    let sEq : (Fin J ⊕ Fin n → ZMod q) ≃ (Fin (n + J) → ZMod q) := Equiv.arrowCongr colEquiv (Equiv.refl _)
    let mEq : ∀ r : ℕ, Matrix (Fin r) (Fin J ⊕ Fin n) (ZMod q) ≃ Matrix (Fin r) (Fin (n + J)) (ZMod q) :=
      fun r =>
        { toFun := fun M i j => M i (colEquiv.symm j)
          invFun := fun M i l => M i (colEquiv l)
          left_inv := fun M => by ext i l; simp
          right_inv := fun M => by ext i j; simp }
    rw [← lwrUnifEx_bijective sEq sEq.bijective]
    refine congrArg lwrUnifEx (funext fun s' => ?_)
    rw [← lwrUnifEx_bijective (mEq m) (mEq m).bijective]
    refine congrArg lwrUnifEx (funext fun A' => Finset.sum_congr rfl fun e _ =>
      congrArg (lwrIidPMF ψMod e * ·) ?_)
    dsimp only
    rw [← lwrUnifEx_bijective (mEq J) (mEq J).bijective]
    refine congrArg lwrUnifEx (funext fun Z' => ?_)
    have hmulA : (mEq m A') *ᵥ sEq s' = A' *ᵥ s' := by
      ext i; simp only [Matrix.mulVec, dotProduct]
      exact (Fintype.sum_equiv colEquiv _ _ fun l => by
        change A' i l * s' l = A' i (colEquiv.symm (colEquiv l)) * s' (colEquiv.symm (colEquiv l))
        simp).symm
    have hmulZ : (mEq J Z') *ᵥ sEq s' = Z' *ᵥ s' := by
      ext i; simp only [Matrix.mulVec, dotProduct]
      exact (Fintype.sum_equiv colEquiv _ _ fun l => by
        change Z' i l * s' l = Z' i (colEquiv.symm (colEquiv l)) * s' (colEquiv.symm (colEquiv l))
        simp).symm
    rw [hmulA, hmulZ]; rfl
  have hReindexUnif :
      lwrUnifEx (fun A : Matrix (Fin m) (Fin (n + J)) (ZMod q) =>
        lwrUnifEx (fun b : Fin m → ZMod q =>
          lwrUnifEx (fun Z : Matrix (Fin J) (Fin (n + J)) (ZMod q) =>
            lwrUnifEx (fun h : Fin J → ZMod q => D₂_fin A b Z h)))) =
      lwrUnifEx (fun A' : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
        lwrUnifEx (fun b : Fin m → ZMod q =>
          lwrUnifEx (fun Z : Matrix (Fin J) (Fin J ⊕ Fin n) (ZMod q) =>
            lwrUnifEx (fun h : Fin J → ZMod q => D₂ A' b Z h)))) := by
    let mEq : ∀ r : ℕ, Matrix (Fin r) (Fin J ⊕ Fin n) (ZMod q) ≃ Matrix (Fin r) (Fin (n + J)) (ZMod q) :=
      fun r =>
        { toFun := fun M i j => M i (colEquiv.symm j)
          invFun := fun M i l => M i (colEquiv l)
          left_inv := fun M => by ext i l; simp
          right_inv := fun M => by ext i j; simp }
    rw [← lwrUnifEx_bijective (mEq m) (mEq m).bijective]
    refine congrArg lwrUnifEx (funext fun A' => congrArg lwrUnifEx (funext fun b => ?_))
    rw [← lwrUnifEx_bijective (mEq J) (mEq J).bijective]
    rfl
  -- Match `lwrUnifEx` form of `Exp_LWR_Real`, `Exp_LWR_Unif`, `Exp_LWE1_Real`, `Exp_LWE1_Unif` with `hThm34`!
  have hD₁Eq : ∀ A b, D₁ A b =
      (1 / ((Fintype.card (Fin m → ZMod p) : ℝ) * (Fintype.card (Fin (n + J) → ZMod q) : ℝ))) *
        ∑ w : Fin m → ZMod p, ∑ z : Fin (n + J) → ZMod q,
          D (rowRepairMatrix A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z) w := by
    intro A b; unfold D₁ lwrOneUnknownRed lwrUnifEx; simp_rw [← Finset.mul_sum]; ring
  have hLwrRealEq : Exp_LWR_Real =
      (1 / ((Fintype.card (Matrix (Fin m) (Fin ((n + J) + 1)) (ZMod q)) : ℝ) *
            (Fintype.card (Fin ((n + J) + 1) → ZMod q) : ℝ))) *
        ∑ A', ∑ s', D A' (fun i => roundToZMod q p o ((A' *ᵥ s') i)) := by
    dsimp only [Exp_LWR_Real]; unfold lwrUnifEx; simp_rw [← Finset.mul_sum]; ring
  have hLwrUnifEq : Exp_LWR_Unif =
      (1 / ((Fintype.card (Matrix (Fin m) (Fin ((n + J) + 1)) (ZMod q)) : ℝ) *
            (Fintype.card (Fin m → ZMod p) : ℝ))) *
        ∑ A', ∑ w, D A' w := by
    dsimp only [Exp_LWR_Unif]; unfold lwrUnifEx; simp_rw [← Finset.mul_sum]; ring
  have hLwe1RealEq :
      lwrUnifEx (fun s : Fin (n + J) → ZMod q =>
        lwrUnifEx (fun A : Matrix (Fin m) (Fin (n + J)) (ZMod q) =>
          lwrUnifEx (fun idx : Fin m → Fin k =>
            D₁ A (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q))))) =
      (1 / ((Fintype.card (Matrix (Fin m) (Fin (n + J)) (ZMod q)) : ℝ) *
            (Fintype.card (Fin (n + J) → ZMod q) : ℝ) *
            (Fintype.card (Fin m → Fin k) : ℝ))) *
        ∑ A : Matrix (Fin m) (Fin (n + J)) (ZMod q), ∑ s : Fin (n + J) → ZMod q, ∑ idx : Fin m → Fin k,
          ((1 / ((Fintype.card (Fin m → ZMod p) : ℝ) * (Fintype.card (Fin (n + J) → ZMod q) : ℝ))) *
            ∑ w : Fin m → ZMod p, ∑ z : Fin (n + J) → ZMod q,
              D (rowRepairMatrix A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) -
              (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q))) z) w) := by
    rw [lwrUnifEx_comm]
    simp_rw [hD₁Eq]
    unfold lwrUnifEx; simp_rw [← Finset.mul_sum]; ring
  have hLwe1UnifEq :
      lwrUnifEx (fun A : Matrix (Fin m) (Fin (n + J)) (ZMod q) =>
        lwrUnifEx (fun b : Fin m → ZMod q => D₁ A b)) =
      (1 / ((Fintype.card (Matrix (Fin m) (Fin (n + J)) (ZMod q)) : ℝ) *
            (Fintype.card (Fin m → ZMod q) : ℝ))) *
        ∑ A, ∑ b,
          ((1 / ((Fintype.card (Fin m → ZMod p) : ℝ) * (Fintype.card (Fin (n + J) → ZMod q) : ℝ))) *
            ∑ w, ∑ z, D (rowRepairMatrix A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z) w) := by
    simp_rw [hD₁Eq]
    unfold lwrUnifEx; simp_rw [← Finset.mul_sum]; ring
  have hqPos : 0 < q := Nat.mul_pos hk hp
  have hν0 : 0 ≤ νq := by
    dsimp only [νq]
    have hqRPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqPos
    linarith [(div_le_one hqRPos).mpr (show (Nat.totient q : ℝ) ≤ (q : ℝ) by exact_mod_cast Nat.totient_le q)]
  have hν1 : νq ≤ 1 := by
    dsimp only [νq]
    have hqRPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqPos
    linarith [div_nonneg (Nat.cast_nonneg (Nat.totient q)) hqRPos.le]
  have hνSmaller : νq ^ (n + J) ≤ νq ^ (n - J + 1) :=
    pow_le_pow_of_le_one hν0 hν1 (by omega)
  have hStep1Unif : lwrUnifEx (fun A : Matrix (Fin m) (Fin (n + J)) (ZMod q) =>
      lwrUnifEx (fun b : Fin m → ZMod q => D₁ A b)) = Exp_LWR_Unif := by
    rw [hLwe1UnifEq, hLwrUnifEq]; exact hThm34.1
  have hStep1Real : |Exp_LWR_Real -
      lwrUnifEx (fun s : Fin (n + J) → ZMod q =>
        lwrUnifEx (fun A : Matrix (Fin m) (Fin (n + J)) (ZMod q) =>
          lwrUnifEx (fun idx : Fin m → Fin k =>
            D₁ A (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q)))))| ≤
      νq ^ (n - J + 1) := by
    rw [hLwrRealEq, hLwe1RealEq]
    exact le_trans hThm34.2.1 hνSmaller
  have hStep2Unif : lwrUnifEx (fun A' : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
      lwrUnifEx (fun b : Fin m → ZMod q =>
        lwrUnifEx (fun Z : Matrix (Fin J) (Fin J ⊕ Fin n) (ZMod q) =>
          lwrUnifEx (fun h : Fin J → ZMod q => D₂ A' b Z h)))) = Exp_LWR_Unif := by
    rw [← hReindexUnif, hWidenUnif, hStep1Unif]
  have hStep2Real : |lwrUnifEx (fun s : Fin (n + J) → ZMod q =>
        lwrUnifEx (fun A : Matrix (Fin m) (Fin (n + J)) (ZMod q) =>
          lwrUnifEx (fun idx : Fin m → Fin k =>
            D₁ A (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q))))) -
      lwrUnifEx (fun s' : Fin J ⊕ Fin n → ZMod q =>
        lwrUnifEx (fun A' : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
          lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod q =>
            lwrUnifEx (fun Z : Matrix (Fin J) (Fin J ⊕ Fin n) (ZMod q) =>
              D₂ A' (A' *ᵥ s' + e) Z (Z *ᵥ s')))))| ≤
      ∑ j ∈ Finset.Icc (J + 1) m, binomPmfReal m pCornerR j := by
    rw [← hReindexReal]; exact hWidenReal
  have hStep3Real :
      |lwrUnifEx (fun s' : Fin J ⊕ Fin n → ZMod q =>
        lwrUnifEx (fun A' : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
          lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod q =>
            lwrUnifEx (fun Z : Matrix (Fin J) (Fin J ⊕ Fin n) (ZMod q) =>
              D₂ A' (A' *ᵥ s' + e) Z (Z *ᵥ s'))))) -
       Exp_LWE_Real| ≤ (J : ℝ) * νq ^ (n - J + 1) := hEF.2.1
  have hStep3Unif :
      |Exp_LWR_Unif - Exp_LWE_Unif| ≤ (J : ℝ) * νq ^ (n - J + 1) := by
    rw [← hStep2Unif]; exact hEF.2.2
  have hcoeff : ((2 * J + 1 : ℕ) : ℝ) * νq ^ (n - J + 1) =
      νq ^ (n - J + 1) + (J : ℝ) * νq ^ (n - J + 1) + (J : ℝ) * νq ^ (n - J + 1) := by
    push_cast; ring
  rw [hcoeff]
  have htri1 := abs_sub_le Exp_LWR_Real
    (lwrUnifEx (fun s : Fin (n + J) → ZMod q =>
      lwrUnifEx (fun A : Matrix (Fin m) (Fin (n + J)) (ZMod q) =>
        lwrUnifEx (fun idx : Fin m → Fin k =>
          D₁ A (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q))))))
    Exp_LWR_Unif
  have htri2 := abs_sub_le
    (lwrUnifEx (fun s : Fin (n + J) → ZMod q =>
      lwrUnifEx (fun A : Matrix (Fin m) (Fin (n + J)) (ZMod q) =>
        lwrUnifEx (fun idx : Fin m → Fin k =>
          D₁ A (A *ᵥ s + fun i => ((lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod q))))))
    (lwrUnifEx (fun s' : Fin J ⊕ Fin n → ZMod q =>
      lwrUnifEx (fun A' : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
        lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod q =>
          lwrUnifEx (fun Z : Matrix (Fin J) (Fin J ⊕ Fin n) (ZMod q) =>
            D₂ A' (A' *ᵥ s' + e) Z (Z *ᵥ s'))))))
    Exp_LWR_Unif
  have htri3 := abs_sub_le
    (lwrUnifEx (fun s' : Fin J ⊕ Fin n → ZMod q =>
      lwrUnifEx (fun A' : Matrix (Fin m) (Fin J ⊕ Fin n) (ZMod q) =>
        lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod q =>
          lwrUnifEx (fun Z : Matrix (Fin J) (Fin J ⊕ Fin n) (ZMod q) =>
            D₂ A' (A' *ᵥ s' + e) Z (Z *ᵥ s'))))))
    Exp_LWE_Real
    Exp_LWR_Unif
  have htri4 := abs_sub_le Exp_LWE_Real Exp_LWE_Unif Exp_LWR_Unif
  rw [abs_sub_comm Exp_LWR_Unif] at hStep3Unif
  linarith

/-- **Complete Assumption-Free Finite-PMF Proposition 6.1 Security Transfer (Fixed `J`)
(`reduceLWR_fewMoreUnknowns_pmf_transfer_closed`)**:
Composes `lwr_few_more_unknowns_pmf_game_hybrid_reduction` with
`reduceLWR_fewMoreUnknowns_transfer_closed` (eliminating `hProp61`, `hLeOne`, AND existential `∃ D_red`
by exposing the explicit black-box reduction `D_red := lwrFewMoreRed (J := J) lwr.offset ψ D`)! -/
theorem reduceLWR_fewMoreUnknowns_pmf_transfer_closed
    {lwr : LWRParams} {psi : NoiseDist} {mVal eta J prec : ℕ} {lweTargetBits : ℚ}
    [NeZero ((lwr.q / lwr.p) * lwr.p)] [NeZero lwr.p]
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q) (hdvd : lwr.q % lwr.p = 0)
    (hm : lwr.m = some mVal)
    (hnarrow : LWR.narrowBound psi = some eta) (hetaPos : 1 ≤ eta)
    (h2eta : 2 * eta < lwr.q / lwr.p)
    (hJ1 : 1 ≤ J) (hJn : J + 2 ≤ lwr.n) (hJnLwe : J ≤ lwr.n - J - 1)
    (hJm : J < mVal)
    (hratio :
      let pCorner : ℚ := ((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)
      (((mVal - (J + 1) : ℕ) : ℚ) / ((J + 2 : ℕ) : ℚ)) * (pCorner / (1 - pCorner)) < 1)
    (ψ : Fin (2 * eta + 1) → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * eta + 1), ψ i = 1)
    (D : Matrix (Fin mVal) (Fin (((lwr.n - J - 1) + J) + 1)) (ZMod ((lwr.q / lwr.p) * lwr.p)) →
      (Fin mVal → ZMod lwr.p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let nLwe := lwr.n - J - 1
    let k := lwr.q / lwr.p
    let q := k * lwr.p
    let ψMod := lwrNarrowModPMF (q := q) ψ
    let D_red := lwrFewMoreRed (J := J) lwr.offset ψ D
    let Exp_LWR_Real : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin mVal) (Fin ((nLwe + J) + 1)) (ZMod q) =>
        lwrUnifEx (fun s' : Fin ((nLwe + J) + 1) → ZMod q =>
          D A' (fun i => roundToZMod q lwr.p lwr.offset ((A' *ᵥ s') i))))
    let Exp_LWR_Unif : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin mVal) (Fin ((nLwe + J) + 1)) (ZMod q) =>
        lwrUnifEx (fun w : Fin mVal → ZMod lwr.p => D A' w))
    (∀ A b, 0 ≤ D_red A b ∧ D_red A b ≤ 1) ∧
    ((|lwrUnifEx (fun A : Matrix (Fin mVal) (Fin nLwe) (ZMod q) =>
        lwrUnifEx (fun s : Fin nLwe → ZMod q =>
          lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin mVal → ZMod q => D_red A (A *ᵥ s + e)))) -
      lwrUnifEx (fun A : Matrix (Fin mVal) (Fin nLwe) (ZMod q) =>
        lwrUnifEx (fun b : Fin mVal → ZMod q => D_red A b))| ≤
      (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Real - Exp_LWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits (LWR.reduceLWR lwr (.fewMoreUnknowns psi (some J)) prec)
        (Interval.point lweTargetBits) prec).lo : ℝ)))) := by
  intro nLwe k q ψMod D_red Exp_LWR_Real Exp_LWR_Unif
  have hpPos : 0 < lwr.p := by omega
  have hkPos : 0 < k := Nat.div_pos hpq hpPos
  have hqEq : q = lwr.q := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)
  obtain ⟨hDred01, hPmf⟩ :=
    lwr_few_more_unknowns_pmf_game_hybrid_reduction (m := mVal) (n := nLwe)
      hkPos hpPos hJ1 hJnLwe h2eta lwr.offset ψ hψ0 hψ1 D hD0 hD1
  refine ⟨hDred01, fun hLwe => ?_⟩
  have hProp61 :
      |Exp_LWR_Real - Exp_LWR_Unif| ≤
        |lwrUnifEx (fun A : Matrix (Fin mVal) (Fin nLwe) (ZMod q) =>
          lwrUnifEx (fun s : Fin nLwe → ZMod q =>
            lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin mVal → ZMod q => D_red A (A *ᵥ s + e)))) -
        lwrUnifEx (fun A : Matrix (Fin mVal) (Fin nLwe) (ZMod q) =>
          lwrUnifEx (fun b : Fin mVal → ZMod q => D_red A b))| +
        (∑ j ∈ Finset.Icc (J + 1) mVal, binomPmfReal mVal (((2 * eta : ℕ) : ℝ) / ((lwr.q / lwr.p : ℕ) : ℝ)) j) +
        ((2 * J + 1 : ℕ) : ℝ) * (1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)) ^ ((lwr.n - J - 1) - J + 1) := by
    have hnu : (1 - (Nat.totient (k * lwr.p) : ℝ) / ((k * lwr.p : ℕ) : ℝ)) ^ (nLwe - J + 1) =
        (1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)) ^ ((lwr.n - J - 1) - J + 1) := by
      have hkEq : k * lwr.p = lwr.q := hqEq
      rw [hkEq]
    dsimp only [Exp_LWR_Real, Exp_LWR_Unif, ψMod, q, D_red]
    rw [← hnu]
    exact hPmf
  have hReal01 : 0 ≤ Exp_LWR_Real ∧ Exp_LWR_Real ≤ 1 :=
    ⟨lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ => hD0 _ _,
     lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ => hD1 _ _⟩
  have hUnif01 : 0 ≤ Exp_LWR_Unif ∧ Exp_LWR_Unif ≤ 1 :=
    ⟨lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ => hD0 _ _,
     lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ => hD1 _ _⟩
  have hLeOne : |Exp_LWR_Real - Exp_LWR_Unif| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hReal01.1, hUnif01.2], by linarith [hReal01.2, hUnif01.1]⟩
  exact reduceLWR_fewMoreUnknowns_transfer_closed hp2 hpq hdvd hm hnarrow hetaPos h2eta
    hJ1 hJn hJnLwe hJm hratio hLwe hProp61 hLeOne

/-- **Complete Assumption-Free Finite-PMF Proposition 6.1 Security Transfer (Auto-`J`)
(`reduceLWR_fewMoreUnknowns_auto_pmf_transfer_closed`)**:
Composes `lwr_few_more_unknowns_pmf_game_hybrid_reduction` with
`reduceLWR_fewMoreUnknowns_auto_transfer_closed` (eliminating `hProp61`, `hLeOne`, AND existential
`∃ D_red` in default auto-`J` mode `.fewMoreUnknowns psi none`)! -/
theorem reduceLWR_fewMoreUnknowns_auto_pmf_transfer_closed
    {lwr : LWRParams} {psi : NoiseDist} {mVal eta prec : ℕ} {lweTargetBits : ℚ}
    [NeZero ((lwr.q / lwr.p) * lwr.p)] [NeZero lwr.p]
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q) (hdvd : lwr.q % lwr.p = 0)
    (hm : lwr.m = some mVal)
    (hnarrow : LWR.narrowBound psi = some eta) (hetaPos : 1 ≤ eta)
    (h2eta : 2 * eta < lwr.q / lwr.p)
    (hJ1 : 1 ≤ LWR.pickFewMoreJ lwr.n mVal
      (((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)) prec)
    (hJn : LWR.pickFewMoreJ lwr.n mVal
      (((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)) prec + 2 ≤ lwr.n)
    (hJnLwe :
      let J := LWR.pickFewMoreJ lwr.n mVal
        (((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)) prec
      J ≤ lwr.n - J - 1)
    (hJm : LWR.pickFewMoreJ lwr.n mVal
      (((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)) prec < mVal)
    (hratio :
      let pCorner : ℚ := ((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)
      let J := LWR.pickFewMoreJ lwr.n mVal pCorner prec
      (((mVal - (J + 1) : ℕ) : ℚ) / ((J + 2 : ℕ) : ℚ)) * (pCorner / (1 - pCorner)) < 1)
    (ψ : Fin (2 * eta + 1) → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * eta + 1), ψ i = 1)
    (D :
      let J := LWR.pickFewMoreJ lwr.n mVal
        (((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)) prec
      Matrix (Fin mVal) (Fin (((lwr.n - J - 1) + J) + 1)) (ZMod ((lwr.q / lwr.p) * lwr.p)) →
        (Fin mVal → ZMod lwr.p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let pCorner : ℚ := ((2 * eta : ℕ) : ℚ) / ((lwr.q / lwr.p : ℕ) : ℚ)
    let J := LWR.pickFewMoreJ lwr.n mVal pCorner prec
    let nLwe := lwr.n - J - 1
    let k := lwr.q / lwr.p
    let q := k * lwr.p
    let ψMod := lwrNarrowModPMF (q := q) ψ
    let D_red := lwrFewMoreRed (J := J) lwr.offset ψ D
    let Exp_LWR_Real : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin mVal) (Fin ((nLwe + J) + 1)) (ZMod q) =>
        lwrUnifEx (fun s' : Fin ((nLwe + J) + 1) → ZMod q =>
          D A' (fun i => roundToZMod q lwr.p lwr.offset ((A' *ᵥ s') i))))
    let Exp_LWR_Unif : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin mVal) (Fin ((nLwe + J) + 1)) (ZMod q) =>
        lwrUnifEx (fun w : Fin mVal → ZMod lwr.p => D A' w))
    (∀ A b, 0 ≤ D_red A b ∧ D_red A b ≤ 1) ∧
    ((|lwrUnifEx (fun A : Matrix (Fin mVal) (Fin nLwe) (ZMod q) =>
        lwrUnifEx (fun s : Fin nLwe → ZMod q =>
          lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin mVal → ZMod q => D_red A (A *ᵥ s + e)))) -
      lwrUnifEx (fun A : Matrix (Fin mVal) (Fin nLwe) (ZMod q) =>
        lwrUnifEx (fun b : Fin mVal → ZMod q => D_red A b))| ≤
      (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Real - Exp_LWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits (LWR.reduceLWR lwr (.fewMoreUnknowns psi none) prec)
        (Interval.point lweTargetBits) prec).lo : ℝ)))) := by
  intro pCorner J nLwe k q ψMod D_red Exp_LWR_Real Exp_LWR_Unif
  have hpPos : 0 < lwr.p := by omega
  have hkPos : 0 < k := Nat.div_pos hpq hpPos
  have hqEq : q = lwr.q := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)
  obtain ⟨hDred01, hPmf⟩ :=
    lwr_few_more_unknowns_pmf_game_hybrid_reduction (m := mVal) (n := nLwe) (J := J)
      hkPos hpPos hJ1 hJnLwe h2eta lwr.offset ψ hψ0 hψ1 D hD0 hD1
  refine ⟨hDred01, fun hLwe => ?_⟩
  have hProp61 :
      |Exp_LWR_Real - Exp_LWR_Unif| ≤
        |lwrUnifEx (fun A : Matrix (Fin mVal) (Fin nLwe) (ZMod q) =>
          lwrUnifEx (fun s : Fin nLwe → ZMod q =>
            lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin mVal → ZMod q => D_red A (A *ᵥ s + e)))) -
        lwrUnifEx (fun A : Matrix (Fin mVal) (Fin nLwe) (ZMod q) =>
          lwrUnifEx (fun b : Fin mVal → ZMod q => D_red A b))| +
        (∑ j ∈ Finset.Icc (J + 1) mVal, binomPmfReal mVal (((2 * eta : ℕ) : ℝ) / ((lwr.q / lwr.p : ℕ) : ℝ)) j) +
        ((2 * J + 1 : ℕ) : ℝ) * (1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)) ^ ((lwr.n - J - 1) - J + 1) := by
    have hnu : (1 - (Nat.totient (k * lwr.p) : ℝ) / ((k * lwr.p : ℕ) : ℝ)) ^ (nLwe - J + 1) =
        (1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)) ^ ((lwr.n - J - 1) - J + 1) := by
      have hkEq : k * lwr.p = lwr.q := hqEq
      rw [hkEq]
    dsimp only [Exp_LWR_Real, Exp_LWR_Unif, ψMod, q, D_red]
    rw [← hnu]
    exact hPmf
  have hReal01 : 0 ≤ Exp_LWR_Real ∧ Exp_LWR_Real ≤ 1 :=
    ⟨lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ => hD0 _ _,
     lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ => hD1 _ _⟩
  have hUnif01 : 0 ≤ Exp_LWR_Unif ∧ Exp_LWR_Unif ≤ 1 :=
    ⟨lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ => hD0 _ _,
     lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ => hD1 _ _⟩
  have hLeOne : |Exp_LWR_Real - Exp_LWR_Unif| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hReal01.1, hUnif01.2], by linarith [hReal01.2, hUnif01.1]⟩
  exact reduceLWR_fewMoreUnknowns_auto_transfer_closed hp2 hpq hdvd hm hnarrow hetaPos h2eta
    hJ1 hJn hJnLwe hJm hratio hLwe hProp61 hLeOne

/-! ### 11. Theorem 6.2 (`.sameDimension`) & `FromGaussian` Native Finite-PMF Game-Hybrid Proofs

Natively re-formalizes Theorem 6.2 (Steps 1–3: Rényi divergence `≤ 4` for narrow median-zero
errors, Lemma 8.2 two-question squaring, Lemma 8.3 error-guessing scrambler, label-sliding
without an extra unknown, both Part (a) `m + 3` samples and Part (b) `m` samples) and the
`FromGaussian` discrete Gaussian truncation TV bound over finite PMFs on `ZMod q` (no `p ∣ q`
required!). Composes with `reduceLWR_sameDimension_transfer_closed` and
`reduceLWR_sameDimension_gaussian_transfer_closed` to eliminate `hThm62`, `hThm62G`, and `hLeOne`. -/

/-- Cauchy-Schwarz / Jensen square bound for uniform expectation: `(𝔼[f])² ≤ 𝔼[f²]`. -/
private theorem lwrUnifEx_sq_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (lwrUnifEx f) ^ 2 ≤ lwrUnifEx (fun x => (f x) ^ 2) := by
  set μ := lwrUnifEx f
  have h0 : 0 ≤ lwrUnifEx (fun x => (f x - μ) ^ 2) :=
    lwrUnifEx_nonneg fun x => sq_nonneg _
  have hexp : lwrUnifEx (fun x => (f x - μ) ^ 2) =
      lwrUnifEx (fun x => (f x) ^ 2) - μ ^ 2 := by
    have hpt : (fun x => (f x - μ) ^ 2) =
        fun x => (f x) ^ 2 + ((-(2 * μ)) * f x + μ ^ 2) := by
      funext x; ring
    rw [hpt, lwrUnifEx_add, lwrUnifEx_add, lwrUnifEx_mul_left, lwrUnifEx_const]
    dsimp only [μ]; ring
  linarith

/-- Cauchy-Schwarz product bound for uniform expectation: `(𝔼[f · g])² ≤ 𝔼[f²] · 𝔼[g²]`. -/
private theorem lwrUnifEx_mul_sq_le {α : Type*} [Fintype α] [Nonempty α] (f g : α → ℝ) :
    (lwrUnifEx (fun x => f x * g x)) ^ 2 ≤
      lwrUnifEx (fun x => (f x) ^ 2) * lwrUnifEx (fun x => (g x) ^ 2) := by
  unfold lwrUnifEx
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) f g
  have hcardNn : (0 : ℝ) ≤ (1 / (Fintype.card α : ℝ)) ^ 2 := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hcs hcardNn
  calc (1 / (Fintype.card α : ℝ) * ∑ x : α, f x * g x) ^ 2
      = (1 / (Fintype.card α : ℝ)) ^ 2 * (∑ x : α, f x * g x) ^ 2 := by ring
    _ ≤ (1 / (Fintype.card α : ℝ)) ^ 2 * ((∑ x : α, f x ^ 2) * ∑ x : α, g x ^ 2) := hmul
    _ = (1 / (Fintype.card α : ℝ) * ∑ x : α, f x ^ 2) *
          (1 / (Fintype.card α : ℝ) * ∑ x : α, g x ^ 2) := by ring

/-- Factorizing uniform expectation of a coordinatewise product on `Fin m → α`. -/
private theorem lwrUnifEx_pi_prod {m : ℕ} {α : Type*} [Fintype α]
    (f : Fin m → α → ℝ) :
    lwrUnifEx (fun v : Fin m → α => ∏ i : Fin m, f i (v i)) = ∏ i : Fin m, lwrUnifEx (f i) := by
  unfold lwrUnifEx
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← _root_.one_div_pow,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.prod_sum]

/-- `roundToZMod q p o` on any integer cast `z : ZMod q` equals `((p * z + o) / q : ZMod p)`,
even when `p` does not divide `q` (`000062` §2). -/
private theorem lwr_roundToZMod_intCast {q p : ℕ} [NeZero q] [NeZero p] (o z : ℤ) :
    roundToZMod q p o (z : ZMod q) = ((((p : ℤ) * z + o) / (q : ℤ)) : ZMod p) := by
  unfold roundToZMod
  have hqPos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (NeZero.pos q)
  have hval : (((z : ZMod q).val : ℕ) : ℤ) = z % (q : ℤ) := ZMod.val_intCast z
  rw [hval]
  have hdecomp : (p : ℤ) * z + o = (p : ℤ) * (z % (q : ℤ)) + o + (q : ℤ) * ((p : ℤ) * (z / (q : ℤ))) := by
    have hdiv := Int.mul_ediv_add_emod z (q : ℤ)
    calc (p : ℤ) * z + o = (p : ℤ) * ((q : ℤ) * (z / (q : ℤ)) + z % (q : ℤ)) + o := by rw [hdiv]
      _ = (p : ℤ) * (z % (q : ℤ)) + o + (q : ℤ) * ((p : ℤ) * (z / (q : ℤ))) := by ring
  rw [hdecomp, Int.add_mul_ediv_left _ _ hqPos.ne']
  push_cast
  simp

/-- Adding a rank-1 outer product `vecMulVec u z` to `A` slides `A *ᵥ s` by `(z ⬝ᵥ s) • u`. -/
private theorem lwr_add_vecMulVec_mulVec {ι κ : Type*} [Fintype κ] {q : ℕ}
    (A : Matrix ι κ (ZMod q)) (u : ι → ZMod q) (z s : κ → ZMod q) :
    (A + Matrix.vecMulVec u z) *ᵥ s = A *ᵥ s + (z ⬝ᵥ s) • u := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.add_apply,
    Matrix.vecMulVec_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Median-zero predicate for a finite narrow error PMF `ψ : Fin (2 * η + 1) → ℝ` supported on
`[-η, η]`: both `Pr[e ≥ 0] ≥ 1/2` and `Pr[e ≤ 0] ≥ 1/2`. -/
def LWRMedianZero {η : ℕ} (ψ : Fin (2 * η + 1) → ℝ) : Prop :=
  (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * η + 1) => η ≤ i.val), ψ i ∧
  (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * η + 1) => i.val ≤ η), ψ i

/-- Probability `P(x)` that adding a `ψ`-error leaves `roundToZMod q p o x` unchanged. -/
private def lwrStays (q p : ℕ) (o : ℤ) {η : ℕ} (ψ : Fin (2 * η + 1) → ℝ) (x : ZMod q) : ℝ :=
  ∑ i : Fin (2 * η + 1),
    ψ i * if roundToZMod q p o (x + (((i.val : ℤ) - (η : ℤ) : ℤ) : ZMod q)) = roundToZMod q p o x
      then (1 : ℝ) else 0

private theorem lwr_stays_nonneg {q p η : ℕ} {o : ℤ} {ψ : Fin (2 * η + 1) → ℝ}
    (hψ0 : ∀ i, 0 ≤ ψ i) (x : ZMod q) : 0 ≤ lwrStays q p o ψ x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hψ0 i) (by split_ifs <;> norm_num)

private theorem lwr_stays_le_one {q p η : ℕ} {o : ℤ} {ψ : Fin (2 * η + 1) → ℝ}
    (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * η + 1), ψ i = 1) (x : ZMod q) :
    lwrStays q p o ψ x ≤ 1 := by
  calc lwrStays q p o ψ x ≤ ∑ i : Fin (2 * η + 1), ψ i * 1 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hψ0 i)
    _ = 1 := by simp [hψ1]

/-- **Step 1a (`Divergence.lean`, `half_le_stays`)**: `1/2 ≤ lwrStays q p o ψ x` for every `x`. -/
private theorem lwr_half_le_stays {q p η : ℕ} [NeZero q] [NeZero p] {o : ℤ}
    {ψ : Fin (2 * η + 1) → ℝ} (hψ0 : ∀ i, 0 ≤ ψ i)
    (hmed : LWRMedianZero ψ) (hwide : 2 * η * p ≤ q) (x : ZMod q) :
    (1 / 2 : ℝ) ≤ lwrStays q p o ψ x := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  have hqPos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (NeZero.pos q)
  have hwideZ : 2 * (η : ℤ) * (p : ℤ) ≤ (q : ℤ) := by exact_mod_cast hwide
  have hlow := Int.emod_nonneg ((p : ℤ) * z + o) hqPos.ne'
  have hhigh := Int.emod_lt_of_pos ((p : ℤ) * z + o) hqPos
  have hsame : ∀ e : ℤ,
      0 ≤ ((p : ℤ) * z + o) % (q : ℤ) + (p : ℤ) * e →
      ((p : ℤ) * z + o) % (q : ℤ) + (p : ℤ) * e < (q : ℤ) →
      roundToZMod q p o ((z : ZMod q) + (e : ZMod q)) = roundToZMod q p o (z : ZMod q) := by
    intro e hlo hhi
    rw [← Int.cast_add, lwr_roundToZMod_intCast, lwr_roundToZMod_intCast]
    have hnum : (p : ℤ) * (z + e) + o =
        (((p : ℤ) * z + o) % (q : ℤ) + (p : ℤ) * e) + (q : ℤ) * (((p : ℤ) * z + o) / (q : ℤ)) := by
      have := Int.mul_ediv_add_emod ((p : ℤ) * z + o) (q : ℤ); linarith
    rw [hnum, Int.add_mul_ediv_left _ _ hqPos.ne', Int.ediv_eq_zero_of_lt hlo hhi, zero_add]
  have hscale : ∀ {a b : ℤ}, a ≤ b → (p : ℤ) * a ≤ (p : ℤ) * b :=
    fun h => mul_le_mul_of_nonneg_left h (Int.natCast_nonneg p)
  rcases lt_or_ge (((p : ℤ) * z + o) % (q : ℤ)) ((p : ℤ) * (η : ℤ)) with hnear | hfar
  · refine le_trans hmed.1 ?_
    unfold lwrStays
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * η + 1) => η ≤ i.val), ψ i
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * η + 1) => η ≤ i.val),
            ψ i * (if roundToZMod q p o ((z : ZMod q) + (((i.val : ℤ) - (η : ℤ) : ℤ) : ZMod q)) =
              roundToZMod q p o (z : ZMod q) then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hge : η ≤ i.val := (Finset.mem_filter.mp hi).2
          have hle : i.val ≤ 2 * η := Nat.le_of_lt_succ i.isLt
          have he0 : (0 : ℤ) ≤ (i.val : ℤ) - (η : ℤ) := by omega
          have heEta : (i.val : ℤ) - (η : ℤ) ≤ (η : ℤ) := by omega
          have hok := hsame ((i.val : ℤ) - (η : ℤ))
            (by linarith [hscale he0]) (by linarith [hscale heEta])
          rw [ite_eq_left hok, mul_one]
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hψ0 i) (by split_ifs <;> norm_num)
  · refine le_trans hmed.2 ?_
    unfold lwrStays
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * η + 1) => i.val ≤ η), ψ i
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * η + 1) => i.val ≤ η),
            ψ i * (if roundToZMod q p o ((z : ZMod q) + (((i.val : ℤ) - (η : ℤ) : ℤ) : ZMod q)) =
              roundToZMod q p o (z : ZMod q) then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hle : i.val ≤ η := (Finset.mem_filter.mp hi).2
          have heNeg : -(η : ℤ) ≤ (i.val : ℤ) - (η : ℤ) := by omega
          have he0 : (i.val : ℤ) - (η : ℤ) ≤ 0 := by omega
          have hok := hsame ((i.val : ℤ) - (η : ℤ))
            (by linarith [hscale heNeg]) (by linarith [hscale he0])
          rw [ite_eq_left hok, mul_one]
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hψ0 i) (by split_ifs <;> norm_num)

/-- **Step 1b (`Divergence.lean`, `pr_boundary`)**: at most `p` residues in `ZMod q` lie at the end
of a rounding interval. -/
private theorem lwr_pr_boundary {q p : ℕ} [NeZero q] [NeZero p] (o : ℤ) :
    lwrUnifEx (fun x : ZMod q => if roundToZMod q p o (x + 1) ≠ roundToZMod q p o x then (1 : ℝ) else 0) ≤
      (p : ℝ) / (q : ℝ) := by
  have hqPos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (NeZero.pos q)
  let level (k : ℕ) : ℤ := ((p : ℤ) * (k : ℤ) + o) / (q : ℤ)
  have hrises : ∀ k : ℕ, level k ≤ level (k + 1) := fun k =>
    Int.ediv_le_ediv hqPos (by push_cast; linarith [Int.natCast_nonneg p])
  have htotal : level q = level 0 + (p : ℤ) := by
    dsimp only [level]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    rw [add_comm ((p : ℤ) * (q : ℤ)) o, mul_comm (p : ℤ) (q : ℤ),
        Int.add_mul_ediv_left _ _ hqPos.ne']
  have hbij : Function.Bijective (fun i : Fin q => (i.val : ZMod q)) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨fun x => ⟨⟨x.val, x.val_lt⟩, ZMod.natCast_zmod_val x⟩, by simp⟩
  rw [← lwrUnifEx_bijective _ hbij]
  calc lwrUnifEx (fun i : Fin q => if roundToZMod q p o ((i.val : ZMod q) + 1) ≠
          roundToZMod q p o (i.val : ZMod q) then (1 : ℝ) else 0)
      ≤ lwrUnifEx (fun i : Fin q => (level (i.val + 1) : ℝ) - (level i.val : ℝ)) := by
        apply lwrUnifEx_mono; intro i
        split_ifs with hdiff
        · have hne : level (i.val + 1) ≠ level i.val := by
            intro heq; apply hdiff
            have h1 : ((i.val : ZMod q) + 1) = (((i.val + 1 : ℕ) : ℤ) : ZMod q) := by push_cast; rfl
            have h2 : (i.val : ZMod q) = (((i.val : ℕ) : ℤ) : ZMod q) := by push_cast; rfl
            rw [h1, h2, lwr_roundToZMod_intCast, lwr_roundToZMod_intCast]
            exact congrArg (fun z : ℤ => (z : ZMod p)) heq
          have hge1 : (1 : ℤ) ≤ level (i.val + 1) - level i.val := by
            have := lt_of_le_of_ne (hrises i.val) hne.symm; omega
          exact_mod_cast hge1
        · exact sub_nonneg.mpr (Int.cast_le.mpr (hrises i.val))
    _ = (p : ℝ) / (q : ℝ) := by
        unfold lwrUnifEx
        rw [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k => (level (k + 1) : ℝ) - (level k : ℝ)) q,
            Finset.sum_range_sub (fun k => (level k : ℝ)) q, htotal]
        push_cast; ring

/-- **Step 1c (`Divergence.lean`, `pr_moves` & `ex_not_stays`)**: -/
private theorem lwr_pr_moves {q p : ℕ} [NeZero q] [NeZero p] (o e : ℤ) :
    lwrUnifEx (fun x : ZMod q => if roundToZMod q p o (x + (e : ZMod q)) ≠ roundToZMod q p o x then (1 : ℝ) else 0) ≤
      (e.natAbs : ℝ) * ((p : ℝ) / (q : ℝ)) := by
  have hfwd : ∀ d : ℕ,
      lwrUnifEx (fun x : ZMod q => if roundToZMod q p o (x + (d : ZMod q)) ≠ roundToZMod q p o x then (1 : ℝ) else 0) ≤
      (d : ℝ) * ((p : ℝ) / (q : ℝ)) := by
    intro d
    induction d with
    | zero => simp [lwrUnifEx]
    | succ d ih =>
      have hlast : lwrUnifEx (fun x : ZMod q =>
          if roundToZMod q p o (x + (d : ZMod q) + 1) ≠ roundToZMod q p o (x + (d : ZMod q)) then (1 : ℝ) else 0) ≤
          (p : ℝ) / (q : ℝ) := by
        rw [lwrUnifEx_add_right (d : ZMod q) (fun y : ZMod q =>
          if roundToZMod q p o (y + 1) ≠ roundToZMod q p o y then (1 : ℝ) else 0)]
        exact lwr_pr_boundary o
      have hstep : lwrUnifEx (fun x : ZMod q =>
          if roundToZMod q p o (x + ((d + 1 : ℕ) : ZMod q)) ≠ roundToZMod q p o x then (1 : ℝ) else 0) ≤
          lwrUnifEx (fun x : ZMod q =>
            (if roundToZMod q p o (x + (d : ZMod q)) ≠ roundToZMod q p o x then (1 : ℝ) else 0) +
            (if roundToZMod q p o (x + (d : ZMod q) + 1) ≠ roundToZMod q p o (x + (d : ZMod q)) then (1 : ℝ) else 0)) := by
        apply lwrUnifEx_mono; intro x
        have hcast : x + ((d + 1 : ℕ) : ZMod q) = x + (d : ZMod q) + 1 := by push_cast; ring
        rw [hcast]
        by_cases h1 : roundToZMod q p o (x + (d : ZMod q)) = roundToZMod q p o x
        · by_cases h2 : roundToZMod q p o (x + (d : ZMod q) + 1) = roundToZMod q p o (x + (d : ZMod q))
          · simp [h1, h2]
          · simp [h1]
        · split_ifs <;> norm_num
      rw [lwrUnifEx_add] at hstep
      have hcastR : ((d + 1 : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ)) = (d : ℝ) * ((p : ℝ) / (q : ℝ)) + (p : ℝ) / (q : ℝ) := by
        push_cast; ring
      linarith
  rcases e.eq_nat_or_neg with ⟨d, rfl | rfl⟩
  · simpa using hfwd d
  · have hshift : lwrUnifEx (fun x : ZMod q =>
        if roundToZMod q p o (x + ((-(d : ℤ) : ℤ) : ZMod q)) ≠ roundToZMod q p o x then (1 : ℝ) else 0) =
        lwrUnifEx (fun y : ZMod q =>
          if roundToZMod q p o (y + (d : ZMod q)) ≠ roundToZMod q p o y then (1 : ℝ) else 0) := by
      have h1 := lwrUnifEx_add_right (d : ZMod q) (fun x : ZMod q =>
        if roundToZMod q p o (x + ((-(d : ℤ) : ℤ) : ZMod q)) ≠ roundToZMod q p o x then (1 : ℝ) else 0)
      rw [← h1]
      refine congrArg lwrUnifEx (funext fun y => ?_)
      have hcancel : y + (d : ZMod q) + ((-(d : ℤ) : ℤ) : ZMod q) = y := by push_cast; ring
      rw [hcancel]
      by_cases h : roundToZMod q p o y = roundToZMod q p o (y + (d : ZMod q)) <;> simp [h, eq_comm]
    rw [hshift]
    simpa using hfwd d

private theorem lwr_ex_not_stays {q p η : ℕ} [NeZero q] [NeZero p] (o : ℤ)
    {ψ : Fin (2 * η + 1) → ℝ} (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * η + 1), ψ i = 1) :
    lwrUnifEx (fun x : ZMod q => 1 - lwrStays q p o ψ x) ≤ (η : ℝ) * ((p : ℝ) / (q : ℝ)) := by
  have h1 : ∀ x : ZMod q, 1 - lwrStays q p o ψ x =
      lwrPmfEx ψ (fun i : Fin (2 * η + 1) =>
        if roundToZMod q p o (x + (((i.val : ℤ) - (η : ℤ) : ℤ) : ZMod q)) ≠ roundToZMod q p o x
          then (1 : ℝ) else 0) := by
    intro x; unfold lwrStays lwrPmfEx
    rw [show (1 : ℝ) - ∑ i : Fin (2 * η + 1), ψ i *
        (if roundToZMod q p o (x + (((i.val : ℤ) - (η : ℤ) : ℤ) : ZMod q)) = roundToZMod q p o x then (1 : ℝ) else 0) =
        (∑ i : Fin (2 * η + 1), ψ i) - ∑ i : Fin (2 * η + 1), ψ i *
        (if roundToZMod q p o (x + (((i.val : ℤ) - (η : ℤ) : ℤ) : ZMod q)) = roundToZMod q p o x then (1 : ℝ) else 0)
        from by rw [hψ1], ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    by_cases h : roundToZMod q p o (x + (((i.val : ℤ) - (η : ℤ) : ℤ) : ZMod q)) = roundToZMod q p o x
    · rw [ite_eq_left h, ite_eq_right (not_not.mpr h)]; ring
    · rw [ite_eq_right h, ite_eq_left h]; ring
  simp_rw [h1]
  rw [lwrUnifEx_pmfEx_comm]
  calc lwrPmfEx ψ (fun i => lwrUnifEx (fun x : ZMod q =>
          if roundToZMod q p o (x + (((i.val : ℤ) - (η : ℤ) : ℤ) : ZMod q)) ≠ roundToZMod q p o x
            then (1 : ℝ) else 0))
      ≤ ∑ i : Fin (2 * η + 1), ψ i * ((η : ℝ) * ((p : ℝ) / (q : ℝ))) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hψ0 i)
        refine le_trans (lwr_pr_moves o ((i.val : ℤ) - (η : ℤ))) ?_
        have hle : (((i.val : ℤ) - (η : ℤ)).natAbs : ℝ) ≤ (η : ℝ) := by
          have : ((i.val : ℤ) - (η : ℤ)).natAbs ≤ η := by have := i.isLt; omega
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right hle (by positivity)
    _ = (η : ℝ) * ((p : ℝ) / (q : ℝ)) := by rw [← Finset.sum_mul, hψ1, one_mul]

/-- **Step 1d (`Divergence.lean`, `divergence_le` & `sq_ex_correct_le`)**: -/
private theorem lwr_divergence_le {m q p η : ℕ} [NeZero q] [NeZero p] (o : ℤ)
    {ψ : Fin (2 * η + 1) → ℝ} (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * η + 1), ψ i = 1)
    (hmed : LWRMedianZero ψ) (hm1 : 1 ≤ m) (hcoarse : 2 * m * η * p ≤ q) :
    (lwrUnifEx (fun x : ZMod q => (lwrStays q p o ψ x)⁻¹)) ^ m ≤ 4 := by
  have hwide : 2 * η * p ≤ q := le_trans (by
    calc 2 * η * p = 2 * 1 * η * p := by ring
      _ ≤ 2 * m * η * p := by gcongr) hcoarse
  have hhalf := lwr_half_le_stays (q := q) (p := p) (o := o) hψ0 hmed hwide
  have hone : lwrUnifEx (fun x : ZMod q => (lwrStays q p o ψ x)⁻¹) ≤
      2 * ((η : ℝ) * ((p : ℝ) / (q : ℝ))) + 1 := by
    calc lwrUnifEx (fun x : ZMod q => (lwrStays q p o ψ x)⁻¹)
        ≤ lwrUnifEx (fun x : ZMod q => 2 * (1 - lwrStays q p o ψ x) + 1) := by
          apply lwrUnifEx_mono; intro x
          have hxPos : 0 < lwrStays q p o ψ x := by linarith [hhalf x]
          have hx1 : lwrStays q p o ψ x ≤ 1 := lwr_stays_le_one hψ0 hψ1 x
          rw [inv_le_iff_one_le_mul₀ hxPos]
          nlinarith [hhalf x, hx1]
      _ = 2 * lwrUnifEx (fun x : ZMod q => 1 - lwrStays q p o ψ x) + 1 := by
          rw [lwrUnifEx_add, lwrUnifEx_mul_left, lwrUnifEx_const]
      _ ≤ 2 * ((η : ℝ) * ((p : ℝ) / (q : ℝ))) + 1 := by
          linarith [lwr_ex_not_stays (q := q) (p := p) o hψ0 hψ1]
  have hsmall : (m : ℝ) * (2 * ((η : ℝ) * ((p : ℝ) / (q : ℝ)))) ≤ 1 := by
    have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    have heq : (m : ℝ) * (2 * ((η : ℝ) * ((p : ℝ) / (q : ℝ)))) =
        ((2 * m * η * p : ℕ) : ℝ) / (q : ℝ) := by push_cast; ring
    rw [heq, div_le_one hqPos]
    exact_mod_cast hcoarse
  calc (lwrUnifEx (fun x : ZMod q => (lwrStays q p o ψ x)⁻¹)) ^ m
      ≤ (Real.exp (2 * ((η : ℝ) * ((p : ℝ) / (q : ℝ))))) ^ m :=
        pow_le_pow_left₀ (lwrUnifEx_nonneg fun x => inv_nonneg.mpr (lwr_stays_nonneg hψ0 x))
          (le_trans hone (Real.add_one_le_exp _)) m
    _ = Real.exp ((m : ℝ) * (2 * ((η : ℝ) * ((p : ℝ) / (q : ℝ))))) := (Real.exp_nat_mul _ m).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hsmall
    _ ≤ 4 := by linarith [Real.exp_one_lt_three]

private theorem lwr_sq_ex_correct_le {m q p η : ℕ} [NeZero q] [NeZero p] (o : ℤ)
    {ψ : Fin (2 * η + 1) → ℝ} (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * η + 1), ψ i = 1)
    (hmed : LWRMedianZero ψ) (hm1 : 1 ≤ m) (hcoarse : 2 * m * η * p ≤ q)
    (H : (Fin m → ZMod p) → (Fin m → ZMod q) → ℝ) :
    (lwrUnifEx (fun v : Fin m → ZMod q => H (fun i => roundToZMod q p o (v i)) v)) ^ 2 ≤
      4 * lwrUnifEx (fun v : Fin m → ZMod q =>
        lwrPmfEx (lwrIidPMF (lwrNarrowModPMF (q := q) ψ)) (fun e : Fin m → ZMod q =>
          H (fun i => roundToZMod q p o (v i)) (v - e) ^ 2)) := by
  have hwide : 2 * η * p ≤ q := le_trans (by
    calc 2 * η * p = 2 * 1 * η * p := by ring
      _ ≤ 2 * m * η * p := by gcongr) hcoarse
  let P (v : Fin m → ZMod q) : ℝ := ∏ i : Fin m, lwrStays q p o ψ (v i)
  have hPpos : ∀ v, 0 < P v := fun v =>
    Finset.prod_pos fun i _ => by linarith [lwr_half_le_stays (q := q) (p := p) (o := o) hψ0 hmed hwide (v i)]
  have hcs := lwrUnifEx_mul_sq_le
    (fun v : Fin m → ZMod q => (Real.sqrt (P v))⁻¹)
    (fun v : Fin m → ZMod q => Real.sqrt (P v) * H (fun i => roundToZMod q p o (v i)) v)
  have hprodId : (fun v : Fin m → ZMod q =>
      (Real.sqrt (P v))⁻¹ * (Real.sqrt (P v) * H (fun i => roundToZMod q p o (v i)) v)) =
      fun v => H (fun i => roundToZMod q p o (v i)) v := by
    funext v; rw [inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hPpos v)).ne']
  have hsq1 : (fun v : Fin m → ZMod q => ((Real.sqrt (P v))⁻¹) ^ 2) = fun v => (P v)⁻¹ := by
    funext v; rw [inv_pow, Real.sq_sqrt (hPpos v).le]
  have hsq2 : (fun v : Fin m → ZMod q =>
      (Real.sqrt (P v) * H (fun i => roundToZMod q p o (v i)) v) ^ 2) =
      fun v => P v * H (fun i => roundToZMod q p o (v i)) v ^ 2 := by
    funext v; rw [mul_pow, Real.sq_sqrt (hPpos v).le]
  rw [hprodId, hsq1, hsq2] at hcs
  have hdiv : lwrUnifEx (fun v : Fin m → ZMod q => (P v)⁻¹) ≤ 4 := by
    have hinvProd : (fun v : Fin m → ZMod q => (P v)⁻¹) =
        fun v => ∏ i : Fin m, (lwrStays q p o ψ (v i))⁻¹ := by
      funext v; dsimp only [P]; rw [Finset.prod_inv_distrib]
    rw [hinvProd, lwrUnifEx_pi_prod (fun _ : Fin m => fun x : ZMod q => (lwrStays q p o ψ x)⁻¹),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact lwr_divergence_le o hψ0 hψ1 hmed hm1 hcoarse
  have hPeq : ∀ v : Fin m → ZMod q,
      P v = lwrPmfEx (lwrIidPMF (lwrNarrowModPMF (q := q) ψ)) (fun e : Fin m → ZMod q =>
        if ∀ i : Fin m, roundToZMod q p o (v i + e i) = roundToZMod q p o (v i) then (1 : ℝ) else 0) := by
    intro v
    have hcoord : ∀ x : ZMod q, lwrStays q p o ψ x =
        lwrPmfEx (lwrNarrowModPMF (q := q) ψ) (fun e : ZMod q =>
          if roundToZMod q p o (x + e) = roundToZMod q p o x then (1 : ℝ) else 0) := by
      intro x; rw [lwrPmfEx_narrowMod]; rfl
    dsimp only [P]
    simp_rw [hcoord]
    unfold lwrPmfEx lwrIidPMF
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    dsimp only
    by_cases hall : ∀ i : Fin m, roundToZMod q p o (v i + e i) = roundToZMod q p o (v i)
    · rw [ite_eq_left hall]; exact Finset.prod_eq_one fun i _ => ite_eq_left (hall i)
    · rw [ite_eq_right hall]
      push Not at hall; rcases hall with ⟨i₀, hi₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
  have hkeep : lwrUnifEx (fun v : Fin m → ZMod q => P v * H (fun i => roundToZMod q p o (v i)) v ^ 2) ≤
      lwrUnifEx (fun v : Fin m → ZMod q =>
        lwrPmfEx (lwrIidPMF (lwrNarrowModPMF (q := q) ψ)) (fun e : Fin m → ZMod q =>
          H (fun i => roundToZMod q p o (v i)) (v - e) ^ 2)) := by
    have hL : lwrUnifEx (fun v : Fin m → ZMod q => P v * H (fun i => roundToZMod q p o (v i)) v ^ 2) =
        lwrPmfEx (lwrIidPMF (lwrNarrowModPMF (q := q) ψ)) (fun e : Fin m → ZMod q =>
          lwrUnifEx (fun v : Fin m → ZMod q =>
            (if ∀ i : Fin m, roundToZMod q p o (v i + e i) = roundToZMod q p o (v i) then (1 : ℝ) else 0) *
              H (fun i => roundToZMod q p o (v i)) v ^ 2)) := by
      rw [← lwrUnifEx_pmfEx_comm]
      refine congrArg lwrUnifEx (funext fun v => ?_)
      rw [hPeq v]; unfold lwrPmfEx; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hL, lwrUnifEx_pmfEx_comm]
    refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_
      (lwrIidPMF_nonneg (lwrNarrowModPMF_nonneg hψ0) e)
    dsimp only
    rw [← lwrUnifEx_add_right e (fun v : Fin m → ZMod q =>
      H (fun i => roundToZMod q p o (v i)) (v - e) ^ 2)]
    apply lwrUnifEx_mono; intro v
    split_ifs with hsame
    · rw [one_mul, add_sub_cancel_right]
      have hfn : (fun i : Fin m => roundToZMod q p o ((v + e) i)) =
          fun i : Fin m => roundToZMod q p o (v i) := funext hsame
      rw [hfn]
    · rw [zero_mul]; exact sq_nonneg _
  exact le_trans hcs (mul_le_mul hdiv hkeep
    (lwrUnifEx_nonneg fun v => mul_nonneg (hPpos v).le (sq_nonneg _)) (by norm_num))

/-! #### Step 2 (`Square.lean` — Lemma 8.2) -/

private def lwrGap {m' n q : ℕ} [NeZero q]
    (D : Matrix (Fin m') (Fin n) (ZMod q) → (Fin m' → ZMod q) → ℝ)
    (s : Fin n → ZMod q) (e : Fin m' → ZMod q) : ℝ :=
  lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) => D A (A *ᵥ s + e)) -
    lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) => lwrUnifEx (fun b : Fin m' → ZMod q => D A b))

def lwrScore {m' n q : ℕ} [NeZero q]
    (D : Matrix (Fin m') (Fin n) (ZMod q) → (Fin m' → ZMod q) → ℝ)
    (A : Matrix (Fin m') (Fin n) (ZMod q)) (b : Fin m' → ZMod q)
    (z : Fin n → ZMod q) (h : ZMod q) : ℝ :=
  lwrUnifEx (fun u : Fin m' → ZMod q => D (A + Matrix.vecMulVec u z) (b + h • u)) -
    lwrUnifEx (fun u : Fin m' → ZMod q => D (A + Matrix.vecMulVec u z) (b + (h + 1) • u))

def lwrTwoQuestions {m' n q : ℕ} [NeZero q]
    (D : Matrix (Fin m') (Fin n) (ZMod q) → (Fin m' → ZMod q) → ℝ)
    (A : Matrix (Fin m') (Fin n) (ZMod q)) (b : Fin m' → ZMod q)
    (Z : Matrix (Fin 2) (Fin n) (ZMod q)) (h : Fin 2 → ZMod q) : ℝ :=
  (1 + lwrScore D A b (Z 0) (h 0) * lwrScore D A b (Z 1) (h 1)) / 2

private theorem lwrTwoQuestions_bounds {m' n q : ℕ} [NeZero q]
    {D : Matrix (Fin m') (Fin n) (ZMod q) → (Fin m' → ZMod q) → ℝ}
    (hD0 : ∀ A b, 0 ≤ D A b) (hD1 : ∀ A b, D A b ≤ 1)
    (A : Matrix (Fin m') (Fin n) (ZMod q)) (b : Fin m' → ZMod q)
    (Z : Matrix (Fin 2) (Fin n) (ZMod q)) (h : Fin 2 → ZMod q) :
    0 ≤ lwrTwoQuestions D A b Z h ∧ lwrTwoQuestions D A b Z h ≤ 1 := by
  have hsc : ∀ z t, |lwrScore D A b z t| ≤ 1 := fun z t => by
    unfold lwrScore
    have ha0 : 0 ≤ lwrUnifEx (fun u : Fin m' → ZMod q => D (A + Matrix.vecMulVec u z) (b + t • u)) :=
      lwrUnifEx_nonneg fun _ => hD0 _ _
    have ha1 : lwrUnifEx (fun u : Fin m' → ZMod q => D (A + Matrix.vecMulVec u z) (b + t • u)) ≤ 1 :=
      lwrUnifEx_le_const fun _ => hD1 _ _
    have hb0 : 0 ≤ lwrUnifEx (fun u : Fin m' → ZMod q => D (A + Matrix.vecMulVec u z) (b + (t + 1) • u)) :=
      lwrUnifEx_nonneg fun _ => hD0 _ _
    have hb1 : lwrUnifEx (fun u : Fin m' → ZMod q => D (A + Matrix.vecMulVec u z) (b + (t + 1) • u)) ≤ 1 :=
      lwrUnifEx_le_const fun _ => hD1 _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod : |lwrScore D A b (Z 0) (h 0) * lwrScore D A b (Z 1) (h 1)| ≤ 1 := by
    rw [abs_mul]
    calc |lwrScore D A b (Z 0) (h 0)| * |lwrScore D A b (Z 1) (h 1)|
        ≤ 1 * 1 := mul_le_mul (hsc _ _) (hsc _ _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rcases abs_le.mp hprod with ⟨hlo, hhi⟩
  unfold lwrTwoQuestions
  exact ⟨by linarith, by linarith⟩

private theorem lwrEx_twoQuestions {m' n q : ℕ} [NeZero q]
    (D : Matrix (Fin m') (Fin n) (ZMod q) → (Fin m' → ZMod q) → ℝ)
    (A : Matrix (Fin m') (Fin n) (ZMod q)) (b : Fin m' → ZMod q)
    (φ : ZMod q → ℝ) (hφ1 : ∑ e : ZMod q, φ e = 1) (s : Fin n → ZMod q) :
    lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
      lwrPmfEx (lwrIidPMF φ) (fun e' : Fin 2 → ZMod q => lwrTwoQuestions D A b Z (Z *ᵥ s + e'))) =
    (1 + (lwrUnifEx (fun z : Fin n → ZMod q => lwrPmfEx φ (fun e₀ : ZMod q => lwrScore D A b z (z ⬝ᵥ s + e₀)))) ^ 2) / 2 := by
  have hsplit : ∀ Z : Matrix (Fin 2) (Fin n) (ZMod q),
      lwrPmfEx (lwrIidPMF φ) (fun e' : Fin 2 → ZMod q => lwrTwoQuestions D A b Z (Z *ᵥ s + e')) =
      (1 + (lwrPmfEx φ (fun e₀ : ZMod q => lwrScore D A b (Z 0) (Z 0 ⬝ᵥ s + e₀))) *
           (lwrPmfEx φ (fun e₁ : ZMod q => lwrScore D A b (Z 1) (Z 1 ⬝ᵥ s + e₁)))) / 2 := by
    intro Z
    unfold lwrTwoQuestions lwrPmfEx lwrIidPMF
    have hsum1 : ∑ e' : Fin 2 → ZMod q, (∏ i : Fin 2, φ (e' i)) = 1 :=
      lwrIidPMF_sum_eq_one hφ1
    have hrew : ∑ e' : Fin 2 → ZMod q, (∏ i : Fin 2, φ (e' i)) *
        ((1 + lwrScore D A b (Z 0) ((Z *ᵥ s + e') 0) * lwrScore D A b (Z 1) ((Z *ᵥ s + e') 1)) / 2) =
        ((∑ e' : Fin 2 → ZMod q, ∏ i : Fin 2, φ (e' i)) +
          ∑ e' : Fin 2 → ZMod q, (∏ i : Fin 2, φ (e' i)) *
            (lwrScore D A b (Z 0) (Z 0 ⬝ᵥ s + e' 0) * lwrScore D A b (Z 1) (Z 1 ⬝ᵥ s + e' 1))) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun e' _ => ?_
      simp only [Pi.add_apply, Matrix.mulVec]; ring
    rw [hrew, hsum1]
    congr 1; congr 1
    let pairEq : (ZMod q × ZMod q) ≃ (Fin 2 → ZMod q) :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun v => (v 0, v 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun v => funext fun i => by fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv pairEq _ _ (fun _ => rfl), Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e₀ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    simp only [pairEq, Equiv.coe_fn_mk, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp_rw [hsplit]
  let matEq : ((Fin n → ZMod q) × (Fin n → ZMod q)) ≃ Matrix (Fin 2) (Fin n) (ZMod q) :=
    { toFun := fun p => Matrix.of ![p.1, p.2]
      invFun := fun Z => (Z 0, Z 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun Z => by ext i j; fin_cases i <;> rfl }
  have hreidx :
      lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
        (1 + lwrPmfEx φ (fun e₀ => lwrScore D A b (Z 0) (Z 0 ⬝ᵥ s + e₀)) *
             lwrPmfEx φ (fun e₁ => lwrScore D A b (Z 1) (Z 1 ⬝ᵥ s + e₁))) / 2) =
      lwrUnifEx (fun z₀ : Fin n → ZMod q => lwrUnifEx (fun z₁ : Fin n → ZMod q =>
        (1 + lwrPmfEx φ (fun e₀ => lwrScore D A b z₀ (z₀ ⬝ᵥ s + e₀)) *
             lwrPmfEx φ (fun e₁ => lwrScore D A b z₁ (z₁ ⬝ᵥ s + e₁))) / 2)) :=
    (lwrUnifEx_bijective matEq matEq.bijective _).symm.trans
      (lwrUnifEx_prod (fun z₀ z₁ =>
        (1 + lwrPmfEx φ (fun e₀ => lwrScore D A b z₀ (z₀ ⬝ᵥ s + e₀)) *
             lwrPmfEx φ (fun e₁ => lwrScore D A b z₁ (z₁ ⬝ᵥ s + e₁))) / 2))
  rw [hreidx]
  have hsimp : (fun z₀ : Fin n → ZMod q => lwrUnifEx (fun z₁ : Fin n → ZMod q =>
      (1 + lwrPmfEx φ (fun e₀ => lwrScore D A b z₀ (z₀ ⬝ᵥ s + e₀)) *
           lwrPmfEx φ (fun e₁ => lwrScore D A b z₁ (z₁ ⬝ᵥ s + e₁))) / 2)) =
      fun z₀ => (1 + lwrPmfEx φ (fun e₀ => lwrScore D A b z₀ (z₀ ⬝ᵥ s + e₀)) *
        lwrUnifEx (fun z₁ => lwrPmfEx φ (fun e₁ => lwrScore D A b z₁ (z₁ ⬝ᵥ s + e₁)))) / 2 := by
    funext z₀
    have hdiv : ∀ f : (Fin n → ZMod q) → ℝ, lwrUnifEx (fun z₁ => (1 + f z₁) / 2) = (1 + lwrUnifEx f) / 2 := by
      intro f
      have : (fun z₁ => (1 + f z₁) / 2) = fun z₁ => (1 / 2 : ℝ) * (1 + f z₁) := funext fun _ => by ring
      rw [this, lwrUnifEx_mul_left, lwrUnifEx_add, lwrUnifEx_const]; ring
    rw [hdiv, lwrUnifEx_mul_left]
  rw [hsimp]
  have hdiv2 : ∀ f : (Fin n → ZMod q) → ℝ, lwrUnifEx (fun z₀ => (1 + f z₀) / 2) = (1 + lwrUnifEx f) / 2 := by
    intro f
    have : (fun z₀ => (1 + f z₀) / 2) = fun z₀ => (1 / 2 : ℝ) * (1 + f z₀) := funext fun _ => by ring
    rw [this, lwrUnifEx_mul_left, lwrUnifEx_add, lwrUnifEx_const]; ring
  rw [hdiv2]
  have hmulR : lwrUnifEx (fun z₀ : Fin n → ZMod q =>
      lwrPmfEx φ (fun e₀ => lwrScore D A b z₀ (z₀ ⬝ᵥ s + e₀)) *
      lwrUnifEx (fun z₁ : Fin n → ZMod q => lwrPmfEx φ (fun e₁ => lwrScore D A b z₁ (z₁ ⬝ᵥ s + e₁)))) =
      (lwrUnifEx (fun z : Fin n → ZMod q => lwrPmfEx φ (fun e₀ => lwrScore D A b z (z ⬝ᵥ s + e₀)))) ^ 2 := by
    set c := lwrUnifEx (fun z₁ : Fin n → ZMod q => lwrPmfEx φ (fun e₁ => lwrScore D A b z₁ (z₁ ⬝ᵥ s + e₁)))
    have : (fun z₀ => lwrPmfEx φ (fun e₀ => lwrScore D A b z₀ (z₀ ⬝ᵥ s + e₀)) * c) =
        fun z₀ => c * lwrPmfEx φ (fun e₀ => lwrScore D A b z₀ (z₀ ⬝ᵥ s + e₀)) := funext fun _ => mul_comm _ _
    rw [this, lwrUnifEx_mul_left]; ring
  rw [hmulR]

private theorem lwrScore_random {m' n q : ℕ} [NeZero q]
    (D : Matrix (Fin m') (Fin n) (ZMod q) → (Fin m' → ZMod q) → ℝ)
    (A : Matrix (Fin m') (Fin n) (ZMod q)) (b : Fin m' → ZMod q) :
    lwrUnifEx (fun z : Fin n → ZMod q => lwrUnifEx (fun h : ZMod q => lwrScore D A b z h)) = 0 := by
  have hinner : ∀ z : Fin n → ZMod q, lwrUnifEx (fun h : ZMod q => lwrScore D A b z h) = 0 := by
    intro z; unfold lwrScore
    rw [lwrUnifEx_sub, lwrUnifEx_add_right (1 : ZMod q)
      (fun h : ZMod q => lwrUnifEx (fun u : Fin m' → ZMod q => D (A + Matrix.vecMulVec u z) (b + h • u))),
      sub_self]
  simp_rw [hinner]
  exact lwrUnifEx_const 0

private theorem lwrScore_exact {m' n q : ℕ} [NeZero q]
    (D : Matrix (Fin m') (Fin n) (ZMod q) → (Fin m' → ZMod q) → ℝ)
    (s : Fin n → ZMod q) (e : Fin m' → ZMod q) :
    lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
      lwrUnifEx (fun z : Fin n → ZMod q => lwrScore D A (A *ᵥ s + e) z (z ⬝ᵥ s))) =
    lwrGap D s e := by
  rw [lwrUnifEx_comm]
  have hforZ : ∀ z : Fin n → ZMod q,
      lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) => lwrScore D A (A *ᵥ s + e) z (z ⬝ᵥ s)) =
      lwrGap D s e := by
    intro z
    have hasked : ∀ t : ZMod q,
        lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
          lwrUnifEx (fun u : Fin m' → ZMod q =>
            D (A + Matrix.vecMulVec u z) (A *ᵥ s + e + (z ⬝ᵥ s + t) • u))) =
        lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
          lwrUnifEx (fun u : Fin m' → ZMod q => D A (A *ᵥ s + e + t • u))) := by
      intro t
      rw [lwrUnifEx_comm]
      refine Eq.trans (congrArg lwrUnifEx (funext fun u => ?_)) (lwrUnifEx_comm _)
      rw [← lwrUnifEx_add_right (Matrix.vecMulVec u z)
        (fun A : Matrix (Fin m') (Fin n) (ZMod q) => D A (A *ᵥ s + e + t • u))]
      refine congrArg lwrUnifEx (funext fun A => ?_)
      congr 1
      rw [lwr_add_vecMulVec_mulVec, add_smul]; abel
    unfold lwrScore
    rw [lwrUnifEx_sub]
    have h0 := hasked 0
    have h1 := hasked 1
    simp only [add_zero, zero_smul] at h0
    simp only [one_smul] at h1
    rw [h0, h1]
    have hconst : lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
        lwrUnifEx (fun _ : Fin m' → ZMod q => D A (A *ᵥ s + e))) =
        lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) => D A (A *ᵥ s + e)) := by
      refine congrArg lwrUnifEx (funext fun A => lwrUnifEx_const _)
    have hshift : lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
        lwrUnifEx (fun u : Fin m' → ZMod q => D A (A *ᵥ s + e + u))) =
        lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
          lwrUnifEx (fun b : Fin m' → ZMod q => D A b)) := by
      refine congrArg lwrUnifEx (funext fun A => lwrUnifEx_add_left (A *ᵥ s + e) (fun b => D A b))
    rw [hconst, hshift]; rfl
  simp_rw [hforZ]
  exact lwrUnifEx_const _

private theorem lwrTwoQuestions_random {m' n q : ℕ} [NeZero q]
    (D : Matrix (Fin m') (Fin n) (ZMod q) → (Fin m' → ZMod q) → ℝ) :
    lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
      lwrUnifEx (fun b : Fin m' → ZMod q =>
        lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
          lwrUnifEx (fun h : Fin 2 → ZMod q => lwrTwoQuestions D A b Z h)))) = 1 / 2 := by
  let unifZ : ZMod q → ℝ := fun _ => 1 / (Fintype.card (ZMod q) : ℝ)
  have hunifZ1 : ∑ x : ZMod q, unifZ x = 1 := by
    unfold unifZ
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hforAB : ∀ (A : Matrix (Fin m') (Fin n) (ZMod q)) (b : Fin m' → ZMod q),
      lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
        lwrUnifEx (fun h : Fin 2 → ZMod q => lwrTwoQuestions D A b Z h)) = 1 / 2 := by
    intro A b
    have h := lwrEx_twoQuestions D A b unifZ hunifZ1 0
    have hlhs : lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
        lwrPmfEx (lwrIidPMF unifZ) (fun e' : Fin 2 → ZMod q => lwrTwoQuestions D A b Z (Z *ᵥ 0 + e'))) =
        lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
          lwrUnifEx (fun h : Fin 2 → ZMod q => lwrTwoQuestions D A b Z h)) := by
      refine congrArg lwrUnifEx (funext fun Z => ?_)
      unfold lwrPmfEx lwrIidPMF lwrUnifEx unifZ
      simp only [Matrix.mulVec_zero, zero_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        _root_.one_div_pow, Fintype.card_fun, Nat.cast_pow, ← Finset.mul_sum]
    have hrhs : lwrUnifEx (fun z : Fin n → ZMod q =>
        lwrPmfEx unifZ (fun e₀ : ZMod q => lwrScore D A b z (z ⬝ᵥ 0 + e₀))) = 0 := by
      have : (fun z : Fin n → ZMod q => lwrPmfEx unifZ (fun e₀ : ZMod q => lwrScore D A b z (z ⬝ᵥ 0 + e₀))) =
          fun z => lwrUnifEx (fun h : ZMod q => lwrScore D A b z h) := by
        funext z; unfold lwrPmfEx lwrUnifEx unifZ
        simp only [dotProduct_zero, zero_add, ← Finset.mul_sum]
      rw [this]; exact lwrScore_random D A b
    rw [hlhs, hrhs] at h; linarith
  simp_rw [hforAB]
  rw [lwrUnifEx_const, lwrUnifEx_const]

private theorem lwrTwoQuestions_real {m' n q : ℕ} [NeZero q]
    (D : Matrix (Fin m') (Fin n) (ZMod q) → (Fin m' → ZMod q) → ℝ)
    (A : Matrix (Fin m') (Fin n) (ZMod q)) (b : Fin m' → ZMod q)
    (φ : ZMod q → ℝ) (hφ1 : ∑ e : ZMod q, φ e = 1) (s : Fin n → ZMod q) :
    (1 / 2 : ℝ) ≤ lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
      lwrPmfEx (lwrIidPMF φ) (fun e' : Fin 2 → ZMod q => lwrTwoQuestions D A b Z (Z *ᵥ s + e'))) := by
  rw [lwrEx_twoQuestions D A b φ hφ1 s]
  linarith [sq_nonneg (lwrUnifEx (fun z : Fin n → ZMod q =>
    lwrPmfEx φ (fun e₀ : ZMod q => lwrScore D A b z (z ⬝ᵥ s + e₀))))]

private theorem lwrTwoQuestions_exact {m' n q : ℕ} [NeZero q]
    (D : Matrix (Fin m') (Fin n) (ZMod q) → (Fin m' → ZMod q) → ℝ)
    (s : Fin n → ZMod q) (e : Fin m' → ZMod q) :
    (1 + lwrGap D s e ^ 2) / 2 ≤
      lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
        lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
          lwrTwoQuestions D A (A *ᵥ s + e) Z (Z *ᵥ s))) := by
  let delta0 : ZMod q → ℝ := fun x => if x = 0 then 1 else 0
  have hdelta01 : ∑ x : ZMod q, delta0 x = 1 := by simp [delta0]
  have hforA : ∀ A : Matrix (Fin m') (Fin n) (ZMod q),
      lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
        lwrTwoQuestions D A (A *ᵥ s + e) Z (Z *ᵥ s)) =
      (1 + (lwrUnifEx (fun z : Fin n → ZMod q => lwrScore D A (A *ᵥ s + e) z (z ⬝ᵥ s))) ^ 2) / 2 := by
    intro A
    have h := lwrEx_twoQuestions D A (A *ᵥ s + e) delta0 hdelta01 s
    have hL : ∀ Z : Matrix (Fin 2) (Fin n) (ZMod q),
        lwrPmfEx (lwrIidPMF delta0) (fun e' : Fin 2 → ZMod q => lwrTwoQuestions D A (A *ᵥ s + e) Z (Z *ᵥ s + e')) =
        lwrTwoQuestions D A (A *ᵥ s + e) Z (Z *ᵥ s) := by
      intro Z; unfold lwrPmfEx lwrIidPMF delta0
      rw [Finset.sum_eq_single (0 : Fin 2 → ZMod q)]
      · simp
      · intro e' _ hne
        have hex : ∃ i : Fin 2, e' i ≠ 0 := by by_contra h0; push Not at h0; exact hne (funext h0)
        rcases hex with ⟨i₀, hi₀⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), zero_mul]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hR : ∀ z : Fin n → ZMod q,
        lwrPmfEx delta0 (fun e₀ : ZMod q => lwrScore D A (A *ᵥ s + e) z (z ⬝ᵥ s + e₀)) =
        lwrScore D A (A *ᵥ s + e) z (z ⬝ᵥ s) := by
      intro z; unfold lwrPmfEx delta0
      rw [Finset.sum_eq_single (0 : ZMod q)]
      · simp
      · intro e₀ _ hne; simp [hne]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    simp_rw [hL, hR] at h
    exact h
  simp_rw [hforA]
  have hdiv : lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
      (1 + (lwrUnifEx (fun z : Fin n → ZMod q => lwrScore D A (A *ᵥ s + e) z (z ⬝ᵥ s))) ^ 2) / 2) =
      (1 + lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
        (lwrUnifEx (fun z : Fin n → ZMod q => lwrScore D A (A *ᵥ s + e) z (z ⬝ᵥ s))) ^ 2)) / 2 := by
    have : (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
        (1 + (lwrUnifEx (fun z : Fin n → ZMod q => lwrScore D A (A *ᵥ s + e) z (z ⬝ᵥ s))) ^ 2) / 2) =
        fun A => (1 / 2 : ℝ) * (1 + (lwrUnifEx (fun z : Fin n → ZMod q => lwrScore D A (A *ᵥ s + e) z (z ⬝ᵥ s))) ^ 2) :=
      funext fun _ => by ring
    rw [this, lwrUnifEx_mul_left, lwrUnifEx_add, lwrUnifEx_const]; ring
  rw [hdiv, ← lwrScore_exact D s e]
  have hcs := lwrUnifEx_sq_le (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
    lwrUnifEx (fun z : Fin n → ZMod q => lwrScore D A (A *ᵥ s + e) z (z ⬝ᵥ s)))
  linarith

/-! #### Step 3 (`Guessing.lean` — Lemma 8.3) -/

def lwrGuessAndAsk {m' n q : ℕ} [NeZero q]
    (D : Matrix (Fin m') (Fin n) (ZMod q) → (Fin m' → ZMod q) → ℝ)
    (x₀ : ZMod q) (A : Matrix (Fin m') (Fin n) (ZMod q)) (b : Fin m' → ZMod q)
    (Z : Matrix (Fin 2) (Fin n) (ZMod q)) (h : Fin 2 → ZMod q) : ℝ :=
  lwrUnifEx (fun M : Matrix (Fin m') (Fin 2) (ZMod q) =>
    lwrTwoQuestions D (A + M * Z) (b + M *ᵥ (h - fun _ => x₀)) Z (h - fun _ => x₀))

private theorem lwrGuessAndAsk_bounds {m' n q : ℕ} [NeZero q]
    {D : Matrix (Fin m') (Fin n) (ZMod q) → (Fin m' → ZMod q) → ℝ}
    (hD0 : ∀ A b, 0 ≤ D A b) (hD1 : ∀ A b, D A b ≤ 1)
    (x₀ : ZMod q) (A : Matrix (Fin m') (Fin n) (ZMod q)) (b : Fin m' → ZMod q)
    (Z : Matrix (Fin 2) (Fin n) (ZMod q)) (h : Fin 2 → ZMod q) :
    0 ≤ lwrGuessAndAsk D x₀ A b Z h ∧ lwrGuessAndAsk D x₀ A b Z h ≤ 1 :=
  ⟨lwrUnifEx_nonneg fun _ => (lwrTwoQuestions_bounds hD0 hD1 _ _ _ _).1,
   lwrUnifEx_le_const fun _ => (lwrTwoQuestions_bounds hD0 hD1 _ _ _ _).2⟩

private theorem lwrGuessAndAsk_random {m' n q : ℕ} [NeZero q]
    (D : Matrix (Fin m') (Fin n) (ZMod q) → (Fin m' → ZMod q) → ℝ) (x₀ : ZMod q) :
    lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
      lwrUnifEx (fun b : Fin m' → ZMod q =>
        lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
          lwrUnifEx (fun h : Fin 2 → ZMod q => lwrGuessAndAsk D x₀ A b Z h)))) = 1 / 2 := by
  unfold lwrGuessAndAsk
  have h1 : ∀ A b Z, lwrUnifEx (fun h : Fin 2 → ZMod q => lwrUnifEx (fun M : Matrix (Fin m') (Fin 2) (ZMod q) =>
        lwrTwoQuestions D (A + M * Z) (b + M *ᵥ (h - fun _ => x₀)) Z (h - fun _ => x₀))) =
      lwrUnifEx (fun M : Matrix (Fin m') (Fin 2) (ZMod q) => lwrUnifEx (fun h : Fin 2 → ZMod q =>
        lwrTwoQuestions D (A + M * Z) (b + M *ᵥ h) Z h)) := by
    intro A b Z
    rw [lwrUnifEx_comm]
    exact congrArg lwrUnifEx (funext fun M =>
      lwrUnifEx_bijective (fun h : Fin 2 → ZMod q => h - fun _ => x₀) (Equiv.subRight _).bijective
        (fun h => lwrTwoQuestions D (A + M * Z) (b + M *ᵥ h) Z h))
  simp_rw [h1]
  have h2 : ∀ A b, lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
        lwrUnifEx (fun M : Matrix (Fin m') (Fin 2) (ZMod q) => lwrUnifEx (fun h : Fin 2 → ZMod q =>
          lwrTwoQuestions D (A + M * Z) (b + M *ᵥ h) Z h))) =
      lwrUnifEx (fun M : Matrix (Fin m') (Fin 2) (ZMod q) =>
        lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) => lwrUnifEx (fun h : Fin 2 → ZMod q =>
          lwrTwoQuestions D (A + M * Z) (b + M *ᵥ h) Z h))) :=
    fun _ _ => lwrUnifEx_comm _
  simp_rw [h2]
  have h3 : ∀ A, lwrUnifEx (fun b : Fin m' → ZMod q =>
        lwrUnifEx (fun M : Matrix (Fin m') (Fin 2) (ZMod q) =>
          lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) => lwrUnifEx (fun h : Fin 2 → ZMod q =>
            lwrTwoQuestions D (A + M * Z) (b + M *ᵥ h) Z h)))) =
      lwrUnifEx (fun M : Matrix (Fin m') (Fin 2) (ZMod q) =>
        lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
          lwrUnifEx (fun h : Fin 2 → ZMod q =>
            lwrUnifEx (fun b : Fin m' → ZMod q => lwrTwoQuestions D (A + M * Z) b Z h)))) := by
    intro A
    rw [lwrUnifEx_comm]
    refine congrArg lwrUnifEx (funext fun M => ?_)
    rw [lwrUnifEx_comm]
    refine congrArg lwrUnifEx (funext fun Z => ?_)
    rw [lwrUnifEx_comm]
    exact congrArg lwrUnifEx (funext fun h =>
      lwrUnifEx_add_right (M *ᵥ h) (fun b => lwrTwoQuestions D (A + M * Z) b Z h))
  simp_rw [h3]
  rw [lwrUnifEx_comm]
  have hforM : ∀ M : Matrix (Fin m') (Fin 2) (ZMod q),
      lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
        lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
          lwrUnifEx (fun h : Fin 2 → ZMod q =>
            lwrUnifEx (fun b : Fin m' → ZMod q => lwrTwoQuestions D (A + M * Z) b Z h)))) = 1 / 2 := by
    intro M
    rw [lwrUnifEx_comm]
    have hshiftA : ∀ Z : Matrix (Fin 2) (Fin n) (ZMod q),
        lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
          lwrUnifEx (fun h : Fin 2 → ZMod q =>
            lwrUnifEx (fun b : Fin m' → ZMod q => lwrTwoQuestions D (A + M * Z) b Z h))) =
        lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
          lwrUnifEx (fun b : Fin m' → ZMod q =>
            lwrUnifEx (fun h : Fin 2 → ZMod q => lwrTwoQuestions D A b Z h))) := by
      intro Z
      rw [lwrUnifEx_add_right (M * Z) (fun A => lwrUnifEx (fun h => lwrUnifEx (fun b => lwrTwoQuestions D A b Z h)))]
      exact congrArg lwrUnifEx (funext fun A => lwrUnifEx_comm _)
    simp_rw [hshiftA]
    rw [lwrUnifEx_comm]
    have hswap : lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
        lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
          lwrUnifEx (fun b : Fin m' → ZMod q =>
            lwrUnifEx (fun h : Fin 2 → ZMod q => lwrTwoQuestions D A b Z h)))) =
        lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
          lwrUnifEx (fun b : Fin m' → ZMod q =>
            lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
              lwrUnifEx (fun h : Fin 2 → ZMod q => lwrTwoQuestions D A b Z h)))) :=
      congrArg lwrUnifEx (funext fun A => lwrUnifEx_comm _)
    rw [hswap]
    exact lwrTwoQuestions_random D
  simp_rw [hforM]
  exact lwrUnifEx_const _

/-- **Lemma 8.3 (`Guessing.lean`, `guessAndAsk_real`)**: -/
private theorem lwrGuessAndAsk_real {m' n q : ℕ} [NeZero q]
    (hn2 : 2 ≤ n)
    (χ : (Fin m' → ZMod q) → ℝ) (hχ0 : ∀ e, 0 ≤ χ e) (hχ1 : ∑ e : Fin m' → ZMod q, χ e = 1)
    (φ : ZMod q → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∑ x : ZMod q, φ x = 1) (x₀ : ZMod q)
    (D : Matrix (Fin m') (Fin n) (ZMod q) → (Fin m' → ZMod q) → ℝ)
    (hD0 : ∀ A b, 0 ≤ D A b) (hD1 : ∀ A b, D A b ≤ 1) :
    1 / 2 + (φ x₀) ^ 2 / 2 *
        (lwrUnifEx (fun s : Fin n → ZMod q => lwrPmfEx χ (fun e : Fin m' → ZMod q => lwrGap D s e ^ 2))) -
      2 * (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ (n - 1) ≤
    lwrUnifEx (fun s : Fin n → ZMod q =>
      lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
        lwrPmfEx χ (fun e : Fin m' → ZMod q =>
          lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
            lwrPmfEx (lwrIidPMF φ) (fun e' : Fin 2 → ZMod q =>
              lwrGuessAndAsk D x₀ A (A *ᵥ s + e) Z (Z *ᵥ s + e')))))) := by
  let scrambledEx (Z : Matrix (Fin 2) (Fin n) (ZMod q)) (δ δ' : Fin 2 → ZMod q) : ℝ :=
    lwrUnifEx (fun s : Fin n → ZMod q =>
      lwrUnifEx (fun M : Matrix (Fin m') (Fin 2) (ZMod q) =>
        lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
          lwrPmfEx χ (fun e : Fin m' → ZMod q =>
            lwrTwoQuestions D A (A *ᵥ s + e + M *ᵥ δ) Z (Z *ᵥ s + δ')))))
  -- 1. `scramble_real`: RHS equals `𝔼_{e' ← φ^2} 𝔼_Z [scrambledEx Z (e' - x₀) (e' - x₀)]`!
  have hScrambleReal :
      lwrUnifEx (fun s : Fin n → ZMod q =>
        lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
          lwrPmfEx χ (fun e : Fin m' → ZMod q =>
            lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
              lwrPmfEx (lwrIidPMF φ) (fun e' : Fin 2 → ZMod q =>
                lwrGuessAndAsk D x₀ A (A *ᵥ s + e) Z (Z *ᵥ s + e')))))) =
      lwrPmfEx (lwrIidPMF φ) (fun e' : Fin 2 → ZMod q =>
        lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
          scrambledEx Z (e' - fun _ => x₀) (e' - fun _ => x₀))) := by
    unfold lwrGuessAndAsk scrambledEx
    have hshiftA : ∀ (s : Fin n → ZMod q) (e : Fin m' → ZMod q)
        (Z : Matrix (Fin 2) (Fin n) (ZMod q)) (e' : Fin 2 → ZMod q) (M : Matrix (Fin m') (Fin 2) (ZMod q)),
        lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
          lwrTwoQuestions D (A + M * Z) (A *ᵥ s + e + M *ᵥ (Z *ᵥ s + e' - fun _ => x₀)) Z (Z *ᵥ s + e' - fun _ => x₀)) =
        lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
          lwrTwoQuestions D A (A *ᵥ s + e + M *ᵥ (e' - fun _ => x₀)) Z (Z *ᵥ s + (e' - fun _ => x₀))) := by
      intro s e Z e' M
      rw [← lwrUnifEx_add_right (M * Z) (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
        lwrTwoQuestions D A (A *ᵥ s + e + M *ᵥ (e' - fun _ => x₀)) Z (Z *ᵥ s + (e' - fun _ => x₀)))]
      refine congrArg lwrUnifEx (funext fun A => ?_)
      have h1 : A *ᵥ s + e + M *ᵥ (Z *ᵥ s + e' - fun _ => x₀) =
          (A + M * Z) *ᵥ s + e + M *ᵥ (e' - fun _ => x₀) := by
        rw [add_sub_assoc, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_mulVec]; abel
      have h2 : Z *ᵥ s + e' - (fun _ => x₀) = Z *ᵥ s + (e' - fun _ => x₀) := add_sub_assoc _ _ _
      rw [h1, h2]
    -- Commute `(s, A, e, Z, e', M)` to `(e', Z, s, M, A, e)` and apply `hshiftA`!
    have hinner1 : ∀ s A,
        lwrPmfEx χ (fun e => lwrUnifEx (fun Z => lwrPmfEx (lwrIidPMF φ) (fun e' => lwrUnifEx (fun M =>
          lwrTwoQuestions D (A + M * Z) (A *ᵥ s + e + M *ᵥ (Z *ᵥ s + e' - fun _ => x₀)) Z (Z *ᵥ s + e' - fun _ => x₀))))) =
        lwrPmfEx (lwrIidPMF φ) (fun e' => lwrUnifEx (fun Z => lwrUnifEx (fun M => lwrPmfEx χ (fun e =>
          lwrTwoQuestions D (A + M * Z) (A *ᵥ s + e + M *ᵥ (Z *ᵥ s + e' - fun _ => x₀)) Z (Z *ᵥ s + e' - fun _ => x₀))))) := by
      intro s A
      have hc1 : ∀ e Z, lwrPmfEx (lwrIidPMF φ) (fun e' => lwrUnifEx (fun M =>
            lwrTwoQuestions D (A + M * Z) (A *ᵥ s + e + M *ᵥ (Z *ᵥ s + e' - fun _ => x₀)) Z (Z *ᵥ s + e' - fun _ => x₀))) =
          lwrUnifEx (fun M => lwrPmfEx (lwrIidPMF φ) (fun e' =>
            lwrTwoQuestions D (A + M * Z) (A *ᵥ s + e + M *ᵥ (Z *ᵥ s + e' - fun _ => x₀)) Z (Z *ᵥ s + e' - fun _ => x₀))) :=
        fun _ _ => (lwrUnifEx_pmfEx_comm _ _).symm
      simp_rw [hc1]
      rw [← lwrUnifEx_pmfEx_comm]
      have hc2 : ∀ Z, lwrPmfEx χ (fun e => lwrUnifEx (fun M => lwrPmfEx (lwrIidPMF φ) (fun e' =>
            lwrTwoQuestions D (A + M * Z) (A *ᵥ s + e + M *ᵥ (Z *ᵥ s + e' - fun _ => x₀)) Z (Z *ᵥ s + e' - fun _ => x₀)))) =
          lwrPmfEx (lwrIidPMF φ) (fun e' => lwrUnifEx (fun M => lwrPmfEx χ (fun e =>
            lwrTwoQuestions D (A + M * Z) (A *ᵥ s + e + M *ᵥ (Z *ᵥ s + e' - fun _ => x₀)) Z (Z *ᵥ s + e' - fun _ => x₀)))) := by
        intro Z
        rw [← lwrUnifEx_pmfEx_comm]
        have hc3 : ∀ M, lwrPmfEx χ (fun e => lwrPmfEx (lwrIidPMF φ) (fun e' =>
              lwrTwoQuestions D (A + M * Z) (A *ᵥ s + e + M *ᵥ (Z *ᵥ s + e' - fun _ => x₀)) Z (Z *ᵥ s + e' - fun _ => x₀))) =
            lwrPmfEx (lwrIidPMF φ) (fun e' => lwrPmfEx χ (fun e =>
              lwrTwoQuestions D (A + M * Z) (A *ᵥ s + e + M *ᵥ (Z *ᵥ s + e' - fun _ => x₀)) Z (Z *ᵥ s + e' - fun _ => x₀))) := by
          intro M; unfold lwrPmfEx; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun e _ => by ring
        simp_rw [hc3]
        exact lwrUnifEx_pmfEx_comm _ _
      simp_rw [hc2]
      exact lwrUnifEx_pmfEx_comm _ _
    simp_rw [hinner1]
    have hpullA : ∀ s, lwrUnifEx (fun A => lwrPmfEx (lwrIidPMF φ) (fun e' => lwrUnifEx (fun Z => lwrUnifEx (fun M => lwrPmfEx χ (fun e =>
          lwrTwoQuestions D (A + M * Z) (A *ᵥ s + e + M *ᵥ (Z *ᵥ s + e' - fun _ => x₀)) Z (Z *ᵥ s + e' - fun _ => x₀)))))) =
        lwrPmfEx (lwrIidPMF φ) (fun e' => lwrUnifEx (fun Z => lwrUnifEx (fun M => lwrUnifEx (fun A => lwrPmfEx χ (fun e =>
          lwrTwoQuestions D A (A *ᵥ s + e + M *ᵥ (e' - fun _ => x₀)) Z (Z *ᵥ s + (e' - fun _ => x₀))))))) := by
      intro s
      rw [lwrUnifEx_pmfEx_comm]
      refine Finset.sum_congr rfl fun e' _ => congrArg (lwrIidPMF φ e' * ·) ?_
      dsimp only
      rw [lwrUnifEx_comm]
      refine congrArg lwrUnifEx (funext fun Z => ?_)
      rw [lwrUnifEx_comm]
      refine congrArg lwrUnifEx (funext fun M => ?_)
      rw [lwrUnifEx_pmfEx_comm, lwrUnifEx_pmfEx_comm]
      exact Finset.sum_congr rfl fun e _ => congrArg (χ e * ·) (hshiftA s e Z e' M)
    simp_rw [hpullA]
    rw [lwrUnifEx_pmfEx_comm]
    refine Finset.sum_congr rfl fun e' _ => congrArg (lwrIidPMF φ e' * ·) ?_
    exact lwrUnifEx_comm _
  -- 2. `scrambled_eq`: if `Z * Z' = 1`, then `scrambledEx Z δ (N *ᵥ δ) = scrambledEx Z δ δ`!
  have hScrambledEq : ∀ (Z : Matrix (Fin 2) (Fin n) (ZMod q)) (Z' : Matrix (Fin n) (Fin 2) (ZMod q)),
      Z * Z' = 1 → ∀ (δ : Fin 2 → ZMod q) (N : Matrix (Fin 2) (Fin 2) (ZMod q)),
        scrambledEx Z δ (N *ᵥ δ) = scrambledEx Z δ δ := by
    intro Z Z' hZZ' δ N
    unfold scrambledEx
    let U : Matrix (Fin n) (Fin 2) (ZMod q) := Z' * (N - 1)
    have hmoves : Z *ᵥ (U *ᵥ δ) + δ = N *ᵥ δ := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hZZ', Matrix.one_mul, Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    rw [← lwrUnifEx_add_right (U *ᵥ δ) (fun s => lwrUnifEx (fun M => lwrUnifEx (fun A => lwrPmfEx χ (fun e =>
      lwrTwoQuestions D A (A *ᵥ s + e + M *ᵥ δ) Z (Z *ᵥ s + δ)))))]
    refine congrArg lwrUnifEx (funext fun s => ?_)
    rw [lwrUnifEx_comm]
    refine Eq.trans ?_ (lwrUnifEx_comm _)
    refine congrArg lwrUnifEx (funext fun A => ?_)
    rw [lwrUnifEx_pmfEx_comm, lwrUnifEx_pmfEx_comm]
    refine Finset.sum_congr rfl fun e _ => congrArg (χ e * ·) ?_
    dsimp only
    rw [← lwrUnifEx_add_left (A * U) (fun M => lwrTwoQuestions D A (A *ᵥ s + e + M *ᵥ δ) Z (Z *ᵥ s + N *ᵥ δ))]
    refine congrArg lwrUnifEx (funext fun M => ?_)
    have h1 : A *ᵥ s + e + (A * U + M) *ᵥ δ = A *ᵥ (s + U *ᵥ δ) + e + M *ᵥ δ := by
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]; abel
    have h2 : Z *ᵥ s + N *ᵥ δ = Z *ᵥ (s + U *ᵥ δ) + δ := by
      rw [Matrix.mulVec_add, add_assoc, hmoves]
    rw [h1, h2]
  -- 3. `any_guess`: for EVERY `δ`, `1 / 2 - 2 * ν(q)^{n - 1} ≤ 𝔼_Z [scrambledEx Z δ δ]`!
  have hAnyGuess : ∀ δ : Fin 2 → ZMod q,
      1 / 2 - 2 * (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ (n - 1) ≤
      lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) => scrambledEx Z δ δ) := by
    intro δ
    have hhalf : (1 / 2 : ℝ) ≤
        lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
          lwrUnifEx (fun N : Matrix (Fin 2) (Fin 2) (ZMod q) => scrambledEx Z δ (N *ᵥ δ))) := by
      let φδ (x : ZMod q) : ℝ :=
        (1 / (Fintype.card (Fin 2 → ZMod q) : ℝ)) *
          ∑ r ∈ Finset.univ.filter (fun r : Fin 2 → ZMod q => r ⬝ᵥ δ = x), (1 : ℝ)
      have hφδ1 : ∑ x : ZMod q, φδ x = 1 := by
        unfold φδ
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to
          (g := fun r : Fin 2 → ZMod q => r ⬝ᵥ δ) (fun _ _ => Finset.mem_univ _),
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Fin 2 → ZMod q)))]
      have hNtoIid : ∀ (F : (Fin 2 → ZMod q) → ℝ),
          lwrUnifEx (fun N : Matrix (Fin 2) (Fin 2) (ZMod q) => F (N *ᵥ δ)) =
          lwrPmfEx (lwrIidPMF φδ) F := by
        intro F
        have hstep : ∀ N : Matrix (Fin 2) (Fin 2) (ZMod q),
            F (N *ᵥ δ) = ∑ y : Fin 2 → ZMod q,
              (∏ i : Fin 2, if (N i) ⬝ᵥ δ = y i then (1 : ℝ) else 0) * F y := by
          intro N
          rw [Finset.sum_eq_single (N *ᵥ δ)]
          · simp [Matrix.mulVec]
          · intro y _ hne
            have hex : ∃ i : Fin 2, (N i) ⬝ᵥ δ ≠ y i := by
              by_contra h0; push Not at h0; exact hne (funext fun i => (h0 i).symm)
            rcases hex with ⟨i₀, hi₀⟩
            rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀), zero_mul]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        unfold lwrUnifEx lwrPmfEx lwrIidPMF φδ
        simp_rw [hstep]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul, ← mul_assoc]
        congr 1
        have hcard : (Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod q)) : ℝ) =
            (Fintype.card (Fin 2 → ZMod q) : ℝ) ^ 2 := by
          rw [← Fintype.card_congr Matrix.of, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        rw [hcard, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            _root_.one_div_pow]
        congr 1
        have hsum : (∑ N : Matrix (Fin 2) (Fin 2) (ZMod q),
              ∏ i : Fin 2, if (N i) ⬝ᵥ δ = y i then (1 : ℝ) else 0) =
            ∑ f : Fin 2 → (Fin 2 → ZMod q), ∏ i : Fin 2, if (f i) ⬝ᵥ δ = y i then (1 : ℝ) else 0 :=
          Fintype.sum_equiv Matrix.of.symm _ _ (fun _ => rfl)
        rw [hsum, ← Fintype.prod_sum (fun i r => if r ⬝ᵥ δ = y i then (1 : ℝ) else 0)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin 2 → ZMod q => r ⬝ᵥ δ = y i)]
        have hz : ∑ r ∈ Finset.univ.filter (fun r : Fin 2 → ZMod q => ¬ r ⬝ᵥ δ = y i),
            (if r ⬝ᵥ δ = y i then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun r hr => ite_eq_right (Finset.mem_filter.mp hr).2
        rw [hz, add_zero]
        exact Finset.sum_congr rfl fun r hr => ite_eq_left (Finset.mem_filter.mp hr).2
      -- Swap `(Z, N, s, M, A, e)` → `(s, M, A, e, Z, N)` and apply `lwrTwoQuestions_real`!
      have hcomm : lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
            lwrUnifEx (fun N : Matrix (Fin 2) (Fin 2) (ZMod q) => scrambledEx Z δ (N *ᵥ δ))) =
          lwrUnifEx (fun s : Fin n → ZMod q =>
            lwrUnifEx (fun M : Matrix (Fin m') (Fin 2) (ZMod q) =>
              lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
                lwrPmfEx χ (fun e : Fin m' → ZMod q =>
                  lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
                    lwrPmfEx (lwrIidPMF φδ) (fun e' : Fin 2 → ZMod q =>
                      lwrTwoQuestions D A (A *ᵥ s + e + M *ᵥ δ) Z (Z *ᵥ s + e'))))))) := by
        unfold scrambledEx
        have hc1 : ∀ Z, lwrUnifEx (fun N : Matrix (Fin 2) (Fin 2) (ZMod q) =>
              lwrUnifEx (fun s => lwrUnifEx (fun M => lwrUnifEx (fun A => lwrPmfEx χ (fun e =>
                lwrTwoQuestions D A (A *ᵥ s + e + M *ᵥ δ) Z (Z *ᵥ s + N *ᵥ δ)))))) =
            lwrUnifEx (fun s => lwrUnifEx (fun M => lwrUnifEx (fun A => lwrPmfEx χ (fun e =>
              lwrPmfEx (lwrIidPMF φδ) (fun e' =>
                lwrTwoQuestions D A (A *ᵥ s + e + M *ᵥ δ) Z (Z *ᵥ s + e')))))) := by
          intro Z
          rw [lwrUnifEx_comm]
          refine congrArg lwrUnifEx (funext fun s => ?_)
          rw [lwrUnifEx_comm]
          refine congrArg lwrUnifEx (funext fun M => ?_)
          rw [lwrUnifEx_comm]
          refine congrArg lwrUnifEx (funext fun A => ?_)
          rw [lwrUnifEx_pmfEx_comm]
          refine Finset.sum_congr rfl fun e _ => congrArg (χ e * ·) ?_
          exact hNtoIid (fun e' => lwrTwoQuestions D A (A *ᵥ s + e + M *ᵥ δ) Z (Z *ᵥ s + e'))
        simp_rw [hc1]
        rw [lwrUnifEx_comm]
        refine congrArg lwrUnifEx (funext fun s => ?_)
        rw [lwrUnifEx_comm]
        refine congrArg lwrUnifEx (funext fun M => ?_)
        rw [lwrUnifEx_comm]
        refine congrArg lwrUnifEx (funext fun A => ?_)
        exact lwrUnifEx_pmfEx_comm χ _
      rw [hcomm]
      have hge : lwrUnifEx (fun _ : Fin n → ZMod q => (1 / 2 : ℝ)) ≤
          lwrUnifEx (fun s : Fin n → ZMod q =>
            lwrUnifEx (fun M : Matrix (Fin m') (Fin 2) (ZMod q) =>
              lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
                lwrPmfEx χ (fun e : Fin m' → ZMod q =>
                  lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
                    lwrPmfEx (lwrIidPMF φδ) (fun e' : Fin 2 → ZMod q =>
                      lwrTwoQuestions D A (A *ᵥ s + e + M *ᵥ δ) Z (Z *ᵥ s + e'))))))) := by
        apply lwrUnifEx_mono; intro s
        rw [← lwrUnifEx_const (α := Matrix (Fin m') (Fin 2) (ZMod q)) (1 / 2)]
        apply lwrUnifEx_mono; intro M
        rw [← lwrUnifEx_const (α := Matrix (Fin m') (Fin n) (ZMod q)) (1 / 2)]
        apply lwrUnifEx_mono; intro A
        calc (1 / 2 : ℝ) = ∑ e : Fin m' → ZMod q, χ e * (1 / 2) := by rw [← Finset.sum_mul, hχ1, one_mul]
          _ ≤ lwrPmfEx χ _ := Finset.sum_le_sum fun e _ =>
                mul_le_mul_of_nonneg_left (lwrTwoQuestions_real D A (A *ᵥ s + e + M *ᵥ δ) φδ hφδ1 s) (hχ0 e)
      rwa [lwrUnifEx_const] at hge
    -- Now compare `𝔼_Z 𝔼_N [scrambledEx Z δ (N *ᵥ δ)]` vs `𝔼_Z [scrambledEx Z δ δ]`!
    have hdiff : lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
          lwrUnifEx (fun N : Matrix (Fin 2) (Fin 2) (ZMod q) => scrambledEx Z δ (N *ᵥ δ))) -
        lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) => scrambledEx Z δ δ) ≤
        2 * (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ (n - 1) := by
      rw [← lwrUnifEx_sub]
      have hbad := lwrUnifPr_no_rightInverse (q := q) (J := 2) (n := n) hn2
      have hexp : n - 2 + 1 = n - 1 := by omega
      rw [hexp] at hbad
      refine le_trans ?_ hbad
      apply lwrUnifEx_mono; intro Z
      by_cases hinv : ∃ Z' : Matrix (Fin n) (Fin 2) (ZMod q), Z * Z' = 1
      · rw [ite_eq_right (not_not.mpr hinv)]
        rcases hinv with ⟨Z', hZZ'⟩
        simp_rw [hScrambledEq Z Z' hZZ' δ, lwrUnifEx_const, sub_self, le_refl]
      · rw [ite_eq_left hinv]
        have hscr01 : ∀ δ', 0 ≤ scrambledEx Z δ δ' ∧ scrambledEx Z δ δ' ≤ 1 := fun δ' =>
          ⟨lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ =>
              Finset.sum_nonneg fun e _ => mul_nonneg (hχ0 e) (lwrTwoQuestions_bounds hD0 hD1 _ _ _ _).1,
           lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ => by
              calc lwrPmfEx χ _ ≤ ∑ e : Fin m' → ZMod q, χ e * 1 :=
                    Finset.sum_le_sum fun e _ =>
                      mul_le_mul_of_nonneg_left (lwrTwoQuestions_bounds hD0 hD1 _ _ _ _).2 (hχ0 e)
                _ = 1 := by simp [hχ1]⟩
        have h1 : lwrUnifEx (fun N : Matrix (Fin 2) (Fin 2) (ZMod q) => scrambledEx Z δ (N *ᵥ δ)) ≤ 1 :=
          lwrUnifEx_le_const fun N => (hscr01 _).2
        have h0 : 0 ≤ scrambledEx Z δ δ := (hscr01 δ).1
        linarith
    linarith
  -- 4. `right_guess`: at `δ = 0`, `(1 + 𝔼_{s, e} [gap²]) / 2 ≤ 𝔼_Z [scrambledEx Z 0 0]`!
  have hRightGuess :
      (1 + lwrUnifEx (fun s : Fin n → ZMod q => lwrPmfEx χ (fun e : Fin m' → ZMod q => lwrGap D s e ^ 2))) / 2 ≤
      lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) => scrambledEx Z 0 0) := by
    have hcomm : lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) => scrambledEx Z 0 0) =
        lwrUnifEx (fun s : Fin n → ZMod q =>
          lwrPmfEx χ (fun e : Fin m' → ZMod q =>
            lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
              lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
                lwrTwoQuestions D A (A *ᵥ s + e) Z (Z *ᵥ s))))) := by
      unfold scrambledEx
      simp only [Matrix.mulVec_zero, add_zero]
      have hMconst : ∀ (Z : Matrix (Fin 2) (Fin n) (ZMod q)) (s : Fin n → ZMod q),
          lwrUnifEx (fun _ : Matrix (Fin m') (Fin 2) (ZMod q) =>
            lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
              lwrPmfEx χ (fun e : Fin m' → ZMod q => lwrTwoQuestions D A (A *ᵥ s + e) Z (Z *ᵥ s)))) =
          lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
            lwrPmfEx χ (fun e : Fin m' → ZMod q => lwrTwoQuestions D A (A *ᵥ s + e) Z (Z *ᵥ s))) :=
        fun _ _ => lwrUnifEx_const _
      simp_rw [hMconst]
      rw [lwrUnifEx_comm]
      refine congrArg lwrUnifEx (funext fun s => ?_)
      rw [lwrUnifEx_comm]
      have hswapA : lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
            lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
              lwrPmfEx χ (fun e : Fin m' → ZMod q => lwrTwoQuestions D A (A *ᵥ s + e) Z (Z *ᵥ s)))) =
          lwrPmfEx χ (fun e : Fin m' → ZMod q =>
            lwrUnifEx (fun A : Matrix (Fin m') (Fin n) (ZMod q) =>
              lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) => lwrTwoQuestions D A (A *ᵥ s + e) Z (Z *ᵥ s)))) := by
        have h1 : ∀ A, lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
              lwrPmfEx χ (fun e : Fin m' → ZMod q => lwrTwoQuestions D A (A *ᵥ s + e) Z (Z *ᵥ s))) =
            lwrPmfEx χ (fun e : Fin m' → ZMod q =>
              lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) => lwrTwoQuestions D A (A *ᵥ s + e) Z (Z *ᵥ s))) :=
          fun _ => lwrUnifEx_pmfEx_comm _ _
        simp_rw [h1]
        exact lwrUnifEx_pmfEx_comm _ _
      exact hswapA
    rw [hcomm]
    have hL : (1 + lwrUnifEx (fun s : Fin n → ZMod q => lwrPmfEx χ (fun e : Fin m' → ZMod q => lwrGap D s e ^ 2))) / 2 =
        lwrUnifEx (fun s : Fin n → ZMod q => lwrPmfEx χ (fun e : Fin m' → ZMod q => (1 + lwrGap D s e ^ 2) / 2)) := by
      have h1 : ∀ s, lwrPmfEx χ (fun e : Fin m' → ZMod q => (1 + lwrGap D s e ^ 2) / 2) =
          (1 + lwrPmfEx χ (fun e : Fin m' → ZMod q => lwrGap D s e ^ 2)) / 2 := by
        intro s; unfold lwrPmfEx
        have : ∑ e : Fin m' → ZMod q, χ e * ((1 + lwrGap D s e ^ 2) / 2) =
            (∑ e : Fin m' → ZMod q, χ e + ∑ e : Fin m' → ZMod q, χ e * lwrGap D s e ^ 2) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun e _ => by ring
        dsimp only
        rw [this, hχ1]
      simp_rw [h1]
      have : (fun s : Fin n → ZMod q => (1 + lwrPmfEx χ (fun e => lwrGap D s e ^ 2)) / 2) =
          fun s => (1 / 2 : ℝ) * (1 + lwrPmfEx χ (fun e => lwrGap D s e ^ 2)) := funext fun _ => by ring
      rw [this, lwrUnifEx_mul_left, lwrUnifEx_add, lwrUnifEx_const]; ring
    rw [hL]
    apply lwrUnifEx_mono; intro s
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (lwrTwoQuestions_exact D s e) (hχ0 e)
  -- 5. Combine `hAnyGuess` and `hRightGuess` by splitting out `e' = (fun _ => x₀)`!
  rw [hScrambleReal]
  set c : ℝ := 1 / 2 - 2 * (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ (n - 1)
  have hsumAll : lwrPmfEx (lwrIidPMF φ) (fun e' : Fin 2 → ZMod q =>
      lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
        scrambledEx Z (e' - fun _ => x₀) (e' - fun _ => x₀)) - c) ≥
      lwrIidPMF φ (fun _ : Fin 2 => x₀) * (lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
        scrambledEx Z 0 0) - c) := by
    unfold lwrPmfEx
    have hpt : ∀ e' : Fin 2 → ZMod q, 0 ≤ lwrIidPMF φ e' *
        (lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
          scrambledEx Z (e' - fun _ => x₀) (e' - fun _ => x₀)) - c) := fun e' =>
      mul_nonneg (lwrIidPMF_nonneg hφ0 e') (sub_nonneg.mpr (hAnyGuess _))
    have hle := Finset.single_le_sum (fun e' _ => hpt e') (Finset.mem_univ (fun _ : Fin 2 => x₀))
    simpa [sub_self] using hle
  have hsubEq : lwrPmfEx (lwrIidPMF φ) (fun e' : Fin 2 → ZMod q =>
      lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
        scrambledEx Z (e' - fun _ => x₀) (e' - fun _ => x₀)) - c) =
      lwrPmfEx (lwrIidPMF φ) (fun e' : Fin 2 → ZMod q =>
        lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
          scrambledEx Z (e' - fun _ => x₀) (e' - fun _ => x₀))) - c := by
    unfold lwrPmfEx
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, lwrIidPMF_sum_eq_one hφ1, one_mul]
  have hmass : lwrIidPMF φ (fun _ : Fin 2 => x₀) = (φ x₀) ^ 2 := by
    unfold lwrIidPMF; rw [Fin.prod_univ_two, sq]
  rw [hsubEq, hmass] at hsumAll
  have hνNn : 0 ≤ 1 - (Nat.totient q : ℝ) / (q : ℝ) := by
    have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    linarith [(div_le_one hqPos).mpr (show (Nat.totient q : ℝ) ≤ (q : ℝ) by exact_mod_cast Nat.totient_le q)]
  have hterm : (φ x₀) ^ 2 / 2 *
      (lwrUnifEx (fun s : Fin n → ZMod q => lwrPmfEx χ (fun e : Fin m' → ZMod q => lwrGap D s e ^ 2))) ≤
      (φ x₀) ^ 2 * (lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) => scrambledEx Z 0 0) - c) := by
    have h1 := mul_le_mul_of_nonneg_left hRightGuess (sq_nonneg (φ x₀))
    have h2 : 0 ≤ (φ x₀) ^ 2 * (2 * (1 - (Nat.totient q : ℝ) / (q : ℝ)) ^ (n - 1)) := by positivity
    dsimp only [c]; linarith
  dsimp only [c] at hsumAll hterm ⊢
  linarith

/-! #### Step 4 (`Labels.lean` + `SameDimension.lean`) -/

def lwrSlide {m n q : ℕ} [NeZero q]
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (z : Fin n → ZMod q)
    (h : ZMod q) (d : Fin m → ZMod q) : Matrix (Fin m) (Fin n) (ZMod q) :=
  A + Matrix.vecMulVec (Ring.inverse h • d) z

def lwrWithLabels {m n q p : ℕ} [NeZero q]
    (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod p) → ℝ)
    (o : ℤ) (x₀ : ZMod q) (v : Fin m → ZMod q)
    (A' : Matrix (Fin (m + 1)) (Fin n) (ZMod q)) (b' : Fin (m + 1) → ZMod q) : ℝ :=
  D (lwrSlide (Matrix.of fun i => A' i.succ) (A' 0) (b' 0 - x₀) (v - Fin.tail b'))
    (fun i => roundToZMod q p o (v i))

private def lwrResponse {m n q p : ℕ} [NeZero q]
    (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod p) → ℝ)
    (s : Fin n → ZMod q) (y : Fin m → ZMod p) (x : Fin m → ZMod q) : ℝ :=
  lwrUnifEx (fun z : Fin n → ZMod q =>
    lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
      D (lwrSlide A z (z ⬝ᵥ s) (x - A *ᵥ s)) y) -
    lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) => D A y))

private theorem lwrUnifEx_firstRow {m n q : ℕ} [NeZero q]
    (F : Matrix (Fin (m + 1)) (Fin n) (ZMod q) → ℝ) :
    lwrUnifEx F =
      lwrUnifEx (fun z : Fin n → ZMod q =>
        lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
          F (Matrix.of (Fin.cons z (fun i => A i))))) := by
  let rowEq : ((Fin n → ZMod q) × Matrix (Fin m) (Fin n) (ZMod q)) ≃
      Matrix (Fin (m + 1)) (Fin n) (ZMod q) :=
    { toFun := fun p => Matrix.of (Fin.cons p.1 (fun i => p.2 i))
      invFun := fun A' => (A' 0, Matrix.of fun i => A' i.succ)
      left_inv := fun ⟨z, A⟩ => Prod.ext rfl (by ext i j; rfl)
      right_inv := fun A' => by ext i j; refine Fin.cases rfl (fun k => rfl) i }
  exact (lwrUnifEx_bijective rowEq rowEq.bijective F).symm.trans
    (lwrUnifEx_prod (fun (z : Fin n → ZMod q) (A : Matrix (Fin m) (Fin n) (ZMod q)) =>
      F (Matrix.of (Fin.cons z (fun i => A i)))))

private theorem lwrGap_withLabels {m n q p : ℕ} [NeZero q]
    (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod p) → ℝ)
    (o : ℤ) (x₀ : ZMod q) (v e : Fin m → ZMod q) (s : Fin n → ZMod q) :
    lwrGap (lwrWithLabels D o x₀ v) s (Fin.cons x₀ e) =
      lwrResponse D s (fun i => roundToZMod q p o (v i)) (v - e) := by
  unfold lwrGap lwrResponse lwrWithLabels
  rw [lwrUnifEx_sub, lwrUnifEx_firstRow, lwrUnifEx_firstRow]
  congr 1
  · refine congrArg lwrUnifEx (funext fun (z : Fin n → ZMod q) =>
      congrArg lwrUnifEx (funext fun (A : Matrix (Fin m) (Fin n) (ZMod q)) => ?_))
    congr 1
    have h0 : (Matrix.of (Fin.cons z (fun i => A i))) 0 = z := rfl
    have h1 : (Matrix.of (Fin.cons z (fun i => A i)) *ᵥ s + (Fin.cons x₀ e : Fin (m + 1) → ZMod q)) 0 - x₀ = z ⬝ᵥ s := by
      simp [Matrix.mulVec]
    have h2 : v - Fin.tail (Matrix.of (Fin.cons z (fun i => A i)) *ᵥ s + (Fin.cons x₀ e : Fin (m + 1) → ZMod q)) =
        (v - e) - A *ᵥ s := by
      ext i; simp only [Pi.sub_apply, Fin.tail, Pi.add_apply, Matrix.mulVec, Matrix.of_apply,
        Fin.cons_succ]; ring
    have h3 : (Matrix.of fun i : Fin m => (Matrix.of (Fin.cons z (fun i => A i))) i.succ) = A := rfl
    rw [h0, h1, h2, h3]
  · refine congrArg lwrUnifEx (funext fun z => ?_)
    rw [lwrUnifEx_comm]
    have hforB : ∀ b' : Fin (m + 1) → ZMod q,
        lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
          D (lwrSlide A z (b' 0 - x₀) (v - Fin.tail b')) (fun i => roundToZMod q p o (v i))) =
        lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) => D A (fun i => roundToZMod q p o (v i))) :=
      fun b' => lwrUnifEx_add_right (Matrix.vecMulVec (Ring.inverse (b' 0 - x₀) • (v - Fin.tail b')) z)
        (fun A => D A (fun i => roundToZMod q p o (v i)))
    have hforB' : (fun b' : Fin (m + 1) → ZMod q =>
        lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
          D (lwrSlide (Matrix.of fun i => (Matrix.of (Fin.cons z (fun i => A i))) i.succ)
            ((Matrix.of (Fin.cons z (fun i => A i))) 0) (b' 0 - x₀) (v - Fin.tail b'))
            (fun i => roundToZMod q p o (v i)))) =
        fun _ => lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) => D A (fun i => roundToZMod q p o (v i))) :=
      funext fun b' => hforB b'
    rw [hforB', lwrUnifEx_const]

private theorem lwrEx_response {m n q p : ℕ} [NeZero q]
    (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod p) → ℝ)
    (o : ℤ) (s : Fin n → ZMod q) :
    lwrUnifEx (fun v : Fin m → ZMod q => lwrResponse D s (fun i => roundToZMod q p o (v i)) v) =
      lwrUnifEx (fun z : Fin n → ZMod q => if IsUnit (z ⬝ᵥ s) then (1 : ℝ) else 0) *
        (lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) => D A (fun i => roundToZMod q p o ((A *ᵥ s) i))) -
         lwrUnifEx (fun v : Fin m → ZMod q =>
           lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) => D A (fun i => roundToZMod q p o (v i))))) := by
  set adv := lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) => D A (fun i => roundToZMod q p o ((A *ᵥ s) i))) -
    lwrUnifEx (fun v : Fin m → ZMod q =>
      lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) => D A (fun i => roundToZMod q p o (v i))))
  unfold lwrResponse
  rw [lwrUnifEx_comm]
  have hmul : lwrUnifEx (fun z : Fin n → ZMod q => if IsUnit (z ⬝ᵥ s) then (1 : ℝ) else 0) * adv =
      lwrUnifEx (fun z : Fin n → ZMod q => (if IsUnit (z ⬝ᵥ s) then (1 : ℝ) else 0) * adv) := by
    rw [mul_comm, ← lwrUnifEx_mul_left]; exact congrArg lwrUnifEx (funext fun z => mul_comm _ _)
  rw [hmul]
  refine congrArg lwrUnifEx (funext fun z => ?_)
  by_cases hunit : IsUnit (z ⬝ᵥ s)
  · rw [ite_eq_left hunit, one_mul, lwrUnifEx_sub]
    dsimp only [adv]
    congr 1
    let slid : ((Fin m → ZMod q) × Matrix (Fin m) (Fin n) (ZMod q)) →+
        Matrix (Fin m) (Fin n) (ZMod q) :=
      { toFun := fun pair => lwrSlide pair.2 z (z ⬝ᵥ s) (pair.1 - pair.2 *ᵥ s)
        map_zero' := by simp [lwrSlide]
        map_add' := fun q₁ q₂ => by
          ext i j
          simp only [Prod.fst_add, Prod.snd_add, lwrSlide, Matrix.add_apply, Matrix.vecMulVec_apply,
            Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, Matrix.add_mulVec]
          ring }
    have harrives : ∀ pair : (Fin m → ZMod q) × Matrix (Fin m) (Fin n) (ZMod q),
        slid pair *ᵥ s = pair.1 := fun pair => by
      change (pair.2 + Matrix.vecMulVec (Ring.inverse (z ⬝ᵥ s) • (pair.1 - pair.2 *ᵥ s)) z) *ᵥ s = pair.1
      rw [lwr_add_vecMulVec_mulVec, smul_smul, Ring.mul_inverse_cancel _ hunit, one_smul, add_sub_cancel]
    have hsurj : Function.Surjective slid := fun A =>
      ⟨(A *ᵥ s, A), by change lwrSlide A z (z ⬝ᵥ s) (A *ᵥ s - A *ᵥ s) = A; simp [lwrSlide]⟩
    have hunif := lwrUnifEx_additive_surj slid hsurj
      (fun A => D A (fun i => roundToZMod q p o ((A *ᵥ s) i)))
    have hrewrite : (fun pair : (Fin m → ZMod q) × Matrix (Fin m) (Fin n) (ZMod q) =>
        D (slid pair) (fun i => roundToZMod q p o ((slid pair *ᵥ s) i))) =
        fun pair => D (lwrSlide pair.2 z (z ⬝ᵥ s) (pair.1 - pair.2 *ᵥ s)) (fun i => roundToZMod q p o (pair.1 i)) := by
      funext pair; rw [harrives pair]; rfl
    rw [hrewrite] at hunif
    exact (lwrUnifEx_prod (fun v A =>
      D (lwrSlide A z (z ⬝ᵥ s) (v - A *ᵥ s)) (fun i => roundToZMod q p o (v i)))).symm.trans hunif
  · rw [ite_eq_right hunit, zero_mul]
    have h0 : ∀ v : Fin m → ZMod q,
        lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
          D (lwrSlide A z (z ⬝ᵥ s) (v - A *ᵥ s)) (fun i => roundToZMod q p o (v i))) -
        lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) => D A (fun i => roundToZMod q p o (v i))) = 0 := by
      intro v; simp [lwrSlide, Ring.inverse_non_unit _ hunit]
    simp_rw [h0]
    exact lwrUnifEx_const 0

private theorem lwrAdvantage_le_response {m n q p : ℕ} [NeZero q]
    (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod p) → ℝ)
    (hD0 : ∀ A w, 0 ≤ D A w) (hD1 : ∀ A w, D A w ≤ 1) (o : ℤ) :
    let νq : ℝ := 1 - (Nat.totient q : ℝ) / (q : ℝ)
    (1 - νq) *
      |lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
          lwrUnifEx (fun s : Fin n → ZMod q => D A (fun i => roundToZMod q p o ((A *ᵥ s) i)))) -
       lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
          lwrUnifEx (fun v : Fin m → ZMod q => D A (fun i => roundToZMod q p o (v i))))| ≤
    |lwrUnifEx (fun s : Fin n → ZMod q =>
        lwrUnifEx (fun v : Fin m → ZMod q => lwrResponse D s (fun i => roundToZMod q p o (v i)) v))| +
      νq ^ n := by
  intro νq
  let sAdv (s : Fin n → ZMod q) : ℝ :=
    lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) => D A (fun i => roundToZMod q p o ((A *ᵥ s) i))) -
    lwrUnifEx (fun v : Fin m → ZMod q =>
      lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) => D A (fun i => roundToZMod q p o (v i))))
  have hadvEq : lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
        lwrUnifEx (fun s : Fin n → ZMod q => D A (fun i => roundToZMod q p o ((A *ᵥ s) i)))) -
      lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
        lwrUnifEx (fun v : Fin m → ZMod q => D A (fun i => roundToZMod q p o (v i)))) =
      lwrUnifEx sAdv := by
    dsimp only [sAdv]
    rw [lwrUnifEx_sub, lwrUnifEx_const]
    congr 1
    · exact lwrUnifEx_comm _
    · exact lwrUnifEx_comm _
  have h1mνNn : 0 ≤ 1 - νq := by
    dsimp only [νq]
    have : 0 ≤ (Nat.totient q : ℝ) / (q : ℝ) := by positivity
    linarith
  have hνNn : 0 ≤ νq := by
    dsimp only [νq]
    have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    linarith [(div_le_one hqPos).mpr (show (Nat.totient q : ℝ) ≤ (q : ℝ) by exact_mod_cast Nat.totient_le q)]
  have hnear : |lwrUnifEx (fun s : Fin n → ZMod q => (1 - νq) * sAdv s) -
      lwrUnifEx (fun s : Fin n → ZMod q =>
        lwrUnifEx (fun v : Fin m → ZMod q => lwrResponse D s (fun i => roundToZMod q p o (v i)) v))| ≤
      νq ^ n := by
    rw [← lwrUnifEx_sub]
    have habs : |lwrUnifEx (fun s : Fin n → ZMod q =>
        (1 - νq) * sAdv s -
          lwrUnifEx (fun v : Fin m → ZMod q => lwrResponse D s (fun i => roundToZMod q p o (v i)) v))| ≤
        lwrUnifEx (fun s : Fin n → ZMod q =>
          |(1 - νq) * sAdv s -
            lwrUnifEx (fun v : Fin m → ZMod q => lwrResponse D s (fun i => roundToZMod q p o (v i)) v)|) := by
      unfold lwrUnifEx
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    refine le_trans habs (le_trans ?_ (le_of_eq (lwrUnifEx_not_hasUnit (q := q) (n := n))))
    apply lwrUnifEx_mono; intro s
    rw [lwrEx_response D o s]
    by_cases hunit : ∃ i : Fin n, IsUnit (s i)
    · rw [ite_eq_right (not_not.mpr hunit)]
      have hdot := lwrUnifEx_dotProduct_of_hasUnit hunit (fun x : ZMod q => if IsUnit x then (1 : ℝ) else 0)
      have hunits : lwrUnifEx (fun x : ZMod q => if IsUnit x then (1 : ℝ) else 0) = 1 - νq := by
        dsimp only [νq]; unfold lwrUnifEx
        rw [ZMod.card, Finset.sum_boole]
        have hcard : (Finset.univ.filter (fun x : ZMod q => IsUnit x)).card = Nat.totient q := by
          have : (Finset.univ.filter (fun x : ZMod q => IsUnit x)).card = Fintype.card (ZMod q)ˣ := by
            refine Finset.card_nbij' (fun x => if hx : IsUnit x then hx.unit else 1)
              (fun u => (u : ZMod q)) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩
            · intro x hx
              have hu := (Finset.mem_filter.mp hx).2
              simp [dite_eq_left hu]
            · intro u _
              simp
          rw [this, ZMod.card_units_eq_totient]
        rw [hcard]; ring
      rw [hdot, hunits, sub_self, abs_zero]
    · rw [ite_eq_left hunit, ← sub_mul, abs_mul]
      have hsAdvLe : |sAdv s| ≤ 1 := by
        dsimp only [sAdv]
        have ha0 : 0 ≤ lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) => D A (fun i => roundToZMod q p o ((A *ᵥ s) i))) :=
          lwrUnifEx_nonneg fun _ => hD0 _ _
        have ha1 : lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) => D A (fun i => roundToZMod q p o ((A *ᵥ s) i))) ≤ 1 :=
          lwrUnifEx_le_const fun _ => hD1 _ _
        have hb0 : 0 ≤ lwrUnifEx (fun v : Fin m → ZMod q =>
            lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) => D A (fun i => roundToZMod q p o (v i)))) :=
          lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ => hD0 _ _
        have hb1 : lwrUnifEx (fun v : Fin m → ZMod q =>
            lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) => D A (fun i => roundToZMod q p o (v i)))) ≤ 1 :=
          lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ => hD1 _ _
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hpr0 : 0 ≤ lwrUnifEx (fun z : Fin n → ZMod q => if IsUnit (z ⬝ᵥ s) then (1 : ℝ) else 0) :=
        lwrUnifEx_nonneg fun _ => by split_ifs <;> norm_num
      have hpr1 : lwrUnifEx (fun z : Fin n → ZMod q => if IsUnit (z ⬝ᵥ s) then (1 : ℝ) else 0) ≤ 1 :=
        lwrUnifEx_le_const fun _ => by split_ifs <;> norm_num
      have hdiffLe : |(1 - νq) - lwrUnifEx (fun z : Fin n → ZMod q => if IsUnit (z ⬝ᵥ s) then (1 : ℝ) else 0)| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc |(1 - νq) - lwrUnifEx (fun z : Fin n → ZMod q => if IsUnit (z ⬝ᵥ s) then (1 : ℝ) else 0)| * |sAdv s|
          ≤ 1 * 1 := mul_le_mul hdiffLe hsAdvLe (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  rw [hadvEq, ← abs_of_nonneg h1mνNn, ← abs_mul, ← lwrUnifEx_mul_left]
  have htri := abs_sub_abs_le_abs_sub
    (lwrUnifEx (fun s : Fin n → ZMod q => (1 - νq) * sAdv s))
    (lwrUnifEx (fun s : Fin n → ZMod q =>
      lwrUnifEx (fun v : Fin m → ZMod q => lwrResponse D s (fun i => roundToZMod q p o (v i)) v)))
  linarith

/-- **Step 3 + Full Theorem 6.2 Core (`from_three_spares`)**:
Given any narrow median-zero error `ψ : Fin (2 * η + 1) → ℝ` (`2 * m * η * p ≤ q`) and any spare
error PMF `φ : ZMod q → ℝ` with `1 / θ ≤ φ x₀` (`θ > 0`), there exists a `[0, 1]`-valued
distinguisher `D_spares` for `m` samples with `ψ` + 3 spare samples with `φ` satisfying the exact
Theorem 6.2 square-root bound! -/
private theorem lwr_from_three_spares {m n q p η : ℕ} [NeZero q] [NeZero p]
    (hn2 : 2 ≤ n) (hm1 : 1 ≤ m) (hcoarse : 2 * m * η * p ≤ q) (o : ℤ)
    (ψ : Fin (2 * η + 1) → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * η + 1), ψ i = 1)
    (hmed : LWRMedianZero ψ)
    (φ : ZMod q → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∑ x : ZMod q, φ x = 1)
    (x₀ : ZMod q) {θ : ℝ} (hθPos : 0 < θ) (hlikely : 1 / θ ≤ φ x₀)
    (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod p) → ℝ)
    (hD0 : ∀ A w, 0 ≤ D A w) (hD1 : ∀ A w, D A w ≤ 1) :
    let ψMod := lwrNarrowModPMF (q := q) ψ
    let νq : ℝ := 1 - (Nat.totient q : ℝ) / (q : ℝ)
    let D_spares (A' : Matrix (Fin (m + 1)) (Fin n) (ZMod q)) (b' : Fin (m + 1) → ZMod q)
        (Z : Matrix (Fin 2) (Fin n) (ZMod q)) (h : Fin 2 → ZMod q) : ℝ :=
      lwrUnifEx (fun v : Fin m → ZMod q => lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀ A' b' Z h)
    let Exp_LWR_Real : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
        lwrUnifEx (fun s : Fin n → ZMod q => D A (fun i => roundToZMod q p o ((A *ᵥ s) i))))
    let Exp_LWR_Unif : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
        lwrUnifEx (fun v : Fin m → ZMod q => D A (fun i => roundToZMod q p o (v i))))
    let errSpares : (Fin (m + 1) → ZMod q) → ℝ := lwrPiPMF (Fin.cons φ (fun _ : Fin m => ψMod))
    let Exp_Spares_Real : ℝ :=
      lwrUnifEx (fun s : Fin n → ZMod q =>
        lwrUnifEx (fun A' : Matrix (Fin (m + 1)) (Fin n) (ZMod q) =>
          lwrPmfEx errSpares (fun e' : Fin (m + 1) → ZMod q =>
            lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
              lwrPmfEx (lwrIidPMF φ) (fun e₂ : Fin 2 → ZMod q =>
                D_spares A' (A' *ᵥ s + e') Z (Z *ᵥ s + e₂))))))
    let Exp_Spares_Unif : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin (m + 1)) (Fin n) (ZMod q) =>
        lwrUnifEx (fun b' : Fin (m + 1) → ZMod q =>
          lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
            lwrUnifEx (fun h : Fin 2 → ZMod q => D_spares A' b' Z h))))
    (∀ A' b' Z h, 0 ≤ D_spares A' b' Z h ∧ D_spares A' b' Z h ≤ 1) ∧
    |Exp_LWR_Real - Exp_LWR_Unif| ≤
      (Real.sqrt (8 * θ ^ 3 * (|Exp_Spares_Real - Exp_Spares_Unif| + 2 * νq ^ (n - 1))) + νq ^ n) /
        (1 - νq) := by
  intro ψMod νq D_spares Exp_LWR_Real Exp_LWR_Unif errSpares Exp_Spares_Real Exp_Spares_Unif
  have hψMod0 : ∀ x, 0 ≤ ψMod x := lwrNarrowModPMF_nonneg hψ0
  have hψMod1 : ∑ x : ZMod q, ψMod x = 1 := lwrNarrowModPMF_sum_eq_one hψ1
  have herr0 : ∀ e', 0 ≤ errSpares e' := fun e' =>
    Finset.prod_nonneg fun i _ => Fin.cases (hφ0 _) (fun _ => hψMod0 _) i
  have herr1 : ∑ e' : Fin (m + 1) → ZMod q, errSpares e' = 1 := by
    unfold errSpares lwrPiPMF; rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => Fin.cases hφ1 (fun _ => hψMod1) i
  have hDsp01 : ∀ A' b' Z h, 0 ≤ D_spares A' b' Z h ∧ D_spares A' b' Z h ≤ 1 := fun A' b' Z h =>
    ⟨lwrUnifEx_nonneg fun v => (lwrGuessAndAsk_bounds (fun _ _ => hD0 _ _) (fun _ _ => hD1 _ _) x₀ _ _ _ _).1,
     lwrUnifEx_le_const fun v => (lwrGuessAndAsk_bounds (fun _ _ => hD0 _ _) (fun _ _ => hD1 _ _) x₀ _ _ _ _).2⟩
  refine ⟨hDsp01, ?_⟩
  have h1mνPos : 0 < 1 - νq := by
    dsimp only [νq]
    have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    have htotPos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
    linarith [div_pos htotPos hqPos]
  -- Step 3 (`sq_response_le`):
  set square : ℝ :=
    lwrUnifEx (fun s : Fin n → ZMod q =>
      lwrUnifEx (fun v : Fin m → ZMod q =>
        lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod q =>
          lwrResponse D s (fun i => roundToZMod q p o (v i)) (v - e) ^ 2)))
  have hsqResp : (φ x₀) ^ 3 / 2 * square - 2 * νq ^ (n - 1) ≤ |Exp_Spares_Real - Exp_Spares_Unif| := by
    -- Pull `lwrUnifEx (fun v => ...)` out of `Exp_Spares_Real` and `Exp_Spares_Unif`!
    have hUnifPull : Exp_Spares_Unif =
        lwrUnifEx (fun v : Fin m → ZMod q =>
          lwrUnifEx (fun A' : Matrix (Fin (m + 1)) (Fin n) (ZMod q) =>
            lwrUnifEx (fun b' : Fin (m + 1) → ZMod q =>
              lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
                lwrUnifEx (fun h : Fin 2 → ZMod q =>
                  lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀ A' b' Z h))))) := by
      dsimp only [Exp_Spares_Unif, D_spares]
      have h1 : ∀ A' b' Z, lwrUnifEx (fun h => lwrUnifEx (fun v =>
            lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀ A' b' Z h)) =
          lwrUnifEx (fun v => lwrUnifEx (fun h =>
            lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀ A' b' Z h)) := fun _ _ _ => lwrUnifEx_comm _
      simp_rw [h1]
      have h2 : ∀ A' b', lwrUnifEx (fun Z => lwrUnifEx (fun v => lwrUnifEx (fun h =>
            lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀ A' b' Z h))) =
          lwrUnifEx (fun v => lwrUnifEx (fun Z => lwrUnifEx (fun h =>
            lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀ A' b' Z h))) := fun _ _ => lwrUnifEx_comm _
      simp_rw [h2]
      have h3 : ∀ A', lwrUnifEx (fun b' => lwrUnifEx (fun v => lwrUnifEx (fun Z => lwrUnifEx (fun h =>
            lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀ A' b' Z h)))) =
          lwrUnifEx (fun v => lwrUnifEx (fun b' => lwrUnifEx (fun Z => lwrUnifEx (fun h =>
            lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀ A' b' Z h)))) := fun _ => lwrUnifEx_comm _
      simp_rw [h3]
      exact lwrUnifEx_comm _
    have hRealPull : Exp_Spares_Real =
        lwrUnifEx (fun v : Fin m → ZMod q =>
          lwrUnifEx (fun s : Fin n → ZMod q =>
            lwrUnifEx (fun A' : Matrix (Fin (m + 1)) (Fin n) (ZMod q) =>
              lwrPmfEx errSpares (fun e' : Fin (m + 1) → ZMod q =>
                lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
                  lwrPmfEx (lwrIidPMF φ) (fun e₂ : Fin 2 → ZMod q =>
                    lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀ A' (A' *ᵥ s + e') Z (Z *ᵥ s + e₂))))))) := by
      dsimp only [Exp_Spares_Real, D_spares]
      have h1 : ∀ s A' e' Z, lwrPmfEx (lwrIidPMF φ) (fun e₂ => lwrUnifEx (fun v =>
            lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀ A' (A' *ᵥ s + e') Z (Z *ᵥ s + e₂))) =
          lwrUnifEx (fun v => lwrPmfEx (lwrIidPMF φ) (fun e₂ =>
            lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀ A' (A' *ᵥ s + e') Z (Z *ᵥ s + e₂))) :=
        fun _ _ _ _ => (lwrUnifEx_pmfEx_comm _ _).symm
      simp_rw [h1]
      have h2 : ∀ s A' e', lwrUnifEx (fun Z => lwrUnifEx (fun v => lwrPmfEx (lwrIidPMF φ) (fun e₂ =>
            lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀ A' (A' *ᵥ s + e') Z (Z *ᵥ s + e₂)))) =
          lwrUnifEx (fun v => lwrUnifEx (fun Z => lwrPmfEx (lwrIidPMF φ) (fun e₂ =>
            lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀ A' (A' *ᵥ s + e') Z (Z *ᵥ s + e₂)))) :=
        fun _ _ _ => lwrUnifEx_comm _
      simp_rw [h2]
      have h3 : ∀ s A', lwrPmfEx errSpares (fun e' => lwrUnifEx (fun v => lwrUnifEx (fun Z => lwrPmfEx (lwrIidPMF φ) (fun e₂ =>
            lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀ A' (A' *ᵥ s + e') Z (Z *ᵥ s + e₂))))) =
          lwrUnifEx (fun v => lwrPmfEx errSpares (fun e' => lwrUnifEx (fun Z => lwrPmfEx (lwrIidPMF φ) (fun e₂ =>
            lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀ A' (A' *ᵥ s + e') Z (Z *ᵥ s + e₂))))) :=
        fun _ _ => (lwrUnifEx_pmfEx_comm _ _).symm
      simp_rw [h3]
      have h4 : ∀ s, lwrUnifEx (fun A' => lwrUnifEx (fun v => lwrPmfEx errSpares (fun e' => lwrUnifEx (fun Z => lwrPmfEx (lwrIidPMF φ) (fun e₂ =>
            lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀ A' (A' *ᵥ s + e') Z (Z *ᵥ s + e₂)))))) =
          lwrUnifEx (fun v => lwrUnifEx (fun A' => lwrPmfEx errSpares (fun e' => lwrUnifEx (fun Z => lwrPmfEx (lwrIidPMF φ) (fun e₂ =>
            lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀ A' (A' *ᵥ s + e') Z (Z *ᵥ s + e₂)))))) :=
        fun _ => lwrUnifEx_comm _
      simp_rw [h4]
      exact lwrUnifEx_comm _
    refine le_trans ?_ (le_abs_self _)
    rw [hRealPull, hUnifPull, ← lwrUnifEx_sub]
    have hL : (φ x₀) ^ 3 / 2 * square - 2 * νq ^ (n - 1) =
        lwrUnifEx (fun v : Fin m → ZMod q =>
          (φ x₀) ^ 2 / 2 *
            (lwrUnifEx (fun s : Fin n → ZMod q =>
              φ x₀ * lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod q =>
                lwrGap (lwrWithLabels D o x₀ v) s (Fin.cons x₀ e) ^ 2))) -
            2 * νq ^ (n - 1)) := by
      simp_rw [lwrGap_withLabels, lwrUnifEx_mul_left]
      rw [lwrUnifEx_sub, lwrUnifEx_const, lwrUnifEx_mul_left, lwrUnifEx_mul_left, lwrUnifEx_comm]
      dsimp only [square]; ring
    rw [hL]
    apply lwrUnifEx_mono; intro v
    have hga := lwrGuessAndAsk_real hn2 errSpares herr0 herr1 φ hφ0 hφ1 x₀
      (lwrWithLabels D o x₀ v) (fun _ _ => hD0 _ _) (fun _ _ => hD1 _ _)
    have hgaR := lwrGuessAndAsk_random (lwrWithLabels D o x₀ v) x₀
    rw [hgaR]
    have hconsLe : ∀ s : Fin n → ZMod q,
        φ x₀ * lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod q =>
          lwrGap (lwrWithLabels D o x₀ v) s (Fin.cons x₀ e) ^ 2) ≤
        lwrPmfEx errSpares (fun e' : Fin (m + 1) → ZMod q =>
          lwrGap (lwrWithLabels D o x₀ v) s e' ^ 2) := by
      intro s
      have hsplit : lwrPmfEx errSpares (fun e' : Fin (m + 1) → ZMod q =>
            lwrGap (lwrWithLabels D o x₀ v) s e' ^ 2) =
          lwrPmfEx φ (fun a : ZMod q =>
            lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod q =>
              lwrGap (lwrWithLabels D o x₀ v) s (Fin.cons a e) ^ 2)) := by
        have htail : lwrPiPMF (Fin.tail (Fin.cons φ (fun _ : Fin m => ψMod) : Fin (m + 1) → ZMod q → ℝ)) =
            lwrIidPMF ψMod := by
          funext e; unfold lwrPiPMF lwrIidPMF; simp [Fin.tail]
        have hpi := lwrPmfEx_pi_cons (Fin.cons φ (fun _ : Fin m => ψMod) : Fin (m + 1) → ZMod q → ℝ)
          (fun e' : Fin (m + 1) → ZMod q => lwrGap (lwrWithLabels D o x₀ v) s e' ^ 2)
        rw [Fin.cons_zero, htail] at hpi
        exact hpi
      rw [hsplit]
      exact Finset.single_le_sum
        (f := fun a : ZMod q => φ a * lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod q =>
          lwrGap (lwrWithLabels D o x₀ v) s (Fin.cons a e) ^ 2))
        (fun a _ => mul_nonneg (hφ0 a)
          (Finset.sum_nonneg fun (e : Fin m → ZMod q) _ =>
            mul_nonneg (lwrIidPMF_nonneg hψMod0 e) (sq_nonneg _)))
        (Finset.mem_univ x₀)
    have hmonoS : lwrUnifEx (fun s : Fin n → ZMod q =>
          φ x₀ * lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod q =>
            lwrGap (lwrWithLabels D o x₀ v) s (Fin.cons x₀ e) ^ 2)) ≤
        lwrUnifEx (fun s : Fin n → ZMod q =>
          lwrPmfEx errSpares (fun e' : Fin (m + 1) → ZMod q =>
            lwrGap (lwrWithLabels D o x₀ v) s e' ^ 2)) :=
      lwrUnifEx_mono hconsLe
    have hmul := mul_le_mul_of_nonneg_left hmonoS (show 0 ≤ (φ x₀) ^ 2 / 2 by positivity)
    linarith
  -- Combine `lwrAdvantage_le_response`, `lwr_sq_ex_correct_le`, and `hsqResp`!
  rw [le_div_iff₀' h1mνPos]
  refine le_trans (lwrAdvantage_le_response D hD0 hD1 o) (add_le_add ?_ le_rfl)
  apply Real.abs_le_sqrt
  have hsqNn : 0 ≤ square :=
    lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ =>
      Finset.sum_nonneg fun e _ => mul_nonneg (lwrIidPMF_nonneg hψMod0 e) (sq_nonneg _)
  have h1le : 1 ≤ (θ * φ x₀) ^ 3 :=
    one_le_pow₀ ((div_le_iff₀' hθPos).mp hlikely)
  calc (lwrUnifEx (fun s : Fin n → ZMod q =>
          lwrUnifEx (fun v : Fin m → ZMod q => lwrResponse D s (fun i => roundToZMod q p o (v i)) v))) ^ 2
      ≤ lwrUnifEx (fun s : Fin n → ZMod q =>
          (lwrUnifEx (fun v : Fin m → ZMod q => lwrResponse D s (fun i => roundToZMod q p o (v i)) v)) ^ 2) :=
        lwrUnifEx_sq_le _
    _ ≤ 4 * square := by
        dsimp only [square]
        rw [← lwrUnifEx_mul_left]
        exact lwrUnifEx_mono fun s => lwr_sq_ex_correct_le o hψ0 hψ1 hmed hm1 hcoarse (lwrResponse D s)
    _ ≤ (θ * φ x₀) ^ 3 * (4 * square) :=
        le_mul_of_one_le_left (by positivity) h1le
    _ = 8 * θ ^ 3 * ((φ x₀) ^ 3 / 2 * square) := by ring
    _ ≤ 8 * θ ^ 3 * (|Exp_Spares_Real - Exp_Spares_Unif| + 2 * νq ^ (n - 1)) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Explicit black-box LWE distinguisher for Theorem 6.2 Part (a) (`m + 3` LWE samples,
error guess `x₀ : ZMod q`). -/
def lwrSameDimPartARed {m n q p : ℕ} [NeZero q]
    (o : ℤ) (x₀ : ZMod q)
    (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod p) → ℝ)
    (A : Matrix (Fin (m + 3)) (Fin n) (ZMod q)) (b : Fin (m + 3) → ZMod q) : ℝ :=
  let splitIdx : Fin (m + 1) ⊕ Fin 2 ≃ Fin (m + 3) := finSumFinEquiv
  lwrUnifEx (fun v : Fin m → ZMod q =>
    lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀
      (Matrix.of fun i => A (splitIdx (Sum.inl i))) (fun i => b (splitIdx (Sum.inl i)))
      (Matrix.of fun j => A (splitIdx (Sum.inr j))) (fun j => b (splitIdx (Sum.inr j))))

/-- Boundedness `0 ≤ lwrSameDimPartARed o x₀ D A b ≤ 1` directly from `0 ≤ D ≤ 1`. -/
theorem lwrSameDimPartARed_bounds {m n q p : ℕ} [NeZero q]
    (o : ℤ) (x₀ : ZMod q)
    {D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod p) → ℝ}
    (hD0 : ∀ A w, 0 ≤ D A w) (hD1 : ∀ A w, D A w ≤ 1)
    (A : Matrix (Fin (m + 3)) (Fin n) (ZMod q)) (b : Fin (m + 3) → ZMod q) :
    0 ≤ lwrSameDimPartARed o x₀ D A b ∧ lwrSameDimPartARed o x₀ D A b ≤ 1 :=
  ⟨lwrUnifEx_nonneg fun _ => (lwrGuessAndAsk_bounds (fun _ _ => hD0 _ _) (fun _ _ => hD1 _ _) x₀ _ _ _ _).1,
   lwrUnifEx_le_const fun _ => (lwrGuessAndAsk_bounds (fun _ _ => hD0 _ _) (fun _ _ => hD1 _ _) x₀ _ _ _ _).2⟩

/-- Explicit black-box LWE distinguisher for Theorem 6.2 Part (b) (`m` LWE samples + 3 freshly
drawn uniform spares). -/
def lwrSameDimPartBRed {m n q p : ℕ} [NeZero q]
    (o : ℤ)
    (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod p) → ℝ)
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (b : Fin m → ZMod q) : ℝ :=
  lwrUnifEx (fun a₀ : Fin n → ZMod q =>
    lwrUnifEx (fun b₀ : ZMod q =>
      lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
        lwrUnifEx (fun h : Fin 2 → ZMod q =>
          lwrUnifEx (fun v : Fin m → ZMod q =>
            lwrGuessAndAsk (lwrWithLabels D o 0 v) 0
              (Matrix.of (Fin.cons a₀ (fun i => A i))) (Fin.cons b₀ b) Z h)))))

/-- Boundedness `0 ≤ lwrSameDimPartBRed o D A b ≤ 1` directly from `0 ≤ D ≤ 1`. -/
theorem lwrSameDimPartBRed_bounds {m n q p : ℕ} [NeZero q]
    (o : ℤ)
    {D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod p) → ℝ}
    (hD0 : ∀ A w, 0 ≤ D A w) (hD1 : ∀ A w, D A w ≤ 1)
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (b : Fin m → ZMod q) :
    0 ≤ lwrSameDimPartBRed o D A b ∧ lwrSameDimPartBRed o D A b ≤ 1 :=
  ⟨lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ =>
      lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ =>
        (lwrGuessAndAsk_bounds (fun _ _ => hD0 _ _) (fun _ _ => hD1 _ _) 0 _ _ _ _).1,
   lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ =>
      lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ =>
        (lwrGuessAndAsk_bounds (fun _ _ => hD0 _ _) (fun _ _ => hD1 _ _) 0 _ _ _ _).2⟩

/-- Unified explicit black-box LWE distinguisher for Theorem 6.2 (dispatches to
`lwrSameDimPartARed` when `usePartB = false` and `lwrSameDimPartBRed` when `usePartB = true`). -/
def lwrSameDimRed {m n q p : ℕ} [NeZero q]
    (usePartB : Bool) (o : ℤ) (x₀ : ZMod q)
    (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod p) → ℝ) :
    Matrix (Fin (if usePartB then m else m + 3)) (Fin n) (ZMod q) →
      (Fin (if usePartB then m else m + 3) → ZMod q) → ℝ :=
  match usePartB with
  | false => lwrSameDimPartARed o x₀ D
  | true => lwrSameDimPartBRed o D

/-- Boundedness `0 ≤ lwrSameDimRed usePartB o x₀ D A b ≤ 1` directly from `0 ≤ D ≤ 1`. -/
theorem lwrSameDimRed_bounds {m n q p : ℕ} [NeZero q]
    (usePartB : Bool) (o : ℤ) (x₀ : ZMod q)
    {D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod p) → ℝ}
    (hD0 : ∀ A w, 0 ≤ D A w) (hD1 : ∀ A w, D A w ≤ 1)
    (A : Matrix (Fin (if usePartB then m else m + 3)) (Fin n) (ZMod q))
    (b : Fin (if usePartB then m else m + 3) → ZMod q) :
    0 ≤ lwrSameDimRed usePartB o x₀ D A b ∧ lwrSameDimRed usePartB o x₀ D A b ≤ 1 := by
  cases usePartB with
  | false => exact lwrSameDimPartARed_bounds o x₀ hD0 hD1 A b
  | true => exact lwrSameDimPartBRed_bounds o hD0 hD1 A b

/-- **Complete Assumption-Free Finite-PMF Game-Hybrid Reduction of Theorem 6.2
(`lwr_same_dimension_pmf_game_hybrid_reduction`)**:
For ANY `2 ≤ n`, `1 ≤ m`, `q, p > 0` (`p` need NOT divide `q`), `2 * m * η * p ≤ q`, narrow
median-zero error PMF `ψ : Fin (2 * η + 1) → ℝ` on `[-η, η]`, and ANY `[0, 1]`-valued distinguisher
`D` for `LWR(n, m, q, p, o)`:
- **Part (a)**: for any `θ > 0` and `x₀ : ZMod q` with `1 / θ ≤ lwrNarrowModPMF ψ x₀`, the
  explicit `[0, 1]`-valued distinguisher `D_red := lwrSameDimPartARed o x₀ D` for
  `LWE(n, m + 3, q, ψ)` satisfies
  `|Exp_LWR_Real - Exp_LWR_Unif| ≤ (√(8 θ³ (|Exp_LWE_Real - Exp_LWE_Unif| + 2 ν(q)^{n - 1})) + ν(q)^n) / (1 - ν(q))`.
- **Part (b)**: the explicit `[0, 1]`-valued distinguisher `D_red := lwrSameDimPartBRed o D` for
  `LWE(n, m, q, ψ)` satisfies
  `|Exp_LWR_Real - Exp_LWR_Unif| ≤ (√(8 q³ (|Exp_LWE_Real - Exp_LWE_Unif| + 2 ν(q)^{n - 1})) + ν(q)^n) / (1 - ν(q))`. -/
theorem lwr_same_dimension_pmf_game_hybrid_reduction
    {m n q p η : ℕ} [NeZero q] [NeZero p]
    (hn2 : 2 ≤ n) (hm1 : 1 ≤ m) (hcoarse : 2 * m * η * p ≤ q) (o : ℤ)
    (ψ : Fin (2 * η + 1) → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * η + 1), ψ i = 1)
    (hmed : LWRMedianZero ψ)
    (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod p) → ℝ)
    (hD0 : ∀ A w, 0 ≤ D A w) (hD1 : ∀ A w, D A w ≤ 1) :
    let ψMod := lwrNarrowModPMF (q := q) ψ
    let νq : ℝ := 1 - (Nat.totient q : ℝ) / (q : ℝ)
    let Exp_LWR_Real : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
        lwrUnifEx (fun s : Fin n → ZMod q => D A (fun i => roundToZMod q p o ((A *ᵥ s) i))))
    let Exp_LWR_Unif : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
        lwrUnifEx (fun v : Fin m → ZMod q => D A (fun i => roundToZMod q p o (v i))))
    (∀ {θ : ℝ} (_hθPos : 0 < θ) (x₀ : ZMod q) (_hlikely : 1 / θ ≤ ψMod x₀),
      let D_red := lwrSameDimPartARed o x₀ D
      let Exp_LWE_Real : ℝ :=
        lwrUnifEx (fun A : Matrix (Fin (m + 3)) (Fin n) (ZMod q) =>
          lwrUnifEx (fun s : Fin n → ZMod q =>
            lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin (m + 3) → ZMod q => D_red A (A *ᵥ s + e))))
      let Exp_LWE_Unif : ℝ :=
        lwrUnifEx (fun A : Matrix (Fin (m + 3)) (Fin n) (ZMod q) =>
          lwrUnifEx (fun b : Fin (m + 3) → ZMod q => D_red A b))
      (∀ A b, 0 ≤ D_red A b ∧ D_red A b ≤ 1) ∧
      |Exp_LWR_Real - Exp_LWR_Unif| ≤
        (Real.sqrt (8 * θ ^ 3 * (|Exp_LWE_Real - Exp_LWE_Unif| + 2 * νq ^ (n - 1))) + νq ^ n) /
          (1 - νq)) ∧
    (let D_red := lwrSameDimPartBRed o D
     let Exp_LWE_Real : ℝ :=
       lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
         lwrUnifEx (fun s : Fin n → ZMod q =>
           lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod q => D_red A (A *ᵥ s + e))))
     let Exp_LWE_Unif : ℝ :=
       lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
         lwrUnifEx (fun b : Fin m → ZMod q => D_red A b))
     (∀ A b, 0 ≤ D_red A b ∧ D_red A b ≤ 1) ∧
     |Exp_LWR_Real - Exp_LWR_Unif| ≤
       (Real.sqrt (8 * (q : ℝ) ^ 3 * (|Exp_LWE_Real - Exp_LWE_Unif| + 2 * νq ^ (n - 1))) + νq ^ n) /
         (1 - νq)) := by
  intro ψMod νq Exp_LWR_Real Exp_LWR_Unif
  have hψMod0 : ∀ x, 0 ≤ ψMod x := lwrNarrowModPMF_nonneg hψ0
  have hψMod1 : ∑ x : ZMod q, ψMod x = 1 := lwrNarrowModPMF_sum_eq_one hψ1
  constructor
  · -- **Part (a)**: `m + 3` LWE samples split into `(m + 1, 2)` via `finSumFinEquiv`!
    intro θ hθPos x₀ hlikely
    have hcore := lwr_from_three_spares hn2 hm1 hcoarse o ψ hψ0 hψ1 hmed ψMod hψMod0 hψMod1 x₀
      hθPos hlikely D hD0 hD1
    let D_spares (A' : Matrix (Fin (m + 1)) (Fin n) (ZMod q)) (b' : Fin (m + 1) → ZMod q)
        (Z : Matrix (Fin 2) (Fin n) (ZMod q)) (h : Fin 2 → ZMod q) : ℝ :=
      lwrUnifEx (fun v : Fin m → ZMod q => lwrGuessAndAsk (lwrWithLabels D o x₀ v) x₀ A' b' Z h)
    let splitIdx : Fin (m + 1) ⊕ Fin 2 ≃ Fin (m + 3) := finSumFinEquiv
    let D_red := lwrSameDimPartARed o x₀ D
    refine ⟨lwrSameDimPartARed_bounds o x₀ hD0 hD1, ?_⟩
    -- Show `Exp_LWE_Real = Exp_Spares_Real` and `Exp_LWE_Unif = Exp_Spares_Unif` by splitting `Fin (m + 3) ≃ Fin (m + 1) ⊕ Fin 2`!
    let matEq : (Matrix (Fin (m + 1)) (Fin n) (ZMod q) × Matrix (Fin 2) (Fin n) (ZMod q)) ≃
        Matrix (Fin (m + 3)) (Fin n) (ZMod q) :=
      { toFun := fun p => Matrix.of fun l => Sum.elim (fun i => p.1 i) (fun j => p.2 j) (splitIdx.symm l)
        invFun := fun A => (Matrix.of fun i => A (splitIdx (Sum.inl i)), Matrix.of fun j => A (splitIdx (Sum.inr j)))
        left_inv := fun ⟨A', Z⟩ => Prod.ext (by ext i k; simp) (by ext j k; simp)
        right_inv := fun A => by
          ext l k
          rcases h : splitIdx.symm l with i | j
          · have hl : splitIdx (Sum.inl i) = l := by rw [← h, Equiv.apply_symm_apply]
            simp [h, hl]
          · have hl : splitIdx (Sum.inr j) = l := by rw [← h, Equiv.apply_symm_apply]
            simp [h, hl] }
    let vecEq : ((Fin (m + 1) → ZMod q) × (Fin 2 → ZMod q)) ≃ (Fin (m + 3) → ZMod q) :=
      { toFun := fun p l => Sum.elim p.1 p.2 (splitIdx.symm l)
        invFun := fun b => (fun i => b (splitIdx (Sum.inl i)), fun j => b (splitIdx (Sum.inr j)))
        left_inv := fun ⟨b', h⟩ => Prod.ext (funext fun i => by simp) (funext fun j => by simp)
        right_inv := fun b => funext fun l => by
          rcases h : splitIdx.symm l with i | j
          · have hl : splitIdx (Sum.inl i) = l := by rw [← h, Equiv.apply_symm_apply]
            simp [h, hl]
          · have hl : splitIdx (Sum.inr j) = l := by rw [← h, Equiv.apply_symm_apply]
            simp [h, hl] }
    have hUnifEq :
        lwrUnifEx (fun A : Matrix (Fin (m + 3)) (Fin n) (ZMod q) =>
          lwrUnifEx (fun b : Fin (m + 3) → ZMod q => D_red A b)) =
        lwrUnifEx (fun A' : Matrix (Fin (m + 1)) (Fin n) (ZMod q) =>
          lwrUnifEx (fun b' : Fin (m + 1) → ZMod q =>
            lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
              lwrUnifEx (fun h : Fin 2 → ZMod q => D_spares A' b' Z h)))) := by
      have hmatProd :
          lwrUnifEx (fun A : Matrix (Fin (m + 3)) (Fin n) (ZMod q) =>
            lwrUnifEx (fun b : Fin (m + 3) → ZMod q => D_red A b)) =
          lwrUnifEx (fun A' : Matrix (Fin (m + 1)) (Fin n) (ZMod q) =>
            lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
              lwrUnifEx (fun b : Fin (m + 3) → ZMod q => D_red (matEq (A', Z)) b))) :=
        (lwrUnifEx_bijective matEq matEq.bijective _).symm.trans
          (lwrUnifEx_prod (fun A' Z => lwrUnifEx (fun b => D_red (matEq (A', Z)) b)))
      rw [hmatProd]
      have hforB : ∀ A' Z,
          lwrUnifEx (fun b : Fin (m + 3) → ZMod q => D_red (matEq (A', Z)) b) =
          lwrUnifEx (fun b' : Fin (m + 1) → ZMod q => lwrUnifEx (fun h : Fin 2 → ZMod q => D_spares A' b' Z h)) := by
        intro A' Z
        have hvecProd :
            lwrUnifEx (fun b : Fin (m + 3) → ZMod q => D_red (matEq (A', Z)) b) =
            lwrUnifEx (fun b' : Fin (m + 1) → ZMod q =>
              lwrUnifEx (fun h : Fin 2 → ZMod q => D_red (matEq (A', Z)) (vecEq (b', h)))) :=
          (lwrUnifEx_bijective vecEq vecEq.bijective _).symm.trans
            (lwrUnifEx_prod (fun b' h => D_red (matEq (A', Z)) (vecEq (b', h))))
        rw [hvecProd]
        refine congrArg lwrUnifEx (funext fun b' => congrArg lwrUnifEx (funext fun h => ?_))
        dsimp only [D_red, lwrSameDimPartARed, D_spares]
        have hm1 : (Matrix.of fun i => (matEq (A', Z)) (splitIdx (Sum.inl i))) = A' := by ext i k; simp [matEq]
        have hm2 : (Matrix.of fun j => (matEq (A', Z)) (splitIdx (Sum.inr j))) = Z := by ext j k; simp [matEq]
        have hv1 : (fun i => vecEq (b', h) (splitIdx (Sum.inl i))) = b' := funext fun i => by simp [vecEq]
        have hv2 : (fun j => vecEq (b', h) (splitIdx (Sum.inr j))) = h := funext fun j => by simp [vecEq]
        rw [hm1, hm2, hv1, hv2]
      simp_rw [hforB]
      exact congrArg lwrUnifEx (funext fun A' => lwrUnifEx_comm _)
    have hRealEq :
        lwrUnifEx (fun A : Matrix (Fin (m + 3)) (Fin n) (ZMod q) =>
          lwrUnifEx (fun s : Fin n → ZMod q =>
            lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin (m + 3) → ZMod q => D_red A (A *ᵥ s + e)))) =
        lwrUnifEx (fun s : Fin n → ZMod q =>
          lwrUnifEx (fun A' : Matrix (Fin (m + 1)) (Fin n) (ZMod q) =>
            lwrPmfEx (lwrPiPMF (Fin.cons ψMod (fun _ : Fin m => ψMod))) (fun e' : Fin (m + 1) → ZMod q =>
              lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
                lwrPmfEx (lwrIidPMF ψMod) (fun e₂ : Fin 2 → ZMod q =>
                  D_spares A' (A' *ᵥ s + e') Z (Z *ᵥ s + e₂)))))) := by
      have hconsSame : (Fin.cons ψMod (fun _ : Fin m => ψMod) : Fin (m + 1) → ZMod q → ℝ) = fun _ => ψMod :=
        funext fun i => Fin.cases rfl (fun _ => rfl) i
      rw [hconsSame, lwrUnifEx_comm]
      refine congrArg lwrUnifEx (funext fun s => ?_)
      have hmatProdS :
          lwrUnifEx (fun A : Matrix (Fin (m + 3)) (Fin n) (ZMod q) =>
            lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin (m + 3) → ZMod q => D_red A (A *ᵥ s + e))) =
          lwrUnifEx (fun A' : Matrix (Fin (m + 1)) (Fin n) (ZMod q) =>
            lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
              lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin (m + 3) → ZMod q =>
                D_red (matEq (A', Z)) (matEq (A', Z) *ᵥ s + e)))) :=
        (lwrUnifEx_bijective matEq matEq.bijective _).symm.trans
          (lwrUnifEx_prod (fun A' Z => lwrPmfEx (lwrIidPMF ψMod) (fun e =>
            D_red (matEq (A', Z)) (matEq (A', Z) *ᵥ s + e))))
      rw [hmatProdS]
      have hforE : ∀ A' Z,
          lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin (m + 3) → ZMod q => D_red (matEq (A', Z)) (matEq (A', Z) *ᵥ s + e)) =
          lwrPmfEx (lwrPiPMF (fun _ : Fin (m + 1) => ψMod)) (fun e' : Fin (m + 1) → ZMod q =>
            lwrPmfEx (lwrIidPMF ψMod) (fun e₂ : Fin 2 → ZMod q => D_spares A' (A' *ᵥ s + e') Z (Z *ᵥ s + e₂))) := by
        intro A' Z
        unfold lwrPmfEx lwrIidPMF lwrPiPMF
        rw [← Fintype.sum_equiv vecEq _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun e' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₂ _ => ?_
        have hprod : (∏ l : Fin (m + 3), ψMod (vecEq (e', e₂) l)) =
            (∏ i : Fin (m + 1), ψMod (e' i)) * (∏ j : Fin 2, ψMod (e₂ j)) := by
          rw [← Fintype.prod_equiv splitIdx _ _ (fun _ => rfl), Fintype.prod_sum_type]
          simp [vecEq]
        have hD : D_red (matEq (A', Z)) (matEq (A', Z) *ᵥ s + vecEq (e', e₂)) =
            D_spares A' (A' *ᵥ s + e') Z (Z *ᵥ s + e₂) := by
          dsimp only [D_red, lwrSameDimPartARed, D_spares]
          have hm1 : (Matrix.of fun i => (matEq (A', Z)) (splitIdx (Sum.inl i))) = A' := by ext i k; simp [matEq]
          have hm2 : (Matrix.of fun j => (matEq (A', Z)) (splitIdx (Sum.inr j))) = Z := by ext j k; simp [matEq]
          have hv1 : (fun i => (matEq (A', Z) *ᵥ s + vecEq (e', e₂)) (splitIdx (Sum.inl i))) = A' *ᵥ s + e' := by
            ext i; simp [matEq, vecEq, Matrix.mulVec, dotProduct]
          have hv2 : (fun j => (matEq (A', Z) *ᵥ s + vecEq (e', e₂)) (splitIdx (Sum.inr j))) = Z *ᵥ s + e₂ := by
            ext j; simp [matEq, vecEq, Matrix.mulVec, dotProduct]
          rw [hm1, hm2, hv1, hv2]
        dsimp only
        rw [hprod, hD]; ring
      simp_rw [hforE]
      exact congrArg lwrUnifEx (funext fun A' => lwrUnifEx_pmfEx_comm _ _)
    rw [hRealEq, hUnifEq]
    exact hcore.2
  · -- **Part (b)**: `m` LWE samples + 3 freshly drawn uniform spares (`φ = unif(ZMod q)`, `θ = q`, `x₀ = 0`)!
    let unifZ : ZMod q → ℝ := fun _ => 1 / (Fintype.card (ZMod q) : ℝ)
    have hunifZ0 : ∀ x, 0 ≤ unifZ x := fun _ => by dsimp only [unifZ]; positivity
    have hunifZ1 : ∑ x : ZMod q, unifZ x = 1 := by
      unfold unifZ
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    have hlikely : 1 / (q : ℝ) ≤ unifZ 0 := by simp [unifZ, ZMod.card]
    have hcore := lwr_from_three_spares hn2 hm1 hcoarse o ψ hψ0 hψ1 hmed unifZ hunifZ0 hunifZ1 0
      hqPos hlikely D hD0 hD1
    let D_spares (A' : Matrix (Fin (m + 1)) (Fin n) (ZMod q)) (b' : Fin (m + 1) → ZMod q)
        (Z : Matrix (Fin 2) (Fin n) (ZMod q)) (h : Fin 2 → ZMod q) : ℝ :=
      lwrUnifEx (fun v : Fin m → ZMod q => lwrGuessAndAsk (lwrWithLabels D o 0 v) 0 A' b' Z h)
    let D_red := lwrSameDimPartBRed o D
    have hDredB : ∀ A b, D_red A b =
        lwrUnifEx (fun a₀ : Fin n → ZMod q =>
          lwrUnifEx (fun b₀ : ZMod q =>
            lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
              lwrUnifEx (fun h : Fin 2 → ZMod q =>
                D_spares (Matrix.of (Fin.cons a₀ (fun i => A i))) (Fin.cons b₀ b) Z h)))) :=
      fun _ _ => rfl
    refine ⟨lwrSameDimPartBRed_bounds o hD0 hD1, ?_⟩
    have hUnifEq :
        lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
          lwrUnifEx (fun b : Fin m → ZMod q => D_red A b)) =
        lwrUnifEx (fun A' : Matrix (Fin (m + 1)) (Fin n) (ZMod q) =>
          lwrUnifEx (fun b' : Fin (m + 1) → ZMod q =>
            lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
              lwrUnifEx (fun h : Fin 2 → ZMod q => D_spares A' b' Z h)))) := by
      simp_rw [hDredB]
      rw [lwrUnifEx_firstRow]
      let vecCons : (ZMod q × (Fin m → ZMod q)) ≃ (Fin (m + 1) → ZMod q) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun b' => (b' 0, Fin.tail b')
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (by ext i; simp [Fin.tail])
          right_inv := fun b' => Fin.cons_self_tail b' }
      have hforA : ∀ A : Matrix (Fin m) (Fin n) (ZMod q),
          lwrUnifEx (fun b : Fin m → ZMod q =>
            lwrUnifEx (fun a₀ : Fin n → ZMod q =>
              lwrUnifEx (fun b₀ : ZMod q =>
                lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
                  lwrUnifEx (fun h : Fin 2 → ZMod q =>
                    D_spares (Matrix.of (Fin.cons a₀ (fun i => A i))) (Fin.cons b₀ b) Z h))))) =
          lwrUnifEx (fun a₀ : Fin n → ZMod q =>
            lwrUnifEx (fun b' : Fin (m + 1) → ZMod q =>
              lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
                lwrUnifEx (fun h : Fin 2 → ZMod q =>
                  D_spares (Matrix.of (Fin.cons a₀ (fun i => A i))) b' Z h)))) := by
        intro A
        rw [lwrUnifEx_comm]
        refine congrArg lwrUnifEx (funext fun a₀ => ?_)
        rw [lwrUnifEx_comm, ← lwrUnifEx_prod]
        exact lwrUnifEx_bijective vecCons vecCons.bijective
          (fun b' => lwrUnifEx (fun Z => lwrUnifEx (fun h =>
            D_spares (Matrix.of (Fin.cons a₀ (fun i => A i))) b' Z h)))
      simp_rw [hforA]
      exact lwrUnifEx_comm _
    have hRealEq :
        lwrUnifEx (fun A : Matrix (Fin m) (Fin n) (ZMod q) =>
          lwrUnifEx (fun s : Fin n → ZMod q =>
            lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod q => D_red A (A *ᵥ s + e)))) =
        lwrUnifEx (fun s : Fin n → ZMod q =>
          lwrUnifEx (fun A' : Matrix (Fin (m + 1)) (Fin n) (ZMod q) =>
            lwrPmfEx (lwrPiPMF (Fin.cons unifZ (fun _ : Fin m => ψMod))) (fun e' : Fin (m + 1) → ZMod q =>
              lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
                lwrPmfEx (lwrIidPMF unifZ) (fun e₂ : Fin 2 → ZMod q =>
                  D_spares A' (A' *ᵥ s + e') Z (Z *ᵥ s + e₂)))))) := by
      simp_rw [hDredB]
      rw [lwrUnifEx_comm]
      refine congrArg lwrUnifEx (funext fun s => ?_)
      rw [lwrUnifEx_firstRow]
      have hpull : ∀ A : Matrix (Fin m) (Fin n) (ZMod q),
          lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin m → ZMod q =>
            lwrUnifEx (fun a₀ : Fin n → ZMod q =>
              lwrUnifEx (fun b₀ : ZMod q =>
                lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
                  lwrUnifEx (fun h : Fin 2 → ZMod q =>
                    D_spares (Matrix.of (Fin.cons a₀ (fun i => A i))) (Fin.cons b₀ (A *ᵥ s + e)) Z h))))) =
          lwrUnifEx (fun a₀ : Fin n → ZMod q =>
            lwrPmfEx (lwrPiPMF (Fin.cons unifZ (fun _ : Fin m => ψMod))) (fun e' : Fin (m + 1) → ZMod q =>
              lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
                lwrPmfEx (lwrIidPMF unifZ) (fun e₂ : Fin 2 → ZMod q =>
                  D_spares (Matrix.of (Fin.cons a₀ (fun i => A i)))
                    (Matrix.of (Fin.cons a₀ (fun i => A i)) *ᵥ s + e') Z (Z *ᵥ s + e₂))))) := by
        intro A
        rw [← lwrUnifEx_pmfEx_comm]
        refine congrArg lwrUnifEx (funext fun a₀ => ?_)
        rw [lwrPmfEx_pi_cons, Fin.cons_zero]
        have htail : lwrPiPMF (Fin.tail (Fin.cons unifZ (fun _ : Fin m => ψMod) : Fin (m + 1) → ZMod q → ℝ)) = lwrIidPMF ψMod := by
          funext e; unfold lwrPiPMF lwrIidPMF; simp [Fin.tail]
        rw [htail]
        have hshift0 : ∀ e : Fin m → ZMod q,
            lwrUnifEx (fun b₀ : ZMod q =>
              lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
                lwrUnifEx (fun h : Fin 2 → ZMod q =>
                  D_spares (Matrix.of (Fin.cons a₀ (fun i => A i))) (Fin.cons b₀ (A *ᵥ s + e)) Z h))) =
            lwrPmfEx unifZ (fun e₀ : ZMod q =>
              lwrUnifEx (fun Z : Matrix (Fin 2) (Fin n) (ZMod q) =>
                lwrPmfEx (lwrIidPMF unifZ) (fun e₂ : Fin 2 → ZMod q =>
                  D_spares (Matrix.of (Fin.cons a₀ (fun i => A i)))
                    (Matrix.of (Fin.cons a₀ (fun i => A i)) *ᵥ s + Fin.cons e₀ e) Z (Z *ᵥ s + e₂)))) := by
          intro e
          rw [← lwrUnifEx_add_left (a₀ ⬝ᵥ s) (fun b₀ =>
            lwrUnifEx (fun Z => lwrUnifEx (fun h =>
              D_spares (Matrix.of (Fin.cons a₀ (fun i => A i))) (Fin.cons b₀ (A *ᵥ s + e)) Z h)))]
          have hpmf0 : ∀ G : ZMod q → ℝ, lwrUnifEx G = lwrPmfEx unifZ G := fun G => by
            unfold lwrUnifEx lwrPmfEx unifZ; rw [Finset.mul_sum]
          rw [hpmf0]
          refine Finset.sum_congr rfl fun e₀ _ => congrArg (unifZ e₀ * ·) ?_
          refine congrArg lwrUnifEx (funext fun Z => ?_)
          rw [← lwrUnifEx_add_left (Z *ᵥ s) (fun h =>
            D_spares (Matrix.of (Fin.cons a₀ (fun i => A i))) (Fin.cons (a₀ ⬝ᵥ s + e₀) (A *ᵥ s + e)) Z h)]
          have hconsAdd : Fin.cons (a₀ ⬝ᵥ s + e₀) (A *ᵥ s + e) =
              Matrix.of (Fin.cons a₀ (fun i => A i)) *ᵥ s + Fin.cons e₀ e := by
            ext i; refine Fin.cases ?_ (fun k => ?_) i
            · simp [Matrix.mulVec]
            · simp [Matrix.mulVec]
          rw [hconsAdd]
          unfold lwrUnifEx lwrPmfEx lwrIidPMF unifZ
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, _root_.one_div_pow,
            Fintype.card_fun, Nat.cast_pow, ← Finset.mul_sum]
        simp_rw [hshift0]
        unfold lwrPmfEx; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e₀ _ => Finset.sum_congr rfl fun e _ => by ring
      simp_rw [hpull]
      exact lwrUnifEx_comm _
    rw [hRealEq, hUnifEq]
    exact hcore.2

/-- When `p ∣ q` (`q = k * p`), rounding a uniform vector `v : Fin m → ZMod (k * p)` produces the
exact uniform distribution on `Fin m → ZMod p`, bridging `lwr_same_dimension_pmf_game_hybrid_reduction`'s
general `roundToZMod q p o ∘ v` uniform baseline to uniform `w : Fin m → ZMod p`. -/
theorem lwr_same_dimension_unif_eq_balanced {m k p : ℕ} [NeZero (k * p)] [NeZero p]
    (hk : 0 < k) (hp : 0 < p) (o : ℤ) (F : (Fin m → ZMod p) → ℝ) :
    lwrUnifEx (fun v : Fin m → ZMod (k * p) => F (fun i => roundToZMod (k * p) p o (v i))) =
      lwrUnifEx F := by
  have h1 : ∀ (w : Fin m → ZMod p),
      (Finset.univ.filter (fun v : Fin m → ZMod (k * p) =>
        (fun i => roundToZMod (k * p) p o (v i)) = w)).card = k ^ m := by
    intro w
    have hbij : (Finset.univ.filter (fun v : Fin m → ZMod (k * p) =>
        (fun i => roundToZMod (k * p) p o (v i)) = w)).card =
        (Finset.univ : Finset (Fin m → Fin k)).card := by
      refine Finset.card_nbij'
        (fun v i =>
          let eZ := ((k : ℤ) * ((w i).val : ℤ) - ((v i).val : ℤ))
          let eMod := ((o / (p : ℤ) - eZ) % ((k * p : ℕ) : ℤ)).toNat
          ⟨eMod % k, Nat.mod_lt _ hk⟩)
        (fun idx i => (((k : ℤ) * ((w i).val : ℤ) - lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod (k * p)))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro idx _
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, funext fun i => ?_⟩
        exact lwr_tiling_round hk hp o (w i) (lwrRoundingErrorZ p o (idx i))
          (by unfold lwrRoundingErrorZ; have := (idx i).isLt; omega)
          (by unfold lwrRoundingErrorZ; omega)
      · intro v hv
        have hveq := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
        funext i
        have hi : roundToZMod (k * p) p o (v i) = w i := congrFun hveq i
        obtain ⟨idx, hidx⟩ := (lwr_tiling_bijective hk hp o).2 (v i)
        have hwi : idx.1 = w i := by
          have := lwr_tiling_round hk hp o idx.1 (lwrRoundingErrorZ p o idx.2)
            (by unfold lwrRoundingErrorZ; have := idx.2.isLt; omega)
            (by unfold lwrRoundingErrorZ; omega)
          have heq' : (((k : ℤ) * (idx.1.val : ℤ) - lwrRoundingErrorZ p o idx.2 : ℤ) : ZMod (k * p)) = v i := hidx
          rw [heq', hi] at this; exact this.symm
        change (((k : ℤ) * ((w i).val : ℤ) -
          lwrRoundingErrorZ p o ⟨(((o / (p : ℤ) - ((k : ℤ) * ((w i).val : ℤ) - ((v i).val : ℤ))) %
            ((k * p : ℕ) : ℤ)).toNat % k), _⟩ : ℤ) : ZMod (k * p)) = v i
        have htil : lwrTilingMap k p o idx =
            (((k : ℤ) * ((w i).val : ℤ) - lwrRoundingErrorZ p o idx.2 : ℤ) : ZMod (k * p)) := by
          unfold lwrTilingMap lwrRoundingErrorZ; rw [hwi]
        have hkpPos : (0 : ℤ) < ((k * p : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hk hp
        have hmod : (o / (p : ℤ) - ((k : ℤ) * ((w i).val : ℤ) - (((v i).val : ℕ) : ℤ))) % ((k * p : ℕ) : ℤ) =
            (idx.2.val : ℤ) := by
          have hvcast : (((v i).val : ℕ) : ℤ) ≡ (k : ℤ) * ((w i).val : ℤ) - lwrRoundingErrorZ p o idx.2
              [ZMOD ((k * p : ℕ) : ℤ)] := by
            rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val, ← hidx, htil]
          have hsub : o / (p : ℤ) - ((k : ℤ) * ((w i).val : ℤ) - (((v i).val : ℕ) : ℤ)) ≡
              (idx.2.val : ℤ) [ZMOD ((k * p : ℕ) : ℤ)] := by
            have := hvcast.add_left (o / (p : ℤ) - (k : ℤ) * ((w i).val : ℤ))
            have hL : o / (p : ℤ) - (k : ℤ) * ((w i).val : ℤ) + (((v i).val : ℕ) : ℤ) =
                o / (p : ℤ) - ((k : ℤ) * ((w i).val : ℤ) - (((v i).val : ℕ) : ℤ)) := by ring
            have hR : o / (p : ℤ) - (k : ℤ) * ((w i).val : ℤ) +
                ((k : ℤ) * ((w i).val : ℤ) - lwrRoundingErrorZ p o idx.2) = (idx.2.val : ℤ) := by
              unfold lwrRoundingErrorZ; ring
            rwa [hL, hR] at this
          rw [Int.ModEq] at hsub
          have hlt : (idx.2.val : ℤ) < ((k * p : ℕ) : ℤ) := by
            have : idx.2.val < k * p := lt_of_lt_of_le idx.2.isLt (Nat.le_mul_of_pos_right k hp)
            exact_mod_cast this
          rw [hsub, Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]
        have hlt2 : idx.2.val < k := idx.2.isLt
        rw [← hidx, htil]
        have hmodEq : (o / (p : ℤ) - ((k : ℤ) * ((w i).val : ℤ) - (((((k : ℤ) * ((w i).val : ℤ) -
            lwrRoundingErrorZ p o idx.2 : ℤ) : ZMod (k * p)).val : ℕ) : ℤ))) % ((k * p : ℕ) : ℤ) =
            (idx.2.val : ℤ) := by
          rw [← htil, hidx]; exact hmod
        have hfin : (⟨(((o / (p : ℤ) - ((k : ℤ) * ((w i).val : ℤ) - (((((k : ℤ) * ((w i).val : ℤ) -
            lwrRoundingErrorZ p o idx.2 : ℤ) : ZMod (k * p)).val : ℕ) : ℤ))) %
            ((k * p : ℕ) : ℤ)).toNat % k), Nat.mod_lt _ hk⟩ : Fin k) = idx.2 :=
          Fin.ext (by dsimp only; rw [hmodEq, Int.toNat_natCast, Nat.mod_eq_of_lt hlt2])
        rw [hfin]
      · intro idx _
        funext i
        apply Fin.ext
        have hkpPos : (0 : ℤ) < ((k * p : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hk hp
        set v0 : ZMod (k * p) := (((k : ℤ) * ((w i).val : ℤ) - lwrRoundingErrorZ p o (idx i) : ℤ) : ZMod (k * p))
        have hvcast : ((v0.val : ℕ) : ℤ) ≡ (k : ℤ) * ((w i).val : ℤ) - lwrRoundingErrorZ p o (idx i)
            [ZMOD ((k * p : ℕ) : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]; simp [v0]
        have hsub : o / (p : ℤ) - ((k : ℤ) * ((w i).val : ℤ) - ((v0.val : ℕ) : ℤ)) ≡
            ((idx i).val : ℤ) [ZMOD ((k * p : ℕ) : ℤ)] := by
          have := hvcast.add_left (o / (p : ℤ) - (k : ℤ) * ((w i).val : ℤ))
          have hL : o / (p : ℤ) - (k : ℤ) * ((w i).val : ℤ) + ((v0.val : ℕ) : ℤ) =
              o / (p : ℤ) - ((k : ℤ) * ((w i).val : ℤ) - ((v0.val : ℕ) : ℤ)) := by ring
          have hR : o / (p : ℤ) - (k : ℤ) * ((w i).val : ℤ) +
              ((k : ℤ) * ((w i).val : ℤ) - lwrRoundingErrorZ p o (idx i)) = ((idx i).val : ℤ) := by
            unfold lwrRoundingErrorZ; ring
          rwa [hL, hR] at this
        rw [Int.ModEq] at hsub
        have hlt : ((idx i).val : ℤ) < ((k * p : ℕ) : ℤ) := by
          have : (idx i).val < k * p := lt_of_lt_of_le (idx i).isLt (Nat.le_mul_of_pos_right k hp)
          exact_mod_cast this
        have hmod : (o / (p : ℤ) - ((k : ℤ) * ((w i).val : ℤ) - ((v0.val : ℕ) : ℤ))) % ((k * p : ℕ) : ℤ) =
            ((idx i).val : ℤ) := by
          rw [hsub, Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]
        dsimp only [v0] at hmod ⊢
        rw [hmod, Int.toNat_natCast, Nat.mod_eq_of_lt (idx i).isLt]
    rw [hbij]; simp
  unfold lwrUnifEx
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun v : Fin m → ZMod (k * p) => fun i => roundToZMod (k * p) p o (v i))
    (fun _ _ => Finset.mem_univ _)]
  have hfiber : ∀ w : Fin m → ZMod p,
      ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod (k * p) =>
        (fun i => roundToZMod (k * p) p o (v i)) = w),
        F (fun i => roundToZMod (k * p) p o (v i)) = ((k : ℝ) ^ m) * F w := by
    intro w
    have hc : ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod (k * p) =>
        (fun i => roundToZMod (k * p) p o (v i)) = w),
        F (fun i => roundToZMod (k * p) p o (v i)) =
        ∑ _v ∈ Finset.univ.filter (fun v : Fin m → ZMod (k * p) =>
          (fun i => roundToZMod (k * p) p o (v i)) = w), F w :=
      Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
    rw [hc, Finset.sum_const, h1 w, nsmul_eq_mul, Nat.cast_pow]
  simp_rw [hfiber]
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, mul_pow]
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  field_simp [hkPos.ne', hpPos.ne']

/-- **Complete Assumption-Free Finite-PMF Theorem 6.2 Narrow-Error Security Transfer
(`reduceLWR_sameDimension_pmf_transfer_closed`)**:
Composes `lwr_same_dimension_pmf_game_hybrid_reduction` with
`reduceLWR_sameDimension_transfer_closed` (eliminating `hThm62`, `hLeOne`, AND existential
`∃ D_red` by exposing the explicit black-box reduction `D_red := lwrSameDimRed usePartB lwr.offset x₀ D`),
handling BOTH Part (a) (`usePartB = false`, `mVal + 3` samples) and Part (b) (`usePartB = true`,
`mVal` samples, requiring ZERO peak-mass hypothesis!). -/
theorem reduceLWR_sameDimension_pmf_transfer_closed
    {lwr : LWRParams} {psi : NoiseDist} {usePartB : Bool} {mVal eta prec : ℕ} {lweTargetBits : ℚ}
    [NeZero lwr.q] [NeZero lwr.p]
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hm : lwr.m = some mVal) (hn2 : 2 ≤ lwr.n) (hm1 : 1 ≤ mVal)
    (hmedDist : LWR.isMedianZeroNoiseDist psi = true)
    (hnarrow : LWR.narrowBound psi = some eta)
    (hfit : 2 * mVal * eta * lwr.p ≤ lwr.q)
    (ψ : Fin (2 * eta + 1) → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * eta + 1), ψ i = 1)
    (hmed : LWRMedianZero ψ)
    (x₀ : ZMod lwr.q)
    (hpeak : usePartB = false →
      1 / (LWR.peakInverseMass psi eta : ℝ) ≤ lwrNarrowModPMF (q := lwr.q) ψ x₀)
    (D : Matrix (Fin mVal) (Fin lwr.n) (ZMod lwr.q) → (Fin mVal → ZMod lwr.p) → ℝ)
    (hD0 : ∀ A w, 0 ≤ D A w) (hD1 : ∀ A w, D A w ≤ 1) :
    let mTot := if usePartB then mVal else mVal + 3
    let ψMod := lwrNarrowModPMF (q := lwr.q) ψ
    let D_red := lwrSameDimRed usePartB lwr.offset x₀ D
    let Exp_LWR_Real : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin mVal) (Fin lwr.n) (ZMod lwr.q) =>
        lwrUnifEx (fun s : Fin lwr.n → ZMod lwr.q => D A (fun i => roundToZMod lwr.q lwr.p lwr.offset ((A *ᵥ s) i))))
    let Exp_LWR_Unif : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin mVal) (Fin lwr.n) (ZMod lwr.q) =>
        lwrUnifEx (fun v : Fin mVal → ZMod lwr.q => D A (fun i => roundToZMod lwr.q lwr.p lwr.offset (v i))))
    (∀ A b, 0 ≤ D_red A b ∧ D_red A b ≤ 1) ∧
    ((|lwrUnifEx (fun A : Matrix (Fin mTot) (Fin lwr.n) (ZMod lwr.q) =>
        lwrUnifEx (fun s : Fin lwr.n → ZMod lwr.q =>
          lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin mTot → ZMod lwr.q => D_red A (A *ᵥ s + e)))) -
      lwrUnifEx (fun A : Matrix (Fin mTot) (Fin lwr.n) (ZMod lwr.q) =>
        lwrUnifEx (fun b : Fin mTot → ZMod lwr.q => D_red A b))| ≤
      (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Real - Exp_LWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits (LWR.reduceLWR lwr (.sameDimension psi usePartB) prec)
        (Interval.point lweTargetBits) prec).lo : ℝ)))) := by
  intro mTot ψMod D_red Exp_LWR_Real Exp_LWR_Unif
  have hred := lwr_same_dimension_pmf_game_hybrid_reduction hn2 hm1 hfit lwr.offset ψ hψ0 hψ1 hmed D hD0 hD1
  have hReal01 : 0 ≤ Exp_LWR_Real ∧ Exp_LWR_Real ≤ 1 :=
    ⟨lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ => hD0 _ _,
     lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ => hD1 _ _⟩
  have hUnif01 : 0 ≤ Exp_LWR_Unif ∧ Exp_LWR_Unif ≤ 1 :=
    ⟨lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ => hD0 _ _,
     lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ => hD1 _ _⟩
  have hLeOne : |Exp_LWR_Real - Exp_LWR_Unif| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hReal01.1, hUnif01.2], by linarith [hReal01.2, hUnif01.1]⟩
  cases usePartB with
  | false =>
    have hx₀ := hpeak rfl
    have hθPos : (0 : ℝ) < (LWR.peakInverseMass psi eta : ℝ) := by
      exact_mod_cast peakInverseMass_pos psi eta
    obtain ⟨hDred01, hPmf⟩ := hred.1 hθPos x₀ hx₀
    refine ⟨hDred01, fun hLwe => ?_⟩
    exact reduceLWR_sameDimension_transfer_closed hp2 hpq hm hn2 hm1 hmedDist hnarrow hfit
      (abs_nonneg _) hLwe hPmf hLeOne
  | true =>
    obtain ⟨hDred01, hPmf⟩ := hred.2
    refine ⟨hDred01, fun hLwe => ?_⟩
    exact reduceLWR_sameDimension_transfer_closed hp2 hpq hm hn2 hm1 hmedDist hnarrow hfit
      (abs_nonneg _) hLwe hPmf hLeOne

/-! #### Step 5: Discrete Gaussian Truncation & `FromGaussian` (`Gaussian.lean`) -/

/-- Modular discrete Gaussian PMF `D_{ℤ, σ} mod q` on `ZMod q`. -/
def lwrDiscreteGaussianModPMF (q : ℕ) (σ : ℝ) (x : ZMod q) : ℝ :=
  (∑' z : ℤ, if (z : ZMod q) = x then Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)) else 0) /
    (∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)))

/-- Truncated discrete Gaussian PMF `D_{ℤ, σ}|_{[-η, η]}` on `Fin (2 * η + 1)`. -/
def lwrTruncatedGaussianPMF (σ : ℝ) (η : ℕ) (i : Fin (2 * η + 1)) : ℝ :=
  Real.exp (-(((i.val : ℤ) - (η : ℤ) : ℤ) : ℝ) ^ 2 / (2 * σ ^ 2)) /
    ∑ j : Fin (2 * η + 1), Real.exp (-(((j.val : ℤ) - (η : ℤ) : ℤ) : ℝ) ^ 2 / (2 * σ ^ 2))

theorem lwrDiscreteGaussianModPMF_nonneg {q : ℕ} {σ : ℝ} (hσ : 0 < σ) (x : ZMod q) :
    0 ≤ lwrDiscreteGaussianModPMF q σ x := by
  have hpart := gaussian_integer_partition_ge_sqrt_two_pi_sigma hσ
  have hZPos : 0 < ∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)) :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hpart.2.1)
  exact div_nonneg (tsum_nonneg fun z => by split_ifs <;> positivity) hZPos.le

theorem lwrDiscreteGaussianModPMF_sum_eq_one {q : ℕ} [NeZero q] {σ : ℝ} (hσ : 0 < σ) :
    ∑ x : ZMod q, lwrDiscreteGaussianModPMF q σ x = 1 := by
  have hpart := gaussian_integer_partition_ge_sqrt_two_pi_sigma hσ
  have hZPos : 0 < ∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)) :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hpart.2.1)
  have hsumX : ∀ x : ZMod q,
      Summable (fun z : ℤ => if (z : ZMod q) = x then Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)) else 0) :=
    fun x => hpart.1.of_nonneg_of_le (fun z => by split_ifs <;> positivity)
      (fun z => by split_ifs <;> [exact le_refl _; exact (Real.exp_pos _).le])
  unfold lwrDiscreteGaussianModPMF
  rw [← Finset.sum_div, ← Summable.tsum_finsetSum (fun x _ => hsumX x)]
  have hpt : (fun z : ℤ => ∑ x : ZMod q, if (z : ZMod q) = x then Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)) else 0) =
      fun z : ℤ => Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)) := by
    funext z; simp
  rw [hpt, div_self hZPos.ne']

theorem lwrTruncatedGaussianPMF_nonneg (σ : ℝ) (η : ℕ) (i : Fin (2 * η + 1)) :
    0 ≤ lwrTruncatedGaussianPMF σ η i :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem lwrTruncatedGaussianPMF_sum_eq_one (σ : ℝ) (η : ℕ) :
    ∑ i : Fin (2 * η + 1), lwrTruncatedGaussianPMF σ η i = 1 := by
  unfold lwrTruncatedGaussianPMF
  have hdenPos : 0 < ∑ j : Fin (2 * η + 1), Real.exp (-(((j.val : ℤ) - (η : ℤ) : ℤ) : ℝ) ^ 2 / (2 * σ ^ 2)) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [← Finset.sum_div, div_self hdenPos.ne']

/-- Symmetry of the truncated discrete Gaussian implies `LWRMedianZero`! -/
theorem lwrTruncatedGaussianPMF_medianZero (σ : ℝ) (η : ℕ) :
    LWRMedianZero (lwrTruncatedGaussianPMF σ η) := by
  have hsymm : ∀ i : Fin (2 * η + 1),
      lwrTruncatedGaussianPMF σ η ⟨2 * η - i.val, by omega⟩ = lwrTruncatedGaussianPMF σ η i := by
    intro i; unfold lwrTruncatedGaussianPMF
    congr 1; congr 1
    have hi : i.val ≤ 2 * η := Nat.le_of_lt_succ i.isLt
    have hcast : ((((⟨2 * η - i.val, by omega⟩ : Fin (2 * η + 1)).val : ℤ) - (η : ℤ) : ℤ) : ℝ) =
        -((((i.val : ℤ) - (η : ℤ) : ℤ) : ℝ)) := by
      have : ((2 * η - i.val : ℕ) : ℤ) = 2 * (η : ℤ) - (i.val : ℤ) := by omega
      dsimp only
      push_cast [this]; ring
    rw [hcast, neg_sq]
  have hgeEqLe :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * η + 1) => η ≤ i.val), lwrTruncatedGaussianPMF σ η i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * η + 1) => i.val ≤ η), lwrTruncatedGaussianPMF σ η i := by
    refine Finset.sum_nbij' (fun i => ⟨2 * η - i.val, by omega⟩) (fun i => ⟨2 * η - i.val, by omega⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have hge := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro i hi
      have hle := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro i _; apply Fin.ext; dsimp only; have := i.isLt; omega
    · intro i _; apply Fin.ext; dsimp only; have := i.isLt; omega
    · intro i _; exact (hsymm i).symm
  have hsumGe1 : 1 ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * η + 1) => η ≤ i.val), lwrTruncatedGaussianPMF σ η i +
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * η + 1) => i.val ≤ η), lwrTruncatedGaussianPMF σ η i := by
    rw [← lwrTruncatedGaussianPMF_sum_eq_one σ η]
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (2 * η + 1) => η ≤ i.val) (lwrTruncatedGaussianPMF σ η)).symm
    rw [hsplit]
    refine add_le_add le_rfl ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
      (fun i _ _ => lwrTruncatedGaussianPMF_nonneg σ η i)
    have hlt := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  exact ⟨by linarith, by linarith⟩

/-- Peak mass at `0` for `lwrTruncatedGaussianPMF`: `1 / (2η + 1) ≤ lwrNarrowModPMF (trunc σ η) 0`. -/
theorem lwrTruncatedGaussianPMF_mass_zero_ge {q : ℕ} (σ : ℝ) (η : ℕ) :
    1 / ((2 * η + 1 : ℕ) : ℝ) ≤ lwrNarrowModPMF (q := q) (lwrTruncatedGaussianPMF σ η) 0 := by
  have hpeak : ∀ i : Fin (2 * η + 1),
      lwrTruncatedGaussianPMF σ η i ≤ lwrTruncatedGaussianPMF σ η ⟨η, by omega⟩ := by
    intro i; unfold lwrTruncatedGaussianPMF
    have hdenPos : 0 < ∑ j : Fin (2 * η + 1), Real.exp (-(((j.val : ℤ) - (η : ℤ) : ℤ) : ℝ) ^ 2 / (2 * σ ^ 2)) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hdenPos.le
    have h0 : (-(((((⟨η, by omega⟩ : Fin (2 * η + 1)).val : ℤ) - (η : ℤ) : ℤ) : ℝ) ^ 2) / (2 * σ ^ 2)) = 0 := by simp
    rw [h0, neg_div]
    have hnn : 0 ≤ (((i.val : ℤ) - (η : ℤ) : ℤ) : ℝ) ^ 2 / (2 * σ ^ 2) := by positivity
    linarith
  have hge : 1 / ((2 * η + 1 : ℕ) : ℝ) ≤ lwrTruncatedGaussianPMF σ η ⟨η, by omega⟩ := by
    have h1 := lwrTruncatedGaussianPMF_sum_eq_one σ η
    have hle : ∑ i : Fin (2 * η + 1), lwrTruncatedGaussianPMF σ η i ≤
        ((2 * η + 1 : ℕ) : ℝ) * lwrTruncatedGaussianPMF σ η ⟨η, by omega⟩ := by
      calc ∑ i : Fin (2 * η + 1), lwrTruncatedGaussianPMF σ η i
          ≤ ∑ _i : Fin (2 * η + 1), lwrTruncatedGaussianPMF σ η ⟨η, by omega⟩ :=
            Finset.sum_le_sum fun i _ => hpeak i
        _ = ((2 * η + 1 : ℕ) : ℝ) * lwrTruncatedGaussianPMF σ η ⟨η, by omega⟩ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h1] at hle
    have hpos : (0 : ℝ) < ((2 * η + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀' hpos]; exact hle
  refine le_trans hge ?_
  unfold lwrNarrowModPMF
  refine Finset.single_le_sum (fun i _ => lwrTruncatedGaussianPMF_nonneg σ η i) ?_
  rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by simp⟩

/-- **Exact `mTot`-Sample Discrete Gaussian Truncation TV Bound (`lwr_discrete_gaussian_iid_tv_bound`)**:
For any `q > 0`, `σ > 0`, `η : ℕ`, `mTot : ℕ`, and ANY `[0, 1]`-valued function
`F : (Fin mTot → ZMod q) → ℝ`:
`|𝔼_{e ← D_{ℤ,σ}^mTot mod q}[F e] - 𝔼_{e ← (D_{ℤ,σ}|_{[-η,η]})^mTot mod q}[F e]| ≤ 2 · mTot · exp(-(η + 1)² / (2 σ²))`! -/
theorem lwr_discrete_gaussian_iid_tv_bound {q mTot : ℕ} [NeZero q] {σ : ℝ} (hσ : 0 < σ) (η : ℕ)
    (F : (Fin mTot → ZMod q) → ℝ) (hF0 : ∀ e, 0 ≤ F e) (hF1 : ∀ e, F e ≤ 1) :
    |lwrPmfEx (lwrIidPMF (lwrDiscreteGaussianModPMF q σ)) F -
     lwrPmfEx (lwrIidPMF (lwrNarrowModPMF (q := q) (lwrTruncatedGaussianPMF σ η))) F| ≤
      ((2 * mTot : ℕ) : ℝ) * Real.exp (-(((η + 1 : ℕ) : ℝ) ^ 2 / (2 * σ ^ 2))) := by
  let g (z : ℤ) : ℝ := Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2))
  have hgPos : ∀ z : ℤ, 0 < g z := fun _ => Real.exp_pos _
  have hpart := gaussian_integer_partition_ge_sqrt_two_pi_sigma hσ
  have hgSum : Summable g := hpart.1
  set Zfull : ℝ := ∑' z : ℤ, g z
  have hZfullPos : 0 < Zfull := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hpart.2.1)
  set Zin : ℝ := ∑ j : Fin (2 * η + 1), g ((j.val : ℤ) - (η : ℤ))
  have hZinPos : 0 < Zin := Finset.sum_pos (fun j _ => hgPos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let inBox (z : ℤ) : Prop := -(η : ℤ) ≤ z ∧ z ≤ (η : ℤ)
  have hZinEq : Zin = ∑' z : ℤ, if inBox z then g z else 0 := by
    let boxFinset : Finset ℤ := Finset.Icc (-(η : ℤ)) (η : ℤ)
    have htsum : (∑' z : ℤ, if inBox z then g z else 0) = ∑ z ∈ boxFinset, g z := by
      rw [tsum_eq_sum (s := boxFinset)]
      · exact Finset.sum_congr rfl fun z hz => ite_eq_left (Finset.mem_Icc.mp hz)
      · intro z hz; exact ite_eq_right (fun h => hz (Finset.mem_Icc.mpr h))
    rw [htsum]
    refine Finset.sum_nbij' (fun j : Fin (2 * η + 1) => (j.val : ℤ) - (η : ℤ))
      (fun z : ℤ => if hz : inBox z then ⟨(z + (η : ℤ)).toNat, by obtain ⟨h1, h2⟩ := hz; omega⟩ else ⟨0, by omega⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro j _; rw [Finset.mem_Icc]; have := j.isLt; omega
    · intro _ _; exact Finset.mem_univ _
    · intro j _
      have hin : inBox ((j.val : ℤ) - (η : ℤ)) := by have := j.isLt; constructor <;> omega
      rw [dite_eq_left hin]; apply Fin.ext; dsimp only; omega
    · intro z hz
      have hin : inBox z := Finset.mem_Icc.mp hz
      rw [dite_eq_left hin]; dsimp only; omega
    · intro _ _; rfl
  -- Step 1: Prove the Gaussian tail bound `Ztail / Zfull ≤ 2 * exp(-(η + 1)² / (2 σ²))`!
  have hiteNn : ∀ (P : Prop) [Decidable P] {a : ℝ}, 0 ≤ a → 0 ≤ (if P then a else 0) :=
    fun _ _ _ ha => by split_ifs <;> linarith
  have hiteLe : ∀ (P : Prop) [Decidable P] {a b : ℝ}, 0 ≤ b → a ≤ b → (if P then a else 0) ≤ b :=
    fun _ _ _ _ hb hab => by split_ifs <;> linarith
  set Ztail : ℝ := ∑' z : ℤ, if ¬ inBox z then g z else 0
  have hSumIn : Summable (fun z : ℤ => if inBox z then g z else 0) :=
    hgSum.of_nonneg_of_le (fun z => hiteNn _ (hgPos z).le) (fun z => hiteLe _ (hgPos z).le le_rfl)
  have hSumTail : Summable (fun z : ℤ => if ¬ inBox z then g z else 0) :=
    hgSum.of_nonneg_of_le (fun z => hiteNn _ (hgPos z).le) (fun z => hiteLe _ (hgPos z).le le_rfl)
  have hZsplit : Zfull = Zin + Ztail := by
    rw [hZinEq]
    dsimp only [Zfull, Ztail]
    rw [← hSumIn.tsum_add hSumTail]
    congr 1; funext z; by_cases h : inBox z <;> simp [h]
  have hTailLe : Ztail / Zfull ≤ 2 * Real.exp (-(((η + 1 : ℕ) : ℝ) ^ 2 / (2 * σ ^ 2))) := by
    have hNatSum : Summable (fun k : ℕ => g (k : ℤ)) :=
      hgSum.comp_injective Int.ofNat_injective
    have hShiftSum : Summable (fun k : ℕ => g (((η + 1 : ℕ) : ℤ) + (k : ℤ))) :=
      hNatSum.comp_injective (add_right_injective (η + 1))
    have hPosTail : ∑' k : ℕ, g (((η + 1 : ℕ) : ℤ) + (k : ℤ)) ≤
        Real.exp (-(((η + 1 : ℕ) : ℝ) ^ 2 / (2 * σ ^ 2))) * ∑' k : ℕ, g (k : ℤ) := by
      rw [← tsum_mul_left]
      refine hShiftSum.tsum_le_tsum (fun k => ?_) (hNatSum.mul_left _)
      dsimp only [g]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : (((η + 1 : ℕ) : ℝ) ^ 2 + (k : ℝ) ^ 2) ≤ ((((η + 1 : ℕ) : ℤ) + (k : ℤ) : ℤ) : ℝ) ^ 2 := by
        push_cast
        have hcross : (0 : ℝ) ≤ 2 * ((η : ℝ) + 1) * (k : ℝ) := by positivity
        nlinarith
      have h2s : (0 : ℝ) < 2 * σ ^ 2 := by positivity
      have hdiv := div_le_div_of_nonneg_right hsq h2s.le
      rw [neg_div, neg_div, Int.cast_natCast]
      linarith [add_div (((η + 1 : ℕ) : ℝ) ^ 2) ((k : ℝ) ^ 2) (2 * σ ^ 2)]
    have hNatLeZfull : ∑' k : ℕ, g (k : ℤ) ≤ Zfull := by
      have hcast : ∑' k : ℕ, g (k : ℤ) = ∑' z : ℤ, if (0 : ℤ) ≤ z then g z else 0 := by
        have hinj : Function.Injective (fun k : ℕ => (k : ℤ)) := Int.ofNat_injective
        have h1 : (∑' k : ℕ, g (k : ℤ)) = ∑' k : ℕ, if (0 : ℤ) ≤ (k : ℤ) then g (k : ℤ) else 0 :=
          tsum_congr fun k => (ite_eq_left (Int.natCast_nonneg k)).symm
        rw [h1]
        exact hinj.tsum_eq (f := fun z : ℤ => if (0 : ℤ) ≤ z then g z else 0) fun z hz => by
          have hge : (0 : ℤ) ≤ z := by by_contra hlt; exact hz (ite_eq_right hlt)
          exact ⟨z.toNat, Int.toNat_of_nonneg hge⟩
      rw [hcast]
      exact (hgSum.of_nonneg_of_le (fun z => hiteNn _ (hgPos z).le)
        (fun z => hiteLe _ (hgPos z).le le_rfl)).tsum_le_tsum
        (fun z => hiteLe _ (hgPos z).le le_rfl) hgSum
    have hZtailEq : Ztail = 2 * ∑' k : ℕ, g (((η + 1 : ℕ) : ℤ) + (k : ℤ)) := by
      have hsplit2 : (fun z : ℤ => if ¬ inBox z then g z else 0) =
          fun z : ℤ => (if (η : ℤ) + 1 ≤ z then g z else 0) + (if z ≤ -((η : ℤ) + 1) then g z else 0) := by
        funext z
        by_cases h1 : (η : ℤ) + 1 ≤ z
        · have h2 : ¬ z ≤ -((η : ℤ) + 1) := by omega
          have h3 : ¬ inBox z := fun h => by obtain ⟨_, hb⟩ := h; omega
          rw [ite_eq_left h3, ite_eq_left h1, ite_eq_right h2, add_zero]
        · by_cases h2 : z ≤ -((η : ℤ) + 1)
          · have h3 : ¬ inBox z := fun h => by obtain ⟨ha, _⟩ := h; omega
            rw [ite_eq_left h3, ite_eq_right h1, ite_eq_left h2, zero_add]
          · have h3 : inBox z := ⟨by omega, by omega⟩
            rw [ite_eq_right (not_not.mpr h3), ite_eq_right h1, ite_eq_right h2, add_zero]
      have hS1 : Summable (fun z : ℤ => if (η : ℤ) + 1 ≤ z then g z else 0) :=
        hgSum.of_nonneg_of_le (fun z => hiteNn _ (hgPos z).le) (fun z => hiteLe _ (hgPos z).le le_rfl)
      have hS2 : Summable (fun z : ℤ => if z ≤ -((η : ℤ) + 1) then g z else 0) :=
        hgSum.of_nonneg_of_le (fun z => hiteNn _ (hgPos z).le) (fun z => hiteLe _ (hgPos z).le le_rfl)
      dsimp only [Ztail]
      rw [hsplit2, hS1.tsum_add hS2]
      have hP : (∑' z : ℤ, if (η : ℤ) + 1 ≤ z then g z else 0) =
          ∑' k : ℕ, g (((η + 1 : ℕ) : ℤ) + (k : ℤ)) := by
        have hinj : Function.Injective (fun k : ℕ => ((η + 1 : ℕ) : ℤ) + (k : ℤ)) :=
          fun a b h => Int.ofNat.inj (add_left_cancel h)
        have h1 : (∑' k : ℕ, g (((η + 1 : ℕ) : ℤ) + (k : ℤ))) =
            ∑' k : ℕ, if (η : ℤ) + 1 ≤ ((η + 1 : ℕ) : ℤ) + (k : ℤ) then g (((η + 1 : ℕ) : ℤ) + (k : ℤ)) else 0 :=
          tsum_congr fun k => (ite_eq_left (by omega)).symm
        rw [h1]
        exact (hinj.tsum_eq (f := fun z : ℤ => if (η : ℤ) + 1 ≤ z then g z else 0) fun z hz => by
          have hge : (η : ℤ) + 1 ≤ z := by by_contra hlt; exact hz (ite_eq_right hlt)
          exact ⟨(z - ((η + 1 : ℕ) : ℤ)).toNat, by dsimp only; omega⟩).symm
      have hN : (∑' z : ℤ, if z ≤ -((η : ℤ) + 1) then g z else 0) =
          ∑' k : ℕ, g (((η + 1 : ℕ) : ℤ) + (k : ℤ)) := by
        have hinj : Function.Injective (fun k : ℕ => -(((η + 1 : ℕ) : ℤ) + (k : ℤ))) :=
          fun a b h => Int.ofNat.inj (add_left_cancel (neg_inj.mp h))
        have h1 : (∑' k : ℕ, g (((η + 1 : ℕ) : ℤ) + (k : ℤ))) =
            ∑' k : ℕ, if -(((η + 1 : ℕ) : ℤ) + (k : ℤ)) ≤ -((η : ℤ) + 1)
              then g (-(((η + 1 : ℕ) : ℤ) + (k : ℤ))) else 0 :=
          tsum_congr fun k => by
            rw [ite_eq_left (by omega)]
            dsimp only [g]; rw [Int.cast_neg, neg_sq]
        rw [h1]
        exact (hinj.tsum_eq (f := fun z : ℤ => if z ≤ -((η : ℤ) + 1) then g z else 0) fun z hz => by
          have hle : z ≤ -((η : ℤ) + 1) := by by_contra hlt; exact hz (ite_eq_right hlt)
          exact ⟨(-z - ((η + 1 : ℕ) : ℤ)).toNat, by dsimp only; omega⟩).symm
      rw [hP, hN]; ring
    rw [hZtailEq, div_le_iff₀ hZfullPos]
    have hmul := mul_le_mul_of_nonneg_left hNatLeZfull
      (Real.exp_pos (-(((η + 1 : ℕ) : ℝ) ^ 2 / (2 * σ ^ 2)))).le
    linarith
  -- Step 2: 1-coordinate TV bound `|𝔼_{full}[f] - 𝔼_{trunc}[f]| ≤ Ztail / Zfull` for every `f ∈ [0, 1]`!
  let pFull := lwrDiscreteGaussianModPMF q σ
  let pTrunc := lwrNarrowModPMF (q := q) (lwrTruncatedGaussianPMF σ η)
  have hpFull0 : ∀ x, 0 ≤ pFull x := lwrDiscreteGaussianModPMF_nonneg hσ
  have hpFull1 : ∑ x : ZMod q, pFull x = 1 := lwrDiscreteGaussianModPMF_sum_eq_one hσ
  have hpTrunc0 : ∀ x, 0 ≤ pTrunc x := lwrNarrowModPMF_nonneg (lwrTruncatedGaussianPMF_nonneg σ η)
  have hpTrunc1 : ∑ x : ZMod q, pTrunc x = 1 := lwrNarrowModPMF_sum_eq_one (lwrTruncatedGaussianPMF_sum_eq_one σ η)
  have h1coord : ∀ f : ZMod q → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      |lwrPmfEx pFull f - lwrPmfEx pTrunc f| ≤ Ztail / Zfull := by
    intro f hf01
    have hFullEq : lwrPmfEx pFull f = (∑' z : ℤ, g z * f (z : ZMod q)) / Zfull := by
      unfold lwrPmfEx pFull lwrDiscreteGaussianModPMF
      have hsumX : ∀ x : ZMod q,
          Summable (fun z : ℤ => (if (z : ZMod q) = x then g z else 0) * f x) := fun x =>
        (hgSum.of_nonneg_of_le (fun z => by split_ifs <;> positivity)
          (fun z => by split_ifs <;> [exact le_refl _; exact (hgPos z).le])).mul_right (f x)
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← tsum_mul_right]
      rw [← Summable.tsum_finsetSum (fun x _ => hsumX x)]
      congr 1
      refine tsum_congr fun z => ?_
      rw [Finset.sum_eq_single (z : ZMod q)]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hTruncEq : lwrPmfEx pTrunc f = (∑' z : ℤ, if inBox z then g z * f (z : ZMod q) else 0) / Zin := by
      dsimp only [pTrunc]
      rw [lwrPmfEx_narrowMod]
      unfold lwrTruncatedGaussianPMF
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1
      let boxFinset : Finset ℤ := Finset.Icc (-(η : ℤ)) (η : ℤ)
      have htsum : (∑' z : ℤ, if inBox z then g z * f (z : ZMod q) else 0) =
          ∑ z ∈ boxFinset, g z * f (z : ZMod q) := by
        rw [tsum_eq_sum (s := boxFinset)]
        · exact Finset.sum_congr rfl fun z hz => ite_eq_left (Finset.mem_Icc.mp hz)
        · intro z hz; exact ite_eq_right (fun h => hz (Finset.mem_Icc.mpr h))
      rw [htsum]
      refine Finset.sum_nbij' (fun j : Fin (2 * η + 1) => (j.val : ℤ) - (η : ℤ))
        (fun z : ℤ => if hz : inBox z then ⟨(z + (η : ℤ)).toNat, by obtain ⟨h1, h2⟩ := hz; omega⟩ else ⟨0, by omega⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro j _; rw [Finset.mem_Icc]; have := j.isLt; omega
      · intro _ _; exact Finset.mem_univ _
      · intro j _
        have hin : inBox ((j.val : ℤ) - (η : ℤ)) := by have := j.isLt; constructor <;> omega
        rw [dite_eq_left hin]; apply Fin.ext; dsimp only; omega
      · intro z hz
        have hin : inBox z := Finset.mem_Icc.mp hz
        rw [dite_eq_left hin]; dsimp only; omega
      · intro _ _; rfl
    set I : ℝ := ∑' z : ℤ, if inBox z then g z * f (z : ZMod q) else 0
    set T : ℝ := ∑' z : ℤ, if ¬ inBox z then g z * f (z : ZMod q) else 0
    have hSI : Summable (fun z : ℤ => if inBox z then g z * f (z : ZMod q) else 0) :=
      hgSum.of_nonneg_of_le (fun z => hiteNn _ (mul_nonneg (hgPos z).le (hf01 _).1))
        (fun z => hiteLe _ (hgPos z).le (mul_le_of_le_one_right (hgPos z).le (hf01 _).2))
    have hST : Summable (fun z : ℤ => if ¬ inBox z then g z * f (z : ZMod q) else 0) :=
      hgSum.of_nonneg_of_le (fun z => hiteNn _ (mul_nonneg (hgPos z).le (hf01 _).1))
        (fun z => hiteLe _ (hgPos z).le (mul_le_of_le_one_right (hgPos z).le (hf01 _).2))
    have hIT : ∑' z : ℤ, g z * f (z : ZMod q) = I + T := by
      dsimp only [I, T]; rw [← hSI.tsum_add hST]
      exact tsum_congr fun z => by by_cases h : inBox z <;> simp [h]
    have hI0 : 0 ≤ I := tsum_nonneg fun z => by
      by_cases hz : inBox z
      · rw [ite_eq_left hz]; exact mul_nonneg (hgPos z).le (hf01 _).1
      · rw [ite_eq_right hz]
    have hI1 : I ≤ Zin := by
      rw [hZinEq]
      exact hSI.tsum_le_tsum (fun z => by
        by_cases hz : inBox z
        · rw [ite_eq_left hz, ite_eq_left hz]; exact mul_le_of_le_one_right (hgPos z).le (hf01 _).2
        · rw [ite_eq_right hz, ite_eq_right hz]) hSumIn
    have hT0 : 0 ≤ T := tsum_nonneg fun z => by
      by_cases hz : ¬ inBox z
      · rw [ite_eq_left hz]; exact mul_nonneg (hgPos z).le (hf01 _).1
      · rw [ite_eq_right hz]
    have hT1 : T ≤ Ztail :=
      hST.tsum_le_tsum (fun z => by
        by_cases hz : ¬ inBox z
        · rw [ite_eq_left hz, ite_eq_left hz]; exact mul_le_of_le_one_right (hgPos z).le (hf01 _).2
        · rw [ite_eq_right hz, ite_eq_right hz]) hSumTail
    have hdiff : lwrPmfEx pFull f - lwrPmfEx pTrunc f =
        T / Zfull - (I / Zin) * (Ztail / Zfull) := by
      rw [hFullEq, hTruncEq, hIT, hZsplit]
      field_simp [hZinPos.ne', (show Zin + Ztail ≠ 0 from hZsplit ▸ hZfullPos.ne')]
      ring
    rw [hdiff]
    have h1 : 0 ≤ T / Zfull := div_nonneg hT0 hZfullPos.le
    have h2 : T / Zfull ≤ Ztail / Zfull := div_le_div_of_nonneg_right hT1 hZfullPos.le
    have h3 : 0 ≤ (I / Zin) * (Ztail / Zfull) :=
      mul_nonneg (div_nonneg hI0 hZinPos.le) (div_nonneg (le_trans hT0 hT1) hZfullPos.le)
    have h4 : (I / Zin) * (Ztail / Zfull) ≤ Ztail / Zfull :=
      mul_le_of_le_one_left (div_nonneg (le_trans hT0 hT1) hZfullPos.le) ((div_le_one hZinPos).mpr hI1)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Step 3: `mTot`-sample i.i.d. telescoping union bound!
  have hIidBound : ∀ (r : ℕ) (G : (Fin r → ZMod q) → ℝ),
      (∀ v, 0 ≤ G v ∧ G v ≤ 1) →
      |lwrPmfEx (lwrIidPMF pFull) G - lwrPmfEx (lwrIidPMF pTrunc) G| ≤ (r : ℝ) * (Ztail / Zfull) := by
    intro r
    induction r with
    | zero =>
      intro G _
      unfold lwrPmfEx lwrIidPMF
      simp [Finset.univ_unique]
    | succ r ih =>
      intro G hG01
      have hpiF : lwrIidPMF (ι := Fin (r + 1)) pFull = lwrPiPMF (fun _ => pFull) := rfl
      have hpiT : lwrIidPMF (ι := Fin (r + 1)) pTrunc = lwrPiPMF (fun _ => pTrunc) := rfl
      rw [hpiF, hpiT, lwrPmfEx_pi_cons, lwrPmfEx_pi_cons]
      have htailF : lwrPiPMF (Fin.tail (fun _ : Fin (r + 1) => pFull)) = lwrIidPMF pFull := rfl
      have htailT : lwrPiPMF (Fin.tail (fun _ : Fin (r + 1) => pTrunc)) = lwrIidPMF pTrunc := rfl
      rw [htailF, htailT]
      let gTail (a : ZMod q) : ℝ := lwrPmfEx (lwrIidPMF pFull) (fun v : Fin r → ZMod q => G (Fin.cons a v))
      have hgTail01 : ∀ a, 0 ≤ gTail a ∧ gTail a ≤ 1 := fun a =>
        ⟨Finset.sum_nonneg fun v _ => mul_nonneg (lwrIidPMF_nonneg hpFull0 v) (hG01 _).1,
         by calc gTail a ≤ ∑ v : Fin r → ZMod q, lwrIidPMF pFull v * 1 :=
                  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hG01 _).2 (lwrIidPMF_nonneg hpFull0 v)
              _ = 1 := by simp_rw [mul_one]; exact lwrIidPMF_sum_eq_one hpFull1⟩
      have hstep1 : |lwrPmfEx pFull gTail - lwrPmfEx pTrunc gTail| ≤ Ztail / Zfull :=
        h1coord gTail hgTail01
      have hstep2 : |lwrPmfEx pTrunc gTail -
          lwrPmfEx pTrunc (fun a => lwrPmfEx (lwrIidPMF pTrunc) (fun v => G (Fin.cons a v)))| ≤
          (r : ℝ) * (Ztail / Zfull) := by
        unfold lwrPmfEx
        rw [← Finset.sum_sub_distrib]
        calc |∑ a : ZMod q, (pTrunc a * gTail a -
                pTrunc a * lwrPmfEx (lwrIidPMF pTrunc) (fun v => G (Fin.cons a v)))|
            ≤ ∑ a : ZMod q, |pTrunc a * gTail a -
                pTrunc a * lwrPmfEx (lwrIidPMF pTrunc) (fun v => G (Fin.cons a v))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ a : ZMod q, pTrunc a * |gTail a -
                lwrPmfEx (lwrIidPMF pTrunc) (fun v => G (Fin.cons a v))| := by
              refine Finset.sum_congr rfl fun a _ => by
                rw [← mul_sub, abs_mul, abs_of_nonneg (hpTrunc0 a)]
          _ ≤ ∑ a : ZMod q, pTrunc a * ((r : ℝ) * (Ztail / Zfull)) :=
              Finset.sum_le_sum fun a _ =>
                mul_le_mul_of_nonneg_left (ih (fun v => G (Fin.cons a v)) fun v => hG01 _) (hpTrunc0 a)
          _ = (r : ℝ) * (Ztail / Zfull) := by rw [← Finset.sum_mul, hpTrunc1, one_mul]
      have htri := abs_sub_le (lwrPmfEx pFull gTail) (lwrPmfEx pTrunc gTail)
        (lwrPmfEx pTrunc (fun a => lwrPmfEx (lwrIidPMF pTrunc) (fun v => G (Fin.cons a v))))
      push_cast; linarith
  calc |lwrPmfEx (lwrIidPMF pFull) F - lwrPmfEx (lwrIidPMF pTrunc) F|
      ≤ (mTot : ℝ) * (Ztail / Zfull) := hIidBound mTot F (fun e => ⟨hF0 e, hF1 e⟩)
    _ ≤ (mTot : ℝ) * (2 * Real.exp (-(((η + 1 : ℕ) : ℝ) ^ 2 / (2 * σ ^ 2)))) :=
        mul_le_mul_of_nonneg_left hTailLe (Nat.cast_nonneg mTot)
    _ = ((2 * mTot : ℕ) : ℝ) * Real.exp (-(((η + 1 : ℕ) : ℝ) ^ 2 / (2 * σ ^ 2))) := by
        push_cast; ring

/-- **Complete Assumption-Free Finite-PMF Theorem 6.2 `FromGaussian` Security Transfer
(`reduceLWR_sameDimension_gaussian_pmf_transfer_closed`)**:
Composes `lwr_same_dimension_pmf_game_hybrid_reduction`, `lwr_discrete_gaussian_iid_tv_bound`,
`lwrTruncatedGaussianPMF_medianZero`, `lwrTruncatedGaussianPMF_mass_zero_ge`, and
`reduceLWR_sameDimension_gaussian_transfer_closed` — eliminating `hThm62G`, `hLeOne`, existential
`∃ D_red` (exposing the explicit black-box reduction `D_red := lwrSameDimRed usePartB lwr.offset 0 D`),
AND all external peak-mass / truncation hypotheses for BOTH Part (a) (`usePartB = false`) and
Part (b) (`usePartB = true`)! -/
theorem reduceLWR_sameDimension_gaussian_pmf_transfer_closed
    {lwr : LWRParams} {psi : NoiseDist} {usePartB : Bool} {mVal prec : ℕ} {lweTargetBits : ℚ}
    [NeZero lwr.q] [NeZero lwr.p]
    (hp2 : 2 ≤ lwr.p) (hpq : lwr.p ≤ lwr.q)
    (hm : lwr.m = some mVal) (hn2 : 2 ≤ lwr.n) (hm1 : 1 ≤ mVal)
    (hmedDist : LWR.isMedianZeroNoiseDist psi = true)
    (hgauss : LWR.narrowBound psi = none)
    (heta1 : 1 ≤ lwr.q / (2 * mVal * lwr.p))
    (hvar : 0 ≤ (psi.varianceInterval mVal prec).lo)
    (hsig2Pos : (0 : ℚ) < (Interval.mulRound (psi.stddevInterval mVal prec)
      (psi.stddevInterval mVal prec) prec).lo)
    (D : Matrix (Fin mVal) (Fin lwr.n) (ZMod lwr.q) → (Fin mVal → ZMod lwr.p) → ℝ)
    (hD0 : ∀ A w, 0 ≤ D A w) (hD1 : ∀ A w, D A w ≤ 1) :
    let mTot := if usePartB then mVal else mVal + 3
    let σ := psi.stddevReal mVal
    let gaussMod := lwrDiscreteGaussianModPMF lwr.q σ
    let D_red := lwrSameDimRed usePartB lwr.offset 0 D
    let Exp_LWR_Real : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin mVal) (Fin lwr.n) (ZMod lwr.q) =>
        lwrUnifEx (fun s : Fin lwr.n → ZMod lwr.q => D A (fun i => roundToZMod lwr.q lwr.p lwr.offset ((A *ᵥ s) i))))
    let Exp_LWR_Unif : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin mVal) (Fin lwr.n) (ZMod lwr.q) =>
        lwrUnifEx (fun v : Fin mVal → ZMod lwr.q => D A (fun i => roundToZMod lwr.q lwr.p lwr.offset (v i))))
    (∀ A b, 0 ≤ D_red A b ∧ D_red A b ≤ 1) ∧
    ((|lwrUnifEx (fun A : Matrix (Fin mTot) (Fin lwr.n) (ZMod lwr.q) =>
        lwrUnifEx (fun s : Fin lwr.n → ZMod lwr.q =>
          lwrPmfEx (lwrIidPMF gaussMod) (fun e : Fin mTot → ZMod lwr.q => D_red A (A *ᵥ s + e)))) -
      lwrUnifEx (fun A : Matrix (Fin mTot) (Fin lwr.n) (ZMod lwr.q) =>
        lwrUnifEx (fun b : Fin mTot → ZMod lwr.q => D_red A b))| ≤
      (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Real - Exp_LWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits (LWR.reduceLWR lwr (.sameDimension psi usePartB) prec)
        (Interval.point lweTargetBits) prec).lo : ℝ)))) := by
  intro mTot σ gaussMod D_red Exp_LWR_Real Exp_LWR_Unif
  set maxEta := lwr.q / (2 * mVal * lwr.p)
  have hfit : 2 * mVal * maxEta * lwr.p ≤ lwr.q := by
    have hmulEq : 2 * mVal * maxEta * lwr.p = maxEta * (2 * mVal * lwr.p) := by ring
    rw [hmulEq]
    exact Nat.div_mul_le_self lwr.q (2 * mVal * lwr.p)
  have hσPos : 0 < σ := by
    have hsigC := stddevInterval_contains psi mVal prec hvar
    have hsig2C : (Interval.mulRound (psi.stddevInterval mVal prec)
        (psi.stddevInterval mVal prec) prec).Contains (σ ^ 2) := by
      simpa [sq] using hsigC.mulRound hsigC prec
    have hsig2PosR : 0 < σ ^ 2 := lt_of_lt_of_le (by exact_mod_cast hsig2Pos) hsig2C.1
    have hσNn : 0 ≤ σ := Real.sqrt_nonneg _
    nlinarith [sq_nonneg σ]
  let ψ := lwrTruncatedGaussianPMF σ maxEta
  have hred := lwr_same_dimension_pmf_game_hybrid_reduction hn2 hm1 hfit lwr.offset ψ
    (lwrTruncatedGaussianPMF_nonneg σ maxEta) (lwrTruncatedGaussianPMF_sum_eq_one σ maxEta)
    (lwrTruncatedGaussianPMF_medianZero σ maxEta) D hD0 hD1
  have hReal01 : 0 ≤ Exp_LWR_Real ∧ Exp_LWR_Real ≤ 1 :=
    ⟨lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ => hD0 _ _,
     lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ => hD1 _ _⟩
  have hUnif01 : 0 ≤ Exp_LWR_Unif ∧ Exp_LWR_Unif ≤ 1 :=
    ⟨lwrUnifEx_nonneg fun _ => lwrUnifEx_nonneg fun _ => hD0 _ _,
     lwrUnifEx_le_const fun _ => lwrUnifEx_le_const fun _ => hD1 _ _⟩
  have hLeOne : |Exp_LWR_Real - Exp_LWR_Unif| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hReal01.1, hUnif01.2], by linarith [hReal01.2, hUnif01.1]⟩
  have hTvShift : ∀ {r : ℕ} (D_r : Matrix (Fin r) (Fin lwr.n) (ZMod lwr.q) → (Fin r → ZMod lwr.q) → ℝ),
      (∀ A b, 0 ≤ D_r A b ∧ D_r A b ≤ 1) →
      |lwrUnifEx (fun A : Matrix (Fin r) (Fin lwr.n) (ZMod lwr.q) =>
          lwrUnifEx (fun s : Fin lwr.n → ZMod lwr.q =>
            lwrPmfEx (lwrIidPMF (lwrNarrowModPMF (q := lwr.q) ψ)) (fun e => D_r A (A *ᵥ s + e)))) -
       lwrUnifEx (fun A : Matrix (Fin r) (Fin lwr.n) (ZMod lwr.q) =>
          lwrUnifEx (fun b : Fin r → ZMod lwr.q => D_r A b))| ≤
      |lwrUnifEx (fun A : Matrix (Fin r) (Fin lwr.n) (ZMod lwr.q) =>
          lwrUnifEx (fun s : Fin lwr.n → ZMod lwr.q =>
            lwrPmfEx (lwrIidPMF gaussMod) (fun e => D_r A (A *ᵥ s + e)))) -
       lwrUnifEx (fun A : Matrix (Fin r) (Fin lwr.n) (ZMod lwr.q) =>
          lwrUnifEx (fun b : Fin r → ZMod lwr.q => D_r A b))| +
      ((2 * r : ℕ) : ℝ) * Real.exp (-(((maxEta + 1 : ℕ) : ℝ) ^ 2 / (2 * σ ^ 2))) := by
    intro r D_r hDr01
    have htv : |lwrUnifEx (fun A : Matrix (Fin r) (Fin lwr.n) (ZMod lwr.q) =>
          lwrUnifEx (fun s : Fin lwr.n → ZMod lwr.q =>
            lwrPmfEx (lwrIidPMF gaussMod) (fun e => D_r A (A *ᵥ s + e)))) -
        lwrUnifEx (fun A : Matrix (Fin r) (Fin lwr.n) (ZMod lwr.q) =>
          lwrUnifEx (fun s : Fin lwr.n → ZMod lwr.q =>
            lwrPmfEx (lwrIidPMF (lwrNarrowModPMF (q := lwr.q) ψ)) (fun e => D_r A (A *ᵥ s + e))))| ≤
        ((2 * r : ℕ) : ℝ) * Real.exp (-(((maxEta + 1 : ℕ) : ℝ) ^ 2 / (2 * σ ^ 2))) := by
      rw [← lwrUnifEx_sub]
      have habs1 : |lwrUnifEx (fun A : Matrix (Fin r) (Fin lwr.n) (ZMod lwr.q) =>
            lwrUnifEx (fun s : Fin lwr.n → ZMod lwr.q => lwrPmfEx (lwrIidPMF gaussMod) (fun e => D_r A (A *ᵥ s + e))) -
            lwrUnifEx (fun s : Fin lwr.n → ZMod lwr.q =>
              lwrPmfEx (lwrIidPMF (lwrNarrowModPMF (q := lwr.q) ψ)) (fun e => D_r A (A *ᵥ s + e))))| ≤
          lwrUnifEx (fun A : Matrix (Fin r) (Fin lwr.n) (ZMod lwr.q) =>
            |lwrUnifEx (fun s : Fin lwr.n → ZMod lwr.q => lwrPmfEx (lwrIidPMF gaussMod) (fun e => D_r A (A *ᵥ s + e))) -
             lwrUnifEx (fun s : Fin lwr.n → ZMod lwr.q =>
               lwrPmfEx (lwrIidPMF (lwrNarrowModPMF (q := lwr.q) ψ)) (fun e => D_r A (A *ᵥ s + e)))|) := by
        unfold lwrUnifEx
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      refine le_trans habs1 (lwrUnifEx_le_const fun A => ?_)
      rw [← lwrUnifEx_sub]
      have habs2 : |lwrUnifEx (fun s : Fin lwr.n → ZMod lwr.q =>
            lwrPmfEx (lwrIidPMF gaussMod) (fun e => D_r A (A *ᵥ s + e)) -
            lwrPmfEx (lwrIidPMF (lwrNarrowModPMF (q := lwr.q) ψ)) (fun e => D_r A (A *ᵥ s + e)))| ≤
          lwrUnifEx (fun s : Fin lwr.n → ZMod lwr.q =>
            |lwrPmfEx (lwrIidPMF gaussMod) (fun e => D_r A (A *ᵥ s + e)) -
             lwrPmfEx (lwrIidPMF (lwrNarrowModPMF (q := lwr.q) ψ)) (fun e => D_r A (A *ᵥ s + e))|) := by
        unfold lwrUnifEx
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      exact le_trans habs2 (lwrUnifEx_le_const fun s =>
        lwr_discrete_gaussian_iid_tv_bound hσPos maxEta (fun e => D_r A (A *ᵥ s + e))
          (fun e => (hDr01 A _).1) (fun e => (hDr01 A _).2))
    rw [abs_sub_comm] at htv
    have htri := abs_sub_le
      (lwrUnifEx (fun A : Matrix (Fin r) (Fin lwr.n) (ZMod lwr.q) =>
        lwrUnifEx (fun s : Fin lwr.n → ZMod lwr.q =>
          lwrPmfEx (lwrIidPMF (lwrNarrowModPMF (q := lwr.q) ψ)) (fun e => D_r A (A *ᵥ s + e)))))
      (lwrUnifEx (fun A : Matrix (Fin r) (Fin lwr.n) (ZMod lwr.q) =>
        lwrUnifEx (fun s : Fin lwr.n → ZMod lwr.q =>
          lwrPmfEx (lwrIidPMF gaussMod) (fun e => D_r A (A *ᵥ s + e)))))
      (lwrUnifEx (fun A : Matrix (Fin r) (Fin lwr.n) (ZMod lwr.q) =>
        lwrUnifEx (fun b : Fin r → ZMod lwr.q => D_r A b)))
    linarith
  have h1mνPos : 0 < 1 - (1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)) := by
    have hqPos : (0 : ℝ) < (lwr.q : ℝ) := Nat.cast_pos.mpr (NeZero.pos lwr.q)
    have htotPos : (0 : ℝ) < (Nat.totient lwr.q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos lwr.q))
    linarith [div_pos htotPos hqPos]
  cases usePartB with
  | false =>
    have hθPos : (0 : ℝ) < ((2 * maxEta + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨hDred01, hPmf⟩ := hred.1 hθPos 0 (lwrTruncatedGaussianPMF_mass_zero_ge σ maxEta)
    refine ⟨hDred01, fun hLwe => ?_⟩
    have hshift := hTvShift (lwrSameDimPartARed lwr.offset 0 D) hDred01
    have hThm62G :
        |Exp_LWR_Real - Exp_LWR_Unif| ≤
          (Real.sqrt (8 * (((2 * maxEta + 1 : ℕ) : ℚ) : ℝ) ^ 3 *
            (|lwrUnifEx (fun A : Matrix (Fin (mVal + 3)) (Fin lwr.n) (ZMod lwr.q) =>
                lwrUnifEx (fun s : Fin lwr.n → ZMod lwr.q =>
                  lwrPmfEx (lwrIidPMF gaussMod) (fun e => lwrSameDimPartARed lwr.offset 0 D A (A *ᵥ s + e)))) -
              lwrUnifEx (fun A : Matrix (Fin (mVal + 3)) (Fin lwr.n) (ZMod lwr.q) =>
                lwrUnifEx (fun b : Fin (mVal + 3) → ZMod lwr.q => lwrSameDimPartARed lwr.offset 0 D A b))| +
              2 * (1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)) ^ (lwr.n - 1) +
              ((2 * (mVal + 3) : ℕ) : ℝ) * Real.exp (-(((maxEta + 1 : ℕ) : ℝ) ^ 2 / (2 * σ ^ 2))))) +
            (1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)) ^ lwr.n) /
          (1 - (1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ))) := by
      refine le_trans hPmf (div_le_div_of_nonneg_right (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl) h1mνPos.le)
      have hcast : (((2 * maxEta + 1 : ℕ) : ℚ) : ℝ) = ((2 * maxEta + 1 : ℕ) : ℝ) := by norm_cast
      rw [hcast]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact reduceLWR_sameDimension_gaussian_transfer_closed hp2 hpq hm hn2 hm1 hmedDist
      hgauss heta1 hvar hsig2Pos (abs_nonneg _) hLwe hThm62G hLeOne
  | true =>
    obtain ⟨hDred01, hPmf⟩ := hred.2
    refine ⟨hDred01, fun hLwe => ?_⟩
    have hshift := hTvShift (lwrSameDimPartBRed lwr.offset D) hDred01
    have hThm62G :
        |Exp_LWR_Real - Exp_LWR_Unif| ≤
          (Real.sqrt (8 * ((lwr.q : ℚ) : ℝ) ^ 3 *
            (|lwrUnifEx (fun A : Matrix (Fin mVal) (Fin lwr.n) (ZMod lwr.q) =>
                lwrUnifEx (fun s : Fin lwr.n → ZMod lwr.q =>
                  lwrPmfEx (lwrIidPMF gaussMod) (fun e => lwrSameDimPartBRed lwr.offset D A (A *ᵥ s + e)))) -
              lwrUnifEx (fun A : Matrix (Fin mVal) (Fin lwr.n) (ZMod lwr.q) =>
                lwrUnifEx (fun b : Fin mVal → ZMod lwr.q => lwrSameDimPartBRed lwr.offset D A b))| +
              2 * (1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)) ^ (lwr.n - 1) +
              ((2 * mVal : ℕ) : ℝ) * Real.exp (-(((maxEta + 1 : ℕ) : ℝ) ^ 2 / (2 * σ ^ 2))))) +
            (1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ)) ^ lwr.n) /
          (1 - (1 - (Nat.totient lwr.q : ℝ) / (lwr.q : ℝ))) := by
      refine le_trans hPmf (div_le_div_of_nonneg_right (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl) h1mνPos.le)
      have hcast : ((lwr.q : ℚ) : ℝ) = (lwr.q : ℝ) := by norm_cast
      rw [hcast]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact reduceLWR_sameDimension_gaussian_transfer_closed hp2 hpq hm hn2 hm1 hmedDist
      hgauss heta1 hvar hsig2Pos (abs_nonneg _) hLwe hThm62G hLeOne

end

end FormalProof4FHE.LWE.Estimator
