/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.LPNReductions
public import FormalProof4FHE.LWE.Estimator.IntervalSoundness
public import FormalProof4FHE.LWE.Estimator.ReductionTheory
public import FormalProof4FHE.LWE.Estimator.ParametersTheory
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Concrete Finite-PMF Game-Hybrid Proofs of LPN ↔ LWE Reductions (`000063` & `LWYY24`)

Zero-`sorry`, zero-custom-axiom finite-PMF formalization of the concrete LPN / LWE / Hybrid
LWE+LPN reduction toolkit, paired with interval-soundness theorems for every pure-`Std`
certifier in `FormalProof4FHE.LWE.Estimator.LPNReductions`.

### Provenance & Attribution
The concrete game-hybrid reductions are natively re-formalized over finite `PMF`s from:
1. **`anthropics/crypto-notes`, `notes/000063-lpn-lwe-reduction-toolkit`**
   (*"A Toolkit of Reductions from LPN and LWE"*,
   <https://github.com/anthropics/crypto-notes>, dual-licensed under MIT / CC0 1.0,
   Copyright Anthropic PBC):
   - Theorem 4.4 (`primal_dual_parity_check_equiv`, `primal_dual_random_field_pmf`,
     `primal_dual_random_local_ring_pmf`): Primal-LPN ↔ Dual-LPN syndrome equivalence over
     arbitrary finite fields and prime-power local rings `ZMod (p ^ e)`.
   - Theorem 5.1 (`secret_leak_one_unknown_pmf`): Leaked linear equation on secret (0 loss).
   - Theorem 5.2 (`error_leak_field_pmf` & `error_leak_field_pmf_subset`): Leaked linear
     equations on error over a finite field `F` (`|F|^k` factor + rank-deficiency bound).
   - Theorem 6.1 (`hybrid_lwe_lpn_from_lwe_pmf` & `hybrid_lwe_lpn_from_lpn_pmf`):
     Hybrid LWE+LPN over `ZMod (w * 2^k)` (`ε` from LWE, `k · ε` from binary LPN).
   - Lemma 6.3 & Theorem 6.4 (`two_call_rank_one_update_pmf` & `other_law_renyi2_decision_pmf`):
     Two-call rank-one-update Jensen + Cauchy–Schwarz Rényi-2 decision transfer.
   - Theorem 6.5 (`cheap_sampler_signed_decomp_pmf`): Single-call probabilistic error
     cancellation with signed shift weights and Chernoff bound.
2. **Liu–Wang–Yang–Yu (`LWYY24`, EUROCRYPT 2024, ePrint `2022/712`)**:
   - Theorem 2 (`exact_to_regular_lpn_pmf`, `exact_to_regular_lpn_zmod2_pmf`,
     `fjr22_exact_to_regular_lpn_search_pmf`, `fjr22_exact_to_regular_lpn_decisional_pmf`):
     Exact-noise LPN → Regular-noise LPN (`2^{t / α}` loss with zero additive error via
     zero-loss field error-free sample lifting + block-completion randomization).
   - Theorem 5 (`f2_lpn_to_z2k_lpn_pmf`): Bit-by-bit lift from `F_2`-LPN to `Z_{2^λ}`-LPN.

All proofs use strictly Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace FormalProof4FHE.LWE.Estimator.LPNReductionsTheory

open Matrix BigOperators
open FormalProof4FHE.LWE.Estimator
open FormalProof4FHE.LWE.Estimator.Interval
open FormalProof4FHE.LWE.Estimator.LPNReductions

noncomputable section

/-! ### 1. Finite `PMF` Primitives & Unified `Noisy` / `Plain` / `Syndrome` Games -/

/-- Uniform `PMF` on a nonempty finite type `α`. -/
def unifPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => ((Fintype.card α : ENNReal)⁻¹)) <| by
    have hpos : (Fintype.card α : ENNReal) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have htop : (Fintype.card α : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel hpos htop]

@[simp]
theorem unifPMF_apply (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    unifPMF α a = (Fintype.card α : ENNReal)⁻¹ := rfl

theorem unifPMF_toReal (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    (unifPMF α a).toReal = ((Fintype.card α : ℝ))⁻¹ := by
  simp [unifPMF_apply]

theorem unifPMF_ne_zero (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    unifPMF α a ≠ 0 := by
  rw [unifPMF_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

theorem pmf_bind_map_comm {α β γ : Type*} (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (p.bind fun a => q.map fun b => f a b) = (q.bind fun b => p.map fun a => f a b) :=
  PMF.bind_comm p q (fun a b => PMF.pure (f a b))

theorem pmf_map_id' {α : Type*} (p : PMF α) : p.map (fun x => x) = p :=
  PMF.map_id p

/-- Independent product of two `PMF`s. -/
def prodPMF {α β : Type*} (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun a => q.map fun b => (a, b)

@[simp]
theorem prodPMF_apply {α β : Type*} (p : PMF α) (q : PMF β) (x : α × β) :
    prodPMF p q x = p x.1 * q x.2 := by
  rcases x with ⟨a, b⟩
  simp only [prodPMF, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single a]
  · rw [tsum_eq_single b]
    · simp
    · intro b' hb'
      simp [hb'.symm]
  · intro a' ha'
    simp [ha'.symm]

theorem pmf_sum_eq_one {α : Type*} [Fintype α] (p : PMF α) : ∑ a : α, p a = 1 := by
  simpa [tsum_fintype] using p.tsum_coe

/-- Product of `m` i.i.d. copies of a `PMF` on a finite type `α`. -/
def prodVecPMF {α : Type*} [Fintype α] (m : ℕ) (p : PMF α) : PMF (Fin m → α) :=
  PMF.ofFintype (fun v => ∏ i : Fin m, p (v i)) <| by
    rw [← Fintype.prod_sum (fun (_ : Fin m) (a : α) => p a)]
    simp [pmf_sum_eq_one]

@[simp]
theorem prodVecPMF_apply {α : Type*} [Fintype α] (m : ℕ) (p : PMF α) (v : Fin m → α) :
    prodVecPMF m p v = ∏ i : Fin m, p (v i) := rfl

/-- Product of `m` independent coordinate `PMF`s `p i` on a finite type `α`. -/
def piPMF {α : Type*} [Fintype α] {m : ℕ} (p : Fin m → PMF α) : PMF (Fin m → α) :=
  PMF.ofFintype (fun v => ∏ i : Fin m, p i (v i)) <| by
    rw [← Fintype.prod_sum (fun (i : Fin m) (a : α) => p i a)]
    refine Finset.prod_eq_one fun i _ => pmf_sum_eq_one (p i)

@[simp]
theorem piPMF_apply {α : Type*} [Fintype α] {m : ℕ} (p : Fin m → PMF α) (v : Fin m → α) :
    piPMF p v = ∏ i : Fin m, p i (v i) := rfl

/-- Sum of two independent `PMF`s on an additive monoid. -/
def addPMF {α : Type*} [Add α] (p q : PMF α) : PMF α :=
  p.bind fun x => q.map fun y => x + y

/-- Append `J` zero coordinates to a length-`m` error vector distribution (`χ^{+J}`). -/
def extendZeroPMF {R : Type*} [Zero R] (m J : ℕ) (χ : PMF (Fin m → R)) :
    PMF (Fin (m + J) → R) :=
  χ.map (fun e => Fin.append e (fun _ => 0))

/-! #### Basic Real-Valued `PMF` Expectation & Uniform-Fiber Lemmas -/

theorem pmf_ne_top {α : Type*} (p : PMF α) (a : α) : p a ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (p.coe_le_one a)

theorem pmf_toReal_nonneg {α : Type*} (p : PMF α) (a : α) : 0 ≤ (p a).toReal :=
  ENNReal.toReal_nonneg

theorem pmf_toReal_le_one {α : Type*} (p : PMF α) (a : α) : (p a).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)

theorem pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => pmf_ne_top p a), pmf_sum_eq_one, ENNReal.toReal_one]

theorem pmf_bind_toReal {α β : Type*} [Fintype α] (p : PMF α) (q : α → PMF β) (b : β) :
    ((p.bind q) b).toReal = ∑ a : α, (p a).toReal * (q a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (pmf_ne_top p a) (pmf_ne_top (q a) b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact ENNReal.toReal_mul

theorem pmf_map_bind_toReal {α β γ : Type*} [Fintype α] (p : PMF α) (f : α → β)
    (W : β → PMF γ) (c : γ) :
    (((p.map f).bind W) c).toReal = ∑ a : α, (p a).toReal * (W (f a) c).toReal := by
  rw [PMF.bind_map]
  exact pmf_bind_toReal p (W ∘ f) c

theorem pmf_map_pure_bool_toReal {α : Type*} [Fintype α] (p : PMF α) (D : α → Bool) :
    ((p.map D) true).toReal = ∑ a : α, (p a).toReal * (if D a then (1 : ℝ) else 0) := by
  have h : (p.map D) = p.bind (fun a => PMF.pure (D a)) := rfl
  rw [h, pmf_bind_toReal]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases hD : D a <;> simp

theorem pmf_bool_not_true (p : PMF Bool) :
    ((p.map (! ·)) true).toReal = 1 - (p true).toReal := by
  have hsum : (p true).toReal + (p false).toReal = 1 := by
    have := pmf_sum_toReal_eq_one p
    simpa [Fintype.sum_bool] using this
  have hmap : ((p.map (! ·)) true).toReal = (p false).toReal := by
    rw [show (p.map (! ·)) = p.bind (fun b => PMF.pure (!b)) from rfl, pmf_bind_toReal]
    simp
  linarith

/-- If every fiber of `f : α → β` has the exact same cardinality `c > 0`, then `f` pushes
`unifPMF α` identically to `unifPMF β`. -/
theorem unifPMF_map_const_fibers {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [DecidableEq β] (f : α → β) (c : ℕ)
    (hfib : ∀ b : β, (Finset.univ.filter (fun a : α => f a = b)).card = c) :
    (unifPMF α).map f = unifPMF β := by
  have hcard : Fintype.card α = Fintype.card β * c := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ] at h1
    rw [h1]
    simp [hfib, Finset.sum_const, smul_eq_mul]
  have hcPos : c ≠ 0 := by
    intro hc0
    rw [hc0, mul_zero] at hcard
    exact Fintype.card_ne_zero hcard
  ext b
  rw [PMF.map_apply, tsum_fintype, unifPMF_apply]
  have hsum' : (∑ a : α, @ite ENNReal (b = f a) (Classical.propDecidable _) (unifPMF α a) 0) =
      (c : ENNReal) * (Fintype.card α : ENNReal)⁻¹ := by
    have hfilt : (∑ a : α, @ite ENNReal (b = f a) (Classical.propDecidable _) (unifPMF α a) 0) =
        ∑ a ∈ Finset.univ.filter (fun a : α => f a = b), (Fintype.card α : ENNReal)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : f a = b
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hfilt, Finset.sum_const, hfib b, nsmul_eq_mul]
  rw [hsum', hcard, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]
  rw [mul_left_comm, ENNReal.mul_inv_cancel (by exact_mod_cast hcPos) (ENNReal.natCast_ne_top _),
    mul_one]

/-- Any bijection pushes `unifPMF α` identically to `unifPMF β`. -/
theorem unifPMF_map_bijective {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (f : α → β) (hf : Function.Bijective f) :
    (unifPMF α).map f = unifPMF β := by
  classical
  refine unifPMF_map_const_fibers f 1 fun b => ?_
  rcases hf.2 b with ⟨a, rfl⟩
  have hset : Finset.univ.filter (fun a' : α => f a' = f a) = {a} := by
    ext a'
    simp [hf.1.eq_iff]
  rw [hset, Finset.card_singleton]

theorem unifPMF_map_add_right {G : Type*} [AddGroup G] [Fintype G] (c : G) :
    (unifPMF G).map (fun x => x + c) = unifPMF G :=
  unifPMF_map_bijective _ (Equiv.addRight c).bijective

theorem unifPMF_map_add_left {G : Type*} [AddGroup G] [Fintype G] (c : G) :
    (unifPMF G).map (fun x => c + x) = unifPMF G :=
  unifPMF_map_bijective _ (Equiv.addLeft c).bijective

/-- Any surjective additive group homomorphism between finite additive groups pushes
`unifPMF G` identically to `unifPMF H`. -/
theorem unifPMF_map_surjective_addMonoidHom {G H : Type*} [AddGroup G] [AddGroup H]
    [Fintype G] [Fintype H] (φ : G →+ H) (hφ : Function.Surjective φ) :
    (unifPMF G).map φ = unifPMF H := by
  classical
  refine unifPMF_map_const_fibers φ (Finset.univ.filter (fun g : G => φ g = 0)).card fun h => ?_
  rcases hφ h with ⟨g₀, rfl⟩
  refine Finset.card_bij (fun g _ => g - g₀) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [map_sub, hg, sub_self]
  · intro g₁ _ g₂ _ heq
    exact sub_left_inj.mp heq
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨k + g₀, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add, hk, zero_add]

/-- Product of two uniform `PMF`s is the uniform `PMF` on the product. -/
theorem prodPMF_unif {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    prodPMF (unifPMF α) (unifPMF β) = unifPMF (α × β) := by
  ext ⟨a, b⟩
  simp only [prodPMF_apply, unifPMF_apply, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast Fintype.card_ne_zero (α := α)))
    (Or.inl (ENNReal.natCast_ne_top _))]

/-- Product of `m` uniform `PMF`s is the uniform `PMF` on `Fin m → α`. -/
theorem prodVecPMF_unif {α : Type*} [Fintype α] [Nonempty α] (m : ℕ) :
    prodVecPMF m (unifPMF α) = unifPMF (Fin m → α) := by
  ext v
  simp only [prodVecPMF_apply, unifPMF_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fun, Nat.cast_pow]
  rw [ENNReal.inv_pow]

/-- Coordinatewise `PMF.map` commutes with `prodVecPMF`. -/
theorem prodVecPMF_map_comp {α β : Type*} [Fintype α] [Fintype β]
    (m : ℕ) (p : PMF α) (f : α → β) :
    (prodVecPMF m p).map (fun v i => f (v i)) = prodVecPMF m (p.map f) := by
  classical
  ext w
  rw [PMF.map_apply, tsum_fintype, prodVecPMF_apply]
  have hrhs : (∏ i : Fin m, (p.map f) (w i)) =
      ∏ i : Fin m, ∑ a : α, (if w i = f a then p a else 0) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [PMF.map_apply, tsum_fintype]
  rw [hrhs, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : w = fun i => f (v i)
  · simp only [h, ↓reduceIte, prodVecPMF_apply]
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin m, w i ≠ f (v i) := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-! #### Unified `Noisy`, `Plain`, and `Syndrome` Games -/

/-- Real instance distribution `(A, A s + e)` for `A ← A_dist`, `s ← s_dist`, `e ← e_dist`
(`000063` Definition 3.1). -/
def noisyDist {R : Type*} [CommRing R] {m n : ℕ}
    (A_dist : PMF (Matrix (Fin m) (Fin n) R))
    (s_dist : PMF (Fin n → R))
    (e_dist : PMF (Fin m → R)) : PMF (Matrix (Fin m) (Fin n) R × (Fin m → R)) :=
  A_dist.bind fun A => s_dist.bind fun s => e_dist.map fun e => (A, A *ᵥ s + e)

/-- Random instance distribution `(A, b)` for `A ← A_dist`, `b ← U(R^m)`. -/
def unifInstanceDist {R : Type*} [CommRing R] [Fintype R] {m n : ℕ}
    (A_dist : PMF (Matrix (Fin m) (Fin n) R)) : PMF (Matrix (Fin m) (Fin n) R × (Fin m → R)) :=
  A_dist.bind fun A => (unifPMF (Fin m → R)).map fun b => (A, b)

/-- Distinguishing advantage of a randomized solver `W : Instance → PMF Bool` on `Noisy`. -/
def noisyAdvRand {R : Type*} [CommRing R] [Fintype R] {m n : ℕ}
    (A_dist : PMF (Matrix (Fin m) (Fin n) R))
    (s_dist : PMF (Fin n → R))
    (e_dist : PMF (Fin m → R))
    (W : Matrix (Fin m) (Fin n) R × (Fin m → R) → PMF Bool) : ℝ :=
  |((noisyDist A_dist s_dist e_dist).bind W true).toReal -
   ((unifInstanceDist A_dist).bind W true).toReal|

/-- Distinguishing advantage of a randomized solver `W` on `Plain_R(n, m, χ)`. -/
def plainAdvRand (R : Type*) [CommRing R] [Fintype R] (n m : ℕ)
    (χ : PMF (Fin m → R))
    (W : Matrix (Fin m) (Fin n) R × (Fin m → R) → PMF Bool) : ℝ :=
  noisyAdvRand (unifPMF (Matrix (Fin m) (Fin n) R)) (unifPMF (Fin n → R)) χ W

/-- Exact real distinguishing advantage `|Pr[D(A, As+e) = true] - Pr[D(A, b) = true]|` of a
deterministic distinguisher `D` on `Plain_R(n, m, χ)` (`000063` Definition 3.1). -/
def plainAdv (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] (n m : ℕ)
    (χ : PMF (Fin m → R))
    (D : Matrix (Fin m) (Fin n) R × (Fin m → R) → Bool) : ℝ :=
  plainAdvRand R n m χ (fun x => PMF.pure (D x))

/-- Real syndrome distribution `(H, H e)` for `H ← H_dist`, `e ← χ`. -/
def syndromeDist {R : Type*} [CommRing R] {r m : ℕ}
    (H_dist : PMF (Matrix (Fin r) (Fin m) R))
    (χ : PMF (Fin m → R)) : PMF (Matrix (Fin r) (Fin m) R × (Fin r → R)) :=
  H_dist.bind fun H => χ.map fun e => (H, H *ᵥ e)

/-- Random syndrome distribution `(H, y)` for `H ← H_dist`, `y ← U(R^r)`. -/
def unifSyndromeDist {R : Type*} [CommRing R] [Fintype R] {r m : ℕ}
    (H_dist : PMF (Matrix (Fin r) (Fin m) R)) : PMF (Matrix (Fin r) (Fin m) R × (Fin r → R)) :=
  H_dist.bind fun H => (unifPMF (Fin r → R)).map fun y => (H, y)

/-- Distinguishing advantage on the Syndrome / Dual-LPN game `(H, H e)` vs `(H, y)`. -/
def syndromeAdv {R : Type*} [CommRing R] [Fintype R] {r m : ℕ}
    (H_dist : PMF (Matrix (Fin r) (Fin m) R))
    (χ : PMF (Fin m → R))
    (D : Matrix (Fin r) (Fin m) R × (Fin r → R) → Bool) : ℝ :=
  |((syndromeDist H_dist χ).map D true).toReal -
   ((unifSyndromeDist H_dist).map D true).toReal|

/-! ### 2. Primal-LPN ↔ Dual-LPN Parity-Check Equivalence (`000063` Thm 4.4) -/

/-- Exact algebraic cancellation `H *ᵥ (G *ᵥ s + e) = H *ᵥ e` whenever `H * G = 0`. -/
theorem parity_check_cancels_secret {R : Type*} [CommRing R] {r m n : ℕ}
    (H : Matrix (Fin r) (Fin m) R) (G : Matrix (Fin m) (Fin n) R)
    (hHG : H * G = 0) (s : Fin n → R) (e : Fin m → R) :
    H *ᵥ (G *ᵥ s + e) = H *ᵥ e := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hHG, Matrix.zero_mulVec, zero_add]

/-- **Primal-LPN ↔ Dual-LPN Exact Parity-Check Equivalence (`000063` Theorem 4.4)**:
For any finite commutative ring `R`, generator `G : Matrix (Fin m) (Fin n) R`, and full-row-rank
parity-check matrix `H : Matrix (Fin r) (Fin m) R` satisfying `H * G = 0` and
`Function.Surjective (Matrix.mulVec H)`, mapping `(G, b) ↦ (H, H *ᵥ b)` maps `Noisy(G, s_dist, χ)`
identically to `Syndrome(H, χ)` and maps uniform labels `b ← U(R^m)` identically to uniform
syndromes `y ← U(R^r)`, preserving distinguishing advantage with **ZERO loss**! -/
theorem primal_dual_parity_check_equiv {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {n m r : ℕ}
    (G : Matrix (Fin m) (Fin n) R)
    (H : Matrix (Fin r) (Fin m) R)
    (hHG : H * G = 0)
    (hHsurj : Function.Surjective (Matrix.mulVec H))
    (s_dist : PMF (Fin n → R))
    (χ : PMF (Fin m → R))
    (D : Matrix (Fin r) (Fin m) R × (Fin r → R) → Bool) :
    let W : Matrix (Fin m) (Fin n) R × (Fin m → R) → PMF Bool :=
      fun (_, b) => PMF.pure (D (H, H *ᵥ b))
    syndromeAdv (PMF.pure H) χ D = noisyAdvRand (PMF.pure G) s_dist χ W := by
  intro W
  have hreal : (noisyDist (PMF.pure G) s_dist χ).bind W = (syndromeDist (PMF.pure H) χ).map D := by
    simp only [noisyDist, syndromeDist, W, PMF.pure_bind, PMF.bind_bind, PMF.bind_map,
      Function.comp_def, PMF.map_comp]
    have hstep : ∀ s : Fin n → R,
        (χ.bind fun e => PMF.pure (D (H, H *ᵥ (G *ᵥ s + e)))) = χ.map (fun e => D (H, H *ᵥ e)) := by
      intro s
      simp_rw [parity_check_cancels_secret H G hHG s]
      rfl
    simp_rw [hstep, PMF.bind_const]
  have hunif : (unifInstanceDist (PMF.pure G)).bind W = (unifSyndromeDist (PMF.pure H)).map D := by
    simp only [unifInstanceDist, unifSyndromeDist, W, PMF.pure_bind, PMF.bind_map,
      Function.comp_def, PMF.map_comp]
    have hHhom : (unifPMF (Fin m → R)).map (Matrix.mulVec H) = unifPMF (Fin r → R) := by
      let φ : (Fin m → R) →+ (Fin r → R) :=
        { toFun := Matrix.mulVec H
          map_zero' := Matrix.mulVec_zero H
          map_add' := Matrix.mulVec_add H }
      exact unifPMF_map_surjective_addMonoidHom φ hHsurj
    change (unifPMF (Fin m → R)).map (fun b => D (H, H *ᵥ b)) =
      (unifPMF (Fin r → R)).map (fun y => D (H, y))
    rw [← hHhom, PMF.map_comp]
    rfl
  unfold syndromeAdv noisyAdvRand
  rw [hreal, hunif]

/-- Joint-distribution version of `primal_dual_parity_check_equiv`: holds identically for ANY
distribution `GH_dist` on orthogonal full-row-rank pairs `(G, H)`. -/
theorem primal_dual_joint_equiv {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {n m r : ℕ}
    (GH_dist : PMF (Matrix (Fin m) (Fin n) R × Matrix (Fin r) (Fin m) R))
    (hSupp : ∀ gh ∈ GH_dist.support,
      gh.2 * gh.1 = 0 ∧ Function.Surjective (Matrix.mulVec gh.2))
    (s_dist : PMF (Fin n → R))
    (χ : PMF (Fin m → R))
    (D : Matrix (Fin r) (Fin m) R × (Fin r → R) → Bool) :
    let realDist := GH_dist.bind fun gh =>
      s_dist.bind fun s => χ.map fun e => D (gh.2, gh.2 *ᵥ (gh.1 *ᵥ s + e))
    let unifDist := GH_dist.bind fun gh =>
      (unifPMF (Fin m → R)).map fun b => D (gh.2, gh.2 *ᵥ b)
    syndromeAdv (GH_dist.map Prod.snd) χ D =
      |(realDist true).toReal - (unifDist true).toReal| := by
  intro realDist unifDist
  have hreal : (syndromeDist (GH_dist.map Prod.snd) χ).map D = realDist := by
    simp only [syndromeDist, realDist, PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.map_comp]
    ext b
    simp only [PMF.bind_apply]
    refine tsum_congr fun gh => ?_
    by_cases h0 : GH_dist gh = 0
    · simp [h0]
    · have hmem : gh ∈ GH_dist.support := (PMF.mem_support_iff GH_dist gh).mpr h0
      have hHG := (hSupp gh hmem).1
      congr 1
      have hstep : (s_dist.bind fun s => χ.map fun e => D (gh.2, gh.2 *ᵥ (gh.1 *ᵥ s + e))) =
          χ.map fun e => D (gh.2, gh.2 *ᵥ e) := by
        have hinner : ∀ s : Fin n → R,
            (χ.map fun e => D (gh.2, gh.2 *ᵥ (gh.1 *ᵥ s + e))) =
            (χ.map fun e => D (gh.2, gh.2 *ᵥ e)) := by
          intro s
          simp_rw [parity_check_cancels_secret gh.2 gh.1 hHG s]
        simp_rw [hinner]
        exact PMF.bind_const s_dist _
      exact (congrArg (fun p : PMF Bool => p b) hstep).symm
  have hunif : (unifSyndromeDist (GH_dist.map Prod.snd)).map D = unifDist := by
    simp only [unifSyndromeDist, unifDist, PMF.map_bind, PMF.bind_map, Function.comp_def,
      PMF.map_comp]
    ext b
    simp only [PMF.bind_apply]
    refine tsum_congr fun gh => ?_
    by_cases h0 : GH_dist gh = 0
    · simp [h0]
    · have hmem : gh ∈ GH_dist.support := (PMF.mem_support_iff GH_dist gh).mpr h0
      have hHsurj := (hSupp gh hmem).2
      congr 1
      let φ : (Fin m → R) →+ (Fin r → R) :=
        { toFun := Matrix.mulVec gh.2
          map_zero' := Matrix.mulVec_zero gh.2
          map_add' := Matrix.mulVec_add gh.2 }
      have hHhom : (unifPMF (Fin m → R)).map (Matrix.mulVec gh.2) = unifPMF (Fin r → R) :=
        unifPMF_map_surjective_addMonoidHom φ hHsurj
      have hcomp : (unifPMF (Fin m → R)).map (fun x => D (gh.2, gh.2 *ᵥ x)) =
          ((unifPMF (Fin m → R)).map (Matrix.mulVec gh.2)).map (fun y => D (gh.2, y)) := by
        rw [PMF.map_comp]; rfl
      rw [hcomp, hHhom]
  unfold syndromeAdv
  rw [hreal, hunif]

/-! ### 3. Leaked Linear Equation on the Secret (`000063` Thm 5.1) -/

/-- Real instance distribution of `Plain_R(n + 1, m, χ)` together with exact secret hint `⟨h, s'⟩`. -/
def leakySecretRealDist (R : Type*) [CommRing R] [Fintype R] (n m : ℕ)
    (h : Fin (n + 1) → R) (χ : PMF (Fin m → R)) :
    PMF (Matrix (Fin m) (Fin (n + 1)) R × (Fin m → R) × R) :=
  (unifPMF (Matrix (Fin m) (Fin (n + 1)) R)).bind fun A' =>
    (unifPMF (Fin (n + 1) → R)).bind fun s' =>
      χ.map fun e => (A', A' *ᵥ s' + e, h ⬝ᵥ s')

/-- Random instance distribution of `Plain_R(n + 1, m, χ)` together with secret hint `⟨h, s'⟩`. -/
def leakySecretUnifDist (R : Type*) [CommRing R] [Fintype R] (n m : ℕ)
    (h : Fin (n + 1) → R) :
    PMF (Matrix (Fin m) (Fin (n + 1)) R × (Fin m → R) × R) :=
  (unifPMF (Matrix (Fin m) (Fin (n + 1)) R)).bind fun A' =>
    (unifPMF (Fin (n + 1) → R)).bind fun s' =>
      (unifPMF (Fin m → R)).map fun b => (A', b, h ⬝ᵥ s')

/-- Distinguishing advantage on `Plain_R(n + 1, m, χ)` with leaked secret equation `⟨h, s'⟩`. -/
def leakySecretAdv (R : Type*) [CommRing R] [Fintype R] (n m : ℕ)
    (h : Fin (n + 1) → R) (χ : PMF (Fin m → R))
    (D : Matrix (Fin m) (Fin (n + 1)) R × (Fin m → R) × R → Bool) : ℝ :=
  |((leakySecretRealDist R n m h χ).map D true).toReal -
   ((leakySecretUnifDist R n m h).map D true).toReal|

/-- Row-mask matrix `A' = [A + u cᵀ | u]` (`000063` §2.1 & Thm 5.1). -/
def secretLeakMatrix {R : Type*} [CommRing R] {m n : ℕ}
    (c : Fin n → R) (A : Matrix (Fin m) (Fin n) R) (u : Fin m → R) :
    Matrix (Fin m) (Fin (n + 1)) R :=
  fun i => Fin.snoc (α := fun _ => R) (fun j => A i j + u i * c j) (u i)

/-- Single-call oracle reduction for `000063` Theorem 5.1: draws uniform `u ∈ R^m`, `t ∈ R`
and calls `D([A + u cᵀ | u], b + t u, t)`. -/
def secretLeakReduction {R : Type*} [CommRing R] [Fintype R] {n m : ℕ}
    (c : Fin n → R)
    (D : Matrix (Fin m) (Fin (n + 1)) R × (Fin m → R) × R → Bool) :
    Matrix (Fin m) (Fin n) R × (Fin m → R) → PMF Bool :=
  fun (A, b) =>
    (unifPMF (Fin m → R)).bind fun u =>
      (unifPMF R).map fun t =>
        D (secretLeakMatrix c A u, fun i => b i + t * u i, t)

private theorem secretLeakMatrix_bijective {R : Type*} [CommRing R] {m n : ℕ} (c : Fin n → R) :
    Function.Bijective (fun Au : Matrix (Fin m) (Fin n) R × (Fin m → R) =>
      secretLeakMatrix c Au.1 Au.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A₁, u₁⟩ ⟨A₂, u₂⟩ hEq
    have hu : u₁ = u₂ := by
      ext i
      have hlast := congrFun (congrFun hEq i) (Fin.last n)
      simpa [secretLeakMatrix, Fin.snoc_last] using hlast
    subst hu
    have hA : A₁ = A₂ := by
      ext i j
      have hj := congrFun (congrFun hEq i) (Fin.castSucc j)
      simp only [secretLeakMatrix, Fin.snoc_castSucc] at hj
      exact add_right_cancel hj
    exact Prod.ext hA rfl
  · intro A'
    let u : Fin m → R := fun i => A' i (Fin.last n)
    let A : Matrix (Fin m) (Fin n) R := fun i j => A' i (Fin.castSucc j) - u i * c j
    refine ⟨(A, u), ?_⟩
    ext i l
    refine Fin.lastCases ?_ ?_ l
    · simp [secretLeakMatrix, u]
    · intro j
      simp [secretLeakMatrix, A]

private theorem secretLeakSecret_bijective {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) :
    Function.Bijective (fun st : (Fin n → R) × R =>
      Fin.snoc (α := fun _ => R) st.1 (st.2 - c ⬝ᵥ st.1)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ hEq
    have hs : s₁ = s₂ := by
      ext j
      have hj := congrFun hEq (Fin.castSucc j)
      simpa [Fin.snoc_castSucc] using hj
    subst hs
    have ht : t₁ = t₂ := by
      have hlast := congrFun hEq (Fin.last n)
      simp only [Fin.snoc_last] at hlast
      exact sub_left_inj.mp hlast
    exact Prod.ext rfl ht
  · intro s'
    let s : Fin n → R := fun j => s' (Fin.castSucc j)
    let t : R := s' (Fin.last n) + c ⬝ᵥ s
    refine ⟨(s, t), ?_⟩
    ext l
    refine Fin.lastCases ?_ ?_ l
    · simp [t]
    · intro j
      simp [s]

private theorem secretLeakMatrix_mulVec {R : Type*} [CommRing R] {m n : ℕ}
    (c : Fin n → R) (A : Matrix (Fin m) (Fin n) R) (u : Fin m → R) (s : Fin n → R) (t : R) :
    secretLeakMatrix c A u *ᵥ Fin.snoc (α := fun _ => R) s (t - c ⬝ᵥ s) =
      fun i => (A *ᵥ s) i + t * u i := by
  funext i
  simp only [Matrix.mulVec, dotProduct, secretLeakMatrix, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last]
  have hsum : ∑ j : Fin n, (A i j + u i * c j) * s j =
      (∑ j : Fin n, A i j * s j) + u i * (∑ j : Fin n, c j * s j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]
  ring

/-- **Leaked Secret Equation Costs One Unknown with ZERO Advantage Loss (`000063` Theorem 5.1)**:
For any finite commutative ring `R`, fixed linear coefficient vector `c : Fin n → R`, and ANY
error distribution `χ : PMF (Fin m → R)`, adding uniform row-mask `[A + u cᵀ | u]`, `b + t u`
transforms `Plain_R(n, m, χ)` identically into `Plain_R(n + 1, m, χ)` with exact revealed hint
`⟨c, s⟩ + s_{n + 1} = t`:
  `leakySecretAdv R n m (Fin.snoc c 1) χ D = plainAdvRand R n m χ (secretLeakReduction c D)`! -/
theorem secret_leak_one_unknown_pmf (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (n m : ℕ) (c : Fin n → R) (χ : PMF (Fin m → R))
    (D : Matrix (Fin m) (Fin (n + 1)) R × (Fin m → R) × R → Bool) :
    leakySecretAdv R n m (Fin.snoc (α := fun _ => R) c 1) χ D =
      plainAdvRand R n m χ (secretLeakReduction c D) := by
  have hhint : ∀ (s : Fin n → R) (t : R),
      Fin.snoc (α := fun _ => R) c 1 ⬝ᵥ Fin.snoc (α := fun _ => R) s (t - c ⬝ᵥ s) = t := by
    intro s t
    simp [dotProduct, Fin.sum_univ_castSucc]
  have hAunif : (prodPMF (unifPMF (Matrix (Fin m) (Fin n) R)) (unifPMF (Fin m → R))).map
      (fun Au => secretLeakMatrix c Au.1 Au.2) = unifPMF (Matrix (Fin m) (Fin (n + 1)) R) := by
    rw [prodPMF_unif]
    exact unifPMF_map_bijective _ (secretLeakMatrix_bijective c)
  have hsunif : (prodPMF (unifPMF (Fin n → R)) (unifPMF R)).map
      (fun st => Fin.snoc (α := fun _ => R) st.1 (st.2 - c ⬝ᵥ st.1)) =
      unifPMF (Fin (n + 1) → R) := by
    rw [prodPMF_unif]
    exact unifPMF_map_bijective _ (secretLeakSecret_bijective c)
  -- 1. Real instance distributions match identically.
  have hreal :
      (noisyDist (unifPMF (Matrix (Fin m) (Fin n) R)) (unifPMF (Fin n → R)) χ).bind
        (secretLeakReduction c D) =
      (leakySecretRealDist R n m (Fin.snoc (α := fun _ => R) c 1) χ).map D := by
    rw [leakySecretRealDist, ← hAunif, ← hsunif]
    simp only [noisyDist, secretLeakReduction, prodPMF, PMF.map_bind, PMF.bind_map,
      Function.comp_def, PMF.map_comp, PMF.bind_bind]
    refine congrArg _ (funext fun A => ?_)
    have h1 :
        ((unifPMF (Fin n → R)).bind fun s =>
          χ.bind fun e =>
            (unifPMF (Fin m → R)).bind fun u =>
              (unifPMF R).map fun t =>
                D (secretLeakMatrix c A u, fun i => (A *ᵥ s + e) i + t * u i, t)) =
        ((unifPMF (Fin n → R)).bind fun s =>
          (unifPMF (Fin m → R)).bind fun u =>
            χ.bind fun e =>
              (unifPMF R).map fun t =>
                D (secretLeakMatrix c A u, fun i => (A *ᵥ s + e) i + t * u i, t)) := by
      refine congrArg _ (funext fun s => ?_)
      exact PMF.bind_comm χ (unifPMF (Fin m → R)) _
    rw [h1, PMF.bind_comm (unifPMF (Fin n → R)) (unifPMF (Fin m → R))]
    refine congrArg _ (funext fun u => ?_)
    refine congrArg _ (funext fun s => ?_)
    rw [pmf_bind_map_comm χ (unifPMF R)]
    refine congrArg _ (funext fun t => ?_)
    congr 1
    funext e
    rw [secretLeakMatrix_mulVec, hhint]
    congr 1
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    simp only [Pi.add_apply]
    ring
  -- 2. Random instance distributions match identically.
  have hunif :
      (unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) R))).bind (secretLeakReduction c D) =
      (leakySecretUnifDist R n m (Fin.snoc (α := fun _ => R) c 1)).map D := by
    rw [leakySecretUnifDist, ← hAunif, ← hsunif]
    simp only [unifInstanceDist, secretLeakReduction, prodPMF, PMF.map_bind, PMF.bind_map,
      Function.comp_def, PMF.map_comp, PMF.bind_bind]
    refine congrArg _ (funext fun A => ?_)
    rw [PMF.bind_comm (unifPMF (Fin m → R)) (unifPMF (Fin m → R))]
    refine congrArg _ (funext fun u => ?_)
    rw [pmf_bind_map_comm (unifPMF (Fin m → R)) (unifPMF R)]
    have hconstS :
        ((unifPMF (Fin n → R)).bind fun s =>
          (unifPMF R).bind fun t =>
            (unifPMF (Fin m → R)).map fun b =>
              D (secretLeakMatrix c A u, b,
                Fin.snoc (α := fun _ => R) c 1 ⬝ᵥ Fin.snoc (α := fun _ => R) s (t - c ⬝ᵥ s))) =
        ((unifPMF R).bind fun t =>
          (unifPMF (Fin m → R)).map fun b => D (secretLeakMatrix c A u, b, t)) := by
      simp_rw [hhint, PMF.bind_const]
    rw [hconstS]
    refine congrArg _ (funext fun t => ?_)
    have hbshift : (unifPMF (Fin m → R)).map (fun b : Fin m → R => b + fun i => t * u i) =
        unifPMF (Fin m → R) := unifPMF_map_add_right _
    conv_rhs => rw [← hbshift, PMF.map_comp]
    rfl
  unfold leakySecretAdv plainAdvRand noisyAdvRand
  rw [hreal, hunif]

/-- Systematic `k × (n + k)` secret-hint matrix `[C | I_k]` (`000063` Theorem 5.1). -/
def secretLeakHintMatrix {R : Type*} [CommRing R] {k n : ℕ}
    (C : Matrix (Fin k) (Fin n) R) : Matrix (Fin k) (Fin (n + k)) R :=
  fun i => Fin.append (C i) (Pi.single i (1 : R))

/-- Real instance distribution of `Plain_R(n + k, m, χ)` with `k` exact secret equations
`[C | I_k] *ᵥ s'`. -/
def leakySecretKRealDist (R : Type*) [CommRing R] [Fintype R] (n m k : ℕ)
    (C : Matrix (Fin k) (Fin n) R) (χ : PMF (Fin m → R)) :
    PMF (Matrix (Fin m) (Fin (n + k)) R × (Fin m → R) × (Fin k → R)) :=
  (unifPMF (Matrix (Fin m) (Fin (n + k)) R)).bind fun A' =>
    (unifPMF (Fin (n + k) → R)).bind fun s' =>
      χ.map fun e => (A', A' *ᵥ s' + e, secretLeakHintMatrix C *ᵥ s')

/-- Random instance distribution of `Plain_R(n + k, m, χ)` with `k` exact secret equations
`[C | I_k] *ᵥ s'`. -/
def leakySecretKUnifDist (R : Type*) [CommRing R] [Fintype R] (n m k : ℕ)
    (C : Matrix (Fin k) (Fin n) R) :
    PMF (Matrix (Fin m) (Fin (n + k)) R × (Fin m → R) × (Fin k → R)) :=
  (unifPMF (Matrix (Fin m) (Fin (n + k)) R)).bind fun A' =>
    (unifPMF (Fin (n + k) → R)).bind fun s' =>
      (unifPMF (Fin m → R)).map fun b => (A', b, secretLeakHintMatrix C *ᵥ s')

/-- Distinguishing advantage of a randomized solver `W` on `Plain_R(n + k, m, χ)` with `k`
leaked secret equations `[C | I_k] *ᵥ s'`. -/
def leakySecretKAdvRand (R : Type*) [CommRing R] [Fintype R] (n m k : ℕ)
    (C : Matrix (Fin k) (Fin n) R) (χ : PMF (Fin m → R))
    (W : Matrix (Fin m) (Fin (n + k)) R × (Fin m → R) × (Fin k → R) → PMF Bool) : ℝ :=
  |((leakySecretKRealDist R n m k C χ).bind W true).toReal -
   ((leakySecretKUnifDist R n m k C).bind W true).toReal|

/-- Distinguishing advantage of a deterministic distinguisher `D` on `Plain_R(n + k, m, χ)`
with `k` leaked secret equations `[C | I_k] *ᵥ s'`. -/
def leakySecretKAdv (R : Type*) [CommRing R] [Fintype R] (n m k : ℕ)
    (C : Matrix (Fin k) (Fin n) R) (χ : PMF (Fin m → R))
    (D : Matrix (Fin m) (Fin (n + k)) R × (Fin m → R) × (Fin k → R) → Bool) : ℝ :=
  leakySecretKAdvRand R n m k C χ (fun x => PMF.pure (D x))

/-- Inductive `k`-equation secret-leakage reduction (`000063` Theorem 5.1):
peels off one row of `[C | I_k]` per step via `secretLeakMatrix`, losing `0` advantage! -/
def secretLeakKRed {R : Type*} [CommRing R] [Fintype R] {n m : ℕ} :
    {k : ℕ} → (C : Matrix (Fin k) (Fin n) R) →
    (Matrix (Fin m) (Fin (n + k)) R × (Fin m → R) × (Fin k → R) → PMF Bool) →
    (Matrix (Fin m) (Fin n) R × (Fin m → R) → PMF Bool)
  | 0, _, W => fun (A, b) => W (A, b, Fin.elim0)
  | k + 1, C, W =>
    let Ctop : Matrix (Fin k) (Fin n) R := fun i => C (Fin.castSucc i)
    let cExt : Fin (n + k) → R := Fin.append (C (Fin.last k)) (fun _ : Fin k => (0 : R))
    let Wprev : Matrix (Fin m) (Fin (n + k)) R × (Fin m → R) × (Fin k → R) → PMF Bool :=
      fun (Aprev, bprev, hprev) =>
        (unifPMF (Fin m → R)).bind fun u =>
          (unifPMF R).bind fun t =>
            W (secretLeakMatrix cExt Aprev u, fun i => bprev i + t * u i,
              Fin.snoc (α := fun _ => R) hprev t)
    secretLeakKRed Ctop Wprev

private theorem secretLeakHintMatrix_snoc {R : Type*} [CommRing R] {n k : ℕ}
    (C : Matrix (Fin (k + 1)) (Fin n) R) (s : Fin (n + k) → R) (t : R) :
    let Ctop : Matrix (Fin k) (Fin n) R := fun i => C (Fin.castSucc i)
    let cExt : Fin (n + k) → R := Fin.append (C (Fin.last k)) (fun _ : Fin k => (0 : R))
    secretLeakHintMatrix C *ᵥ Fin.snoc (α := fun _ => R) s (t - cExt ⬝ᵥ s) =
      Fin.snoc (α := fun _ => R) (secretLeakHintMatrix Ctop *ᵥ s) t := by
  intro Ctop cExt
  have hsumCast : ∀ f : Fin (n + (k + 1)) → R,
      (∑ j : Fin (n + (k + 1)), f j) =
      (∑ j : Fin (n + k), f (Fin.castSucc j)) + f (Fin.last (n + k)) :=
    fun f => Fin.sum_univ_castSucc f
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last, Matrix.mulVec, dotProduct, secretLeakHintMatrix]
    rw [hsumCast]
    change (∑ j : Fin (n + k),
          Fin.append (fun j => C (Fin.last k) j) (Pi.single (Fin.last k) (1 : R)) (Fin.castSucc j) *
            Fin.snoc (α := fun _ => R) s (t - cExt ⬝ᵥ s) (Fin.castSucc j)) +
        Fin.append (fun j => C (Fin.last k) j) (Pi.single (Fin.last k) (1 : R)) (Fin.last (n + k)) *
          Fin.snoc (α := fun _ => R) s (t - cExt ⬝ᵥ s) (Fin.last (n + k)) = t
    rw [Fin.snoc_last]
    have hlast : Fin.append (fun j => C (Fin.last k) j) (Pi.single (Fin.last k) (1 : R)) (Fin.last (n + k)) = 1 := by
      have hidx : (Fin.last (n + k) : Fin (n + (k + 1))) = Fin.natAdd n (Fin.last k) := by
        ext; simp
      rw [hidx, Fin.append_right, Pi.single_eq_same]
    have hprefix :
        (∑ j : Fin (n + k),
          Fin.append (fun j => C (Fin.last k) j) (Pi.single (Fin.last k) (1 : R)) (Fin.castSucc j) *
            Fin.snoc (α := fun _ => R) s (t - cExt ⬝ᵥ s) (Fin.castSucc j)) =
        cExt ⬝ᵥ s := by
      simp only [Fin.snoc_castSucc, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      refine Fin.addCases ?_ ?_ j
      · intro j₀
        have h1 : Fin.castSucc (Fin.castAdd k j₀) = Fin.castAdd (k + 1) j₀ := by ext; simp
        rw [h1, Fin.append_left]
        dsimp only [cExt]
        rw [Fin.append_left]
      · intro j₁
        have h1 : Fin.castSucc (Fin.natAdd n j₁) = Fin.natAdd n (Fin.castSucc j₁) := by
          ext; simp
        rw [h1, Fin.append_right]
        dsimp only [cExt]
        rw [Fin.append_right, Pi.single_eq_of_ne (Fin.castSucc_ne_last j₁)]
    rw [hlast, hprefix]
    ring
  · intro i₀
    simp only [Fin.snoc_castSucc, Matrix.mulVec, dotProduct, secretLeakHintMatrix]
    rw [hsumCast]
    have hlast : Fin.append (fun j => C (Fin.castSucc i₀) j) (Pi.single (Fin.castSucc i₀) (1 : R)) (Fin.last (n + k)) = 0 := by
      have hidx : (Fin.last (n + k) : Fin (n + (k + 1))) = Fin.natAdd n (Fin.last k) := by
        ext; simp
      rw [hidx, Fin.append_right, Pi.single_eq_of_ne (Fin.castSucc_ne_last i₀).symm]
    change (∑ j : Fin (n + k),
          Fin.append (fun j => C (Fin.castSucc i₀) j) (Pi.single (Fin.castSucc i₀) (1 : R)) (Fin.castSucc j) *
            Fin.snoc (α := fun _ => R) s (t - cExt ⬝ᵥ s) (Fin.castSucc j)) +
        Fin.append (fun j => C (Fin.castSucc i₀) j) (Pi.single (Fin.castSucc i₀) (1 : R)) (Fin.last (n + k)) *
          Fin.snoc (α := fun _ => R) s (t - cExt ⬝ᵥ s) (Fin.last (n + k)) =
      ∑ j : Fin (n + k), Fin.append (fun j => Ctop i₀ j) (Pi.single i₀ (1 : R)) j * s j
    rw [hlast, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.snoc_castSucc]
    congr 1
    refine Fin.addCases ?_ ?_ j
    · intro j₀
      have h1 : Fin.castSucc (Fin.castAdd k j₀) = Fin.castAdd (k + 1) j₀ := by ext; simp
      rw [h1, Fin.append_left, Fin.append_left]
    · intro j₁
      have h1 : Fin.castSucc (Fin.natAdd n j₁) = Fin.natAdd n (Fin.castSucc j₁) := by
        ext; simp
      rw [h1, Fin.append_right, Fin.append_right]
      by_cases hji : j₁ = i₀
      · subst hji; simp
      · have hne : Fin.castSucc j₁ ≠ Fin.castSucc i₀ := fun h => hji (Fin.castSucc_injective k h)
        simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hne]

private theorem secret_leak_k_unknowns_step (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (n m k : ℕ) (C : Matrix (Fin (k + 1)) (Fin n) R) (χ : PMF (Fin m → R))
    (W : Matrix (Fin m) (Fin (n + (k + 1))) R × (Fin m → R) × (Fin (k + 1) → R) → PMF Bool) :
    let Ctop : Matrix (Fin k) (Fin n) R := fun i => C (Fin.castSucc i)
    let cExt : Fin (n + k) → R := Fin.append (C (Fin.last k)) (fun _ : Fin k => (0 : R))
    let Wprev : Matrix (Fin m) (Fin (n + k)) R × (Fin m → R) × (Fin k → R) → PMF Bool :=
      fun (Aprev, bprev, hprev) =>
        (unifPMF (Fin m → R)).bind fun u =>
          (unifPMF R).bind fun t =>
            W (secretLeakMatrix cExt Aprev u, fun i => bprev i + t * u i,
              Fin.snoc (α := fun _ => R) hprev t)
    leakySecretKAdvRand R n m (k + 1) C χ W = leakySecretKAdvRand R n m k Ctop χ Wprev := by
  intro Ctop cExt Wprev
  have hAunif : (prodPMF (unifPMF (Matrix (Fin m) (Fin (n + k)) R)) (unifPMF (Fin m → R))).map
      (fun Au => secretLeakMatrix cExt Au.1 Au.2) =
      unifPMF (Matrix (Fin m) (Fin (n + (k + 1))) R) := by
    rw [prodPMF_unif]
    exact unifPMF_map_bijective _ (secretLeakMatrix_bijective cExt)
  have hsunif : (prodPMF (unifPMF (Fin (n + k) → R)) (unifPMF R)).map
      (fun st => Fin.snoc (α := fun _ => R) st.1 (st.2 - cExt ⬝ᵥ st.1)) =
      unifPMF (Fin (n + (k + 1)) → R) := by
    rw [prodPMF_unif]
    exact unifPMF_map_bijective _ (secretLeakSecret_bijective cExt)
  have hreal :
      (leakySecretKRealDist R n m k Ctop χ).bind Wprev =
      (leakySecretKRealDist R n m (k + 1) C χ).bind W := by
    rw [leakySecretKRealDist, leakySecretKRealDist, ← hAunif, ← hsunif]
    simp only [Wprev, prodPMF, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun A => ?_)
    have h1 :
        ((unifPMF (Fin (n + k) → R)).bind fun s =>
          χ.bind fun e =>
            (unifPMF (Fin m → R)).bind fun u =>
              (unifPMF R).bind fun t =>
                W (secretLeakMatrix cExt A u, fun i => (A *ᵥ s + e) i + t * u i,
                  Fin.snoc (α := fun _ => R) (secretLeakHintMatrix Ctop *ᵥ s) t)) =
        ((unifPMF (Fin (n + k) → R)).bind fun s =>
          (unifPMF (Fin m → R)).bind fun u =>
            χ.bind fun e =>
              (unifPMF R).bind fun t =>
                W (secretLeakMatrix cExt A u, fun i => (A *ᵥ s + e) i + t * u i,
                  Fin.snoc (α := fun _ => R) (secretLeakHintMatrix Ctop *ᵥ s) t)) := by
      refine congrArg _ (funext fun s => ?_)
      exact PMF.bind_comm χ (unifPMF (Fin m → R)) _
    rw [h1, PMF.bind_comm (unifPMF (Fin (n + k) → R)) (unifPMF (Fin m → R))]
    refine congrArg _ (funext fun u => ?_)
    refine congrArg _ (funext fun s => ?_)
    rw [PMF.bind_comm χ (unifPMF R)]
    refine congrArg _ (funext fun t => ?_)
    refine congrArg _ (funext fun e => ?_)
    rw [secretLeakMatrix_mulVec, secretLeakHintMatrix_snoc]
    congr 1
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    simp only [Pi.add_apply]
    ring
  have hunif :
      (leakySecretKUnifDist R n m k Ctop).bind Wprev =
      (leakySecretKUnifDist R n m (k + 1) C).bind W := by
    rw [leakySecretKUnifDist, leakySecretKUnifDist, ← hAunif, ← hsunif]
    simp only [Wprev, prodPMF, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun A => ?_)
    have h1 :
        ((unifPMF (Fin (n + k) → R)).bind fun s =>
          (unifPMF (Fin m → R)).bind fun b =>
            (unifPMF (Fin m → R)).bind fun u =>
              (unifPMF R).bind fun t =>
                W (secretLeakMatrix cExt A u, fun i => b i + t * u i,
                  Fin.snoc (α := fun _ => R) (secretLeakHintMatrix Ctop *ᵥ s) t)) =
        ((unifPMF (Fin m → R)).bind fun u =>
          (unifPMF (Fin (n + k) → R)).bind fun s =>
            (unifPMF R).bind fun t =>
              (unifPMF (Fin m → R)).bind fun b =>
                W (secretLeakMatrix cExt A u, fun i => b i + t * u i,
                  Fin.snoc (α := fun _ => R) (secretLeakHintMatrix Ctop *ᵥ s) t)) := by
      have hcommB : ∀ s : Fin (n + k) → R,
          ((unifPMF (Fin m → R)).bind fun b =>
            (unifPMF (Fin m → R)).bind fun u =>
              (unifPMF R).bind fun t =>
                W (secretLeakMatrix cExt A u, fun i => b i + t * u i,
                  Fin.snoc (α := fun _ => R) (secretLeakHintMatrix Ctop *ᵥ s) t)) =
          ((unifPMF (Fin m → R)).bind fun u =>
            (unifPMF R).bind fun t =>
              (unifPMF (Fin m → R)).bind fun b =>
                W (secretLeakMatrix cExt A u, fun i => b i + t * u i,
                  Fin.snoc (α := fun _ => R) (secretLeakHintMatrix Ctop *ᵥ s) t)) := by
        intro s
        rw [PMF.bind_comm (unifPMF (Fin m → R)) (unifPMF (Fin m → R))]
        refine congrArg _ (funext fun u => ?_)
        exact PMF.bind_comm (unifPMF (Fin m → R)) (unifPMF R) _
      simp_rw [hcommB]
      exact PMF.bind_comm (unifPMF (Fin (n + k) → R)) (unifPMF (Fin m → R)) _
    rw [h1]
    refine congrArg _ (funext fun u => ?_)
    refine congrArg _ (funext fun s => ?_)
    refine congrArg _ (funext fun t => ?_)
    have hsnoc := secretLeakHintMatrix_snoc C s t
    change ((unifPMF (Fin m → R)).bind fun b =>
        W (secretLeakMatrix cExt A u, fun i => b i + t * u i,
          Fin.snoc (α := fun _ => R) (secretLeakHintMatrix Ctop *ᵥ s) t)) =
      ((unifPMF (Fin m → R)).bind fun b =>
        W (secretLeakMatrix cExt A u, b,
          secretLeakHintMatrix C *ᵥ Fin.snoc (α := fun _ => R) s (t - cExt ⬝ᵥ s)))
    rw [hsnoc]
    have hbshift : (unifPMF (Fin m → R)).map (fun b : Fin m → R => b + fun i => t * u i) =
        unifPMF (Fin m → R) := unifPMF_map_add_right _
    conv_rhs => rw [← hbshift, PMF.bind_map]
    rfl
  unfold leakySecretKAdvRand
  rw [hreal, hunif]

/-- **Leaked `k` Linear Equations on the Secret Cost `k` Unknowns with ZERO Advantage Loss (`000063` Theorem 5.1)**:
For any finite commutative ring `R`, any `k × n` matrix `C` defining `k` linearly independent
secret equations `[C | I_k] *ᵥ s'`, and ANY error distribution `χ`, `k`-step induction on
`secret_leak_one_unknown_pmf` reduces `Plain_R(n, m, χ)` to `Plain_R(n + k, m, χ)` with exact
secret hints `[C | I_k] *ᵥ s'` and **EXACTLY ZERO advantage loss**:
  `leakySecretKAdv R n m k C χ D = plainAdvRand R n m χ (secretLeakKRed C (fun x => PMF.pure (D x)))`! -/
theorem secret_leak_k_unknowns_pmf (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (n m k : ℕ) (C : Matrix (Fin k) (Fin n) R) (χ : PMF (Fin m → R))
    (D : Matrix (Fin m) (Fin (n + k)) R × (Fin m → R) × (Fin k → R) → Bool) :
    leakySecretKAdv R n m k C χ D =
      plainAdvRand R n m χ (secretLeakKRed C (fun x => PMF.pure (D x))) := by
  suffices hgen : ∀ (k : ℕ) (C : Matrix (Fin k) (Fin n) R)
      (W : Matrix (Fin m) (Fin (n + k)) R × (Fin m → R) × (Fin k → R) → PMF Bool),
      leakySecretKAdvRand R n m k C χ W = plainAdvRand R n m χ (secretLeakKRed C W) from
    hgen k C (fun x => PMF.pure (D x))
  intro k
  induction k with
  | zero =>
    intro C W
    have hreal :
        (leakySecretKRealDist R n m 0 C χ).bind W =
        (noisyDist (unifPMF (Matrix (Fin m) (Fin n) R)) (unifPMF (Fin n → R)) χ).bind
          (secretLeakKRed C W) := by
      unfold leakySecretKRealDist noisyDist secretLeakKRed
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      refine congrArg _ (funext fun A => ?_)
      refine congrArg _ (funext fun s => ?_)
      refine congrArg _ (funext fun e => ?_)
      congr 1; refine Prod.ext rfl (Prod.ext rfl ?_)
      exact Subsingleton.elim _ _
    have hunif :
        (leakySecretKUnifDist R n m 0 C).bind W =
        (unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) R))).bind (secretLeakKRed C W) := by
      unfold leakySecretKUnifDist unifInstanceDist secretLeakKRed
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      refine congrArg _ (funext fun A => ?_)
      have hconst : ∀ s : Fin n → R,
          ((unifPMF (Fin m → R)).bind fun b => W (A, b, secretLeakHintMatrix C *ᵥ s)) =
          ((unifPMF (Fin m → R)).bind fun b => W (A, b, Fin.elim0)) := by
        intro s
        refine congrArg _ (funext fun b => ?_)
        congr 1; refine Prod.ext rfl (Prod.ext rfl ?_)
        exact Subsingleton.elim _ _
      exact (congrArg _ (funext hconst)).trans (PMF.bind_const _ _)
    unfold leakySecretKAdvRand plainAdvRand noisyAdvRand
    rw [hreal, hunif]
  | succ k ih =>
    intro C W
    rw [secret_leak_k_unknowns_step R n m k C χ W]
    exact ih _ _

/-! ### 4. Leaked Linear Equations on the Error over a Finite Field (`000063` Thm 5.2) -/

/-- Real instance distribution of `Plain_F(n, m, χ)` together with error hint `Z *ᵥ e`. -/
def leakyErrorRealDist (F : Type*) [CommRing F] [Fintype F] (n m k : ℕ)
    (Z : Matrix (Fin k) (Fin m) F) (χ : PMF (Fin m → F)) :
    PMF (Matrix (Fin m) (Fin n) F × (Fin m → F) × (Fin k → F)) :=
  (unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
    (unifPMF (Fin n → F)).bind fun s =>
      χ.map fun e => (A, A *ᵥ s + e, Z *ᵥ e)

/-- Random instance distribution of `Plain_F(n, m, χ)` together with error hint `Z *ᵥ e`. -/
def leakyErrorUnifDist (F : Type*) [CommRing F] [Fintype F] (n m k : ℕ)
    (Z : Matrix (Fin k) (Fin m) F) (χ : PMF (Fin m → F)) :
    PMF (Matrix (Fin m) (Fin n) F × (Fin m → F) × (Fin k → F)) :=
  (unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
    (unifPMF (Fin m → F)).bind fun b =>
      χ.map fun e => (A, b, Z *ᵥ e)

/-- Distinguishing advantage on `Plain_F(n, m, χ)` with leaked error equations `Z *ᵥ e`. -/
def leakyErrorAdv (F : Type*) [CommRing F] [Fintype F] (n m k : ℕ)
    (Z : Matrix (Fin k) (Fin m) F) (χ : PMF (Fin m → F))
    (D : Matrix (Fin m) (Fin n) F × (Fin m → F) × (Fin k → F) → Bool) : ℝ :=
  |((leakyErrorRealDist F n m k Z χ).map D true).toReal -
   ((leakyErrorUnifDist F n m k Z χ).map D true).toReal|

/-- Kernel type `ker(Z) = { v : Fin m → F // Z *ᵥ v = 0 }`. -/
abbrev KerVec {F : Type*} [CommRing F] {k m : ℕ} (Z : Matrix (Fin k) (Fin m) F) :=
  { v : Fin m → F // Z *ᵥ v = 0 }

instance {F : Type*} [CommRing F] {k m : ℕ} (Z : Matrix (Fin k) (Fin m) F) :
    Nonempty (KerVec Z) :=
  ⟨⟨0, Matrix.mulVec_zero Z⟩⟩

/-- Matrix whose `k` columns are elements of `ker(Z)`. -/
def kerColsToMatrix {F : Type*} [CommRing F] {k m : ℕ} {Z : Matrix (Fin k) (Fin m) F}
    (V_cols : Fin k → KerVec Z) : Matrix (Fin m) (Fin k) F :=
  fun i j => (V_cols j).1 i

private theorem Z_mul_kerColsToMatrix {F : Type*} [CommRing F] {k m : ℕ}
    {Z : Matrix (Fin k) (Fin m) F} (V_cols : Fin k → KerVec Z) :
    Z * kerColsToMatrix V_cols = 0 := by
  ext r j
  simp only [Matrix.mul_apply, kerColsToMatrix, Matrix.zero_apply]
  have hv := congrFun (V_cols j).2 r
  simpa [Matrix.mulVec, dotProduct] using hv

/-- Single-guess oracle reduction `W_y^D` for `000063` Theorem 5.2 (`NoiseHints`):
draws `V ∈ F^{m × k}` with uniform columns in `ker(Z)` and calls
`D(A + V Z A, b + V (Z b - y), y)`. -/
def errorLeakGuessRed {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n m k : ℕ}
    (Z : Matrix (Fin k) (Fin m) F) (y : Fin k → F)
    (D : Matrix (Fin m) (Fin n) F × (Fin m → F) × (Fin k → F) → Bool) :
    Matrix (Fin m) (Fin n) F × (Fin m → F) → PMF Bool :=
  fun (A, b) =>
    (unifPMF (Fin k → KerVec Z)).map fun V_cols =>
      let V := kerColsToMatrix V_cols
      D (A + V * (Z * A), b + V *ᵥ (Z *ᵥ b - y), y)

/-- Single randomized reduction for `000063` Theorem 5.2: draws `y ← U(F^k)`, runs
`errorLeakGuessRed Z y D`, and XORs with sign bit `σ y` so all guesses add constructively. -/
def errorLeakRandRed {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n m k : ℕ}
    (Z : Matrix (Fin k) (Fin m) F) (σ : (Fin k → F) → Bool)
    (D : Matrix (Fin m) (Fin n) F × (Fin m → F) × (Fin k → F) → Bool) :
    Matrix (Fin m) (Fin n) F × (Fin m → F) → PMF Bool :=
  fun x =>
    (unifPMF (Fin k → F)).bind fun y =>
      (errorLeakGuessRed Z y D x).map fun bit => xor (σ y) bit

private theorem one_add_VZ_mul_one_sub_VZ {F : Type*} [CommRing F] {k m : ℕ}
    {Z : Matrix (Fin k) (Fin m) F} (V_cols : Fin k → KerVec Z) :
    (1 + kerColsToMatrix V_cols * Z) * (1 - kerColsToMatrix V_cols * Z) = 1 ∧
    (1 - kerColsToMatrix V_cols * Z) * (1 + kerColsToMatrix V_cols * Z) = 1 := by
  set V := kerColsToMatrix V_cols
  have hZV : Z * V = 0 := Z_mul_kerColsToMatrix V_cols
  have hsq : (V * Z) * (V * Z) = 0 := by
    calc (V * Z) * (V * Z) = V * ((Z * V) * Z) := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hZV, Matrix.zero_mul, Matrix.mul_zero]
  constructor
  · calc (1 + V * Z) * (1 - V * Z)
        = 1 - V * Z + V * Z - (V * Z) * (V * Z) := by noncomm_ring
      _ = 1 := by rw [hsq]; abel
  · calc (1 - V * Z) * (1 + V * Z)
        = 1 + V * Z - V * Z - (V * Z) * (V * Z) := by noncomm_ring
      _ = 1 := by rw [hsq]; abel

private theorem add_VZA_bijective {F : Type*} [CommRing F] {k m n : ℕ}
    {Z : Matrix (Fin k) (Fin m) F} (V_cols : Fin k → KerVec Z) :
    Function.Bijective (fun A : Matrix (Fin m) (Fin n) F =>
      A + kerColsToMatrix V_cols * (Z * A)) := by
  set V := kerColsToMatrix V_cols
  have ⟨h1, h2⟩ := one_add_VZ_mul_one_sub_VZ V_cols
  have heq : (fun A : Matrix (Fin m) (Fin n) F => A + V * (Z * A)) =
      (fun A => (1 + V * Z) * A) := by
    funext A
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [heq]
  exact Function.bijective_iff_has_inverse.mpr ⟨fun B => (1 - V * Z) * B,
    fun A => by dsimp only; rw [← Matrix.mul_assoc, h2, Matrix.one_mul],
    fun B => by dsimp only; rw [← Matrix.mul_assoc, h1, Matrix.one_mul]⟩

private theorem add_VZb_sub_bijective {F : Type*} [CommRing F] {k m : ℕ}
    {Z : Matrix (Fin k) (Fin m) F} (V_cols : Fin k → KerVec Z) (y : Fin k → F) :
    Function.Bijective (fun b : Fin m → F => b + kerColsToMatrix V_cols *ᵥ (Z *ᵥ b - y)) := by
  set V := kerColsToMatrix V_cols
  have ⟨h1, h2⟩ := one_add_VZ_mul_one_sub_VZ V_cols
  have heq : (fun b : Fin m → F => b + V *ᵥ (Z *ᵥ b - y)) =
      (fun b => (1 + V * Z) *ᵥ b - V *ᵥ y) := by
    funext b
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    abel
  rw [heq]
  exact Function.bijective_iff_has_inverse.mpr ⟨fun b' => (1 - V * Z) *ᵥ (b' + V *ᵥ y),
    fun b => by
      dsimp only
      rw [sub_add_cancel, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec],
    fun b' => by
      dsimp only
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, add_sub_cancel_right]⟩

/-- When `d : Fin k → F` is nonzero over a field `F`, `V_cols ↦ (kerColsToMatrix V_cols) *ᵥ d`
pushes `unifPMF (Fin k → KerVec Z)` identically to `unifPMF (KerVec Z)`. -/
private theorem kerColsToMatrix_mulVec_unif {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m : ℕ} {Z : Matrix (Fin k) (Fin m) F} {d : Fin k → F} (hd : d ≠ 0) :
    (unifPMF (Fin k → KerVec Z)).map
      (fun V_cols => (⟨kerColsToMatrix V_cols *ᵥ d, by
        rw [Matrix.mulVec_mulVec, Z_mul_kerColsToMatrix, Matrix.zero_mulVec]⟩ : KerVec Z)) =
    unifPMF (KerVec Z) := by
  let _ : AddGroup (KerVec Z) :=
    (LinearMap.ker (Matrix.mulVecLin Z)).toAddSubgroup.toAddGroup
  have hzero : (0 : KerVec Z).1 = 0 := rfl
  have hadd : ∀ x y : KerVec Z, (x + y).1 = x.1 + y.1 := fun _ _ => rfl
  let φ : (Fin k → KerVec Z) →+ KerVec Z :=
    { toFun := fun V_cols =>
        ⟨kerColsToMatrix V_cols *ᵥ d, by
          rw [Matrix.mulVec_mulVec, Z_mul_kerColsToMatrix, Matrix.zero_mulVec]⟩
      map_zero' := by
        apply Subtype.ext
        ext i
        simp [kerColsToMatrix, Matrix.mulVec, dotProduct, hzero]
      map_add' := fun V₁ V₂ => by
        apply Subtype.ext
        ext i
        simp only [kerColsToMatrix, Matrix.mulVec, dotProduct, Pi.add_apply, hadd]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring }
  have hsurj : Function.Surjective φ := by
    have hex : ∃ j₀ : Fin k, d j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hd (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    intro v
    let vScaled : KerVec Z :=
      ⟨(d j₀)⁻¹ • v.1, by rw [Matrix.mulVec_smul, v.2, smul_zero]⟩
    refine ⟨fun j => if j = j₀ then vScaled else 0, ?_⟩
    apply Subtype.ext
    ext i
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, kerColsToMatrix, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j₀]
    · simp only [↓reduceIte, vScaled, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm, mul_inv_cancel_left₀ hj₀]
    · intro j _ hj
      simp [hj, hzero]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  exact unifPMF_map_surjective_addMonoidHom φ hsurj

/-- When `Z * A` is surjective onto `F^k`, `(s, v) ↦ A *ᵥ s + v.1` pushes
`U(F^n) × U(ker Z)` identically to `U(F^m)`. -/
private theorem surj_ZA_masks_uniform {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n m k : ℕ} {Z : Matrix (Fin k) (Fin m) F} {A : Matrix (Fin m) (Fin n) F}
    (hZA : Function.Surjective (Matrix.mulVec (Z * A))) :
    (prodPMF (unifPMF (Fin n → F)) (unifPMF (KerVec Z))).map (fun sv => A *ᵥ sv.1 + sv.2.1) =
      unifPMF (Fin m → F) := by
  let _ : AddGroup (KerVec Z) :=
    (LinearMap.ker (Matrix.mulVecLin Z)).toAddSubgroup.toAddGroup
  rw [prodPMF_unif]
  let φ : ((Fin n → F) × KerVec Z) →+ (Fin m → F) :=
    { toFun := fun sv => A *ᵥ sv.1 + sv.2.1
      map_zero' := by simp [Matrix.mulVec_zero]; rfl
      map_add' := fun x y => by
        change A *ᵥ (x.1 + y.1) + (x.2.1 + y.2.1) = (A *ᵥ x.1 + x.2.1) + (A *ᵥ y.1 + y.2.1)
        rw [Matrix.mulVec_add]
        abel }
  have hsurj : Function.Surjective φ := by
    intro w
    rcases hZA (Z *ᵥ w) with ⟨s, hs⟩
    have hv : Z *ᵥ (w - A *ᵥ s) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hs, sub_self]
    refine ⟨(s, ⟨w - A *ᵥ s, hv⟩), ?_⟩
    change A *ᵥ s + (w - A *ᵥ s) = w
    abel
  exact unifPMF_map_surjective_addMonoidHom φ hsurj

/-- Over a field `F`, a non-surjective matrix `M : Matrix (Fin k) (Fin n) F` admits a nonzero
left-kernel vector `u : Fin k → F` with `u ᵥ* M = 0`. -/
private theorem exists_left_ker_of_not_surj {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (hns : ¬ Function.Surjective (Matrix.mulVec M)) :
    ∃ u : Fin k → F, u ≠ 0 ∧ u ᵥ* M = 0 := by
  let W : Submodule F (Fin k → F) := LinearMap.range (Matrix.mulVecLin M)
  have hWne : W ≠ ⊤ := by
    intro htop
    apply hns
    intro y
    have hy : y ∈ W := htop ▸ Submodule.mem_top
    rcases hy with ⟨x, hx⟩
    exact ⟨x, by simpa [Matrix.mulVecLin_apply] using hx⟩
  rcases Submodule.exists_isCompl W with ⟨W', hcompl⟩
  have hW'ne : W' ≠ ⊥ := by
    intro hbot
    rw [hbot] at hcompl
    exact hWne (by simpa using hcompl.sup_eq_top)
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hW'ne with ⟨w₀, hw₀mem, hw₀ne⟩
  have hex : ∃ i₀ : Fin k, w₀ i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw₀ne (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  let proj : (Fin k → F) →ₗ[F] W' := Submodule.projectionOnto W' W hcompl.symm
  let eval : W' →ₗ[F] F :=
    { toFun := fun v => v.1 i₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let φ : (Fin k → F) →ₗ[F] F := eval.comp proj
  let u : Fin k → F := fun i => φ (Pi.single i 1)
  have hφ_eq : ∀ y : Fin k → F, φ y = u ⬝ᵥ y := by
    intro y
    have hy : y = ∑ i : Fin k, y i • Pi.single i (1 : F) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, u]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hu_ne : u ≠ 0 := by
    intro hu0
    have h1 : φ w₀ = 0 := by rw [hφ_eq, hu0, zero_dotProduct]
    have hproj : proj w₀ = ⟨w₀, hw₀mem⟩ :=
      Submodule.projectionOnto_apply_left hcompl.symm ⟨w₀, hw₀mem⟩
    have h2 : φ w₀ = w₀ i₀ := by simp [φ, eval, hproj]
    exact hi₀ (h2.symm.trans h1)
  have huM : u ᵥ* M = 0 := by
    ext j
    have hcol : (u ᵥ* M) j = u ⬝ᵥ (M *ᵥ Pi.single j 1) := by
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj']
      · intro hn; exact absurd (Finset.mem_univ j) hn
    rw [hcol, ← hφ_eq]
    have hmem : M *ᵥ Pi.single j 1 ∈ W := ⟨Pi.single j 1, rfl⟩
    have hproj0 : proj (M *ᵥ Pi.single j 1) = 0 :=
      Submodule.projectionOnto_apply_right hcompl.symm ⟨M *ᵥ Pi.single j 1, hmem⟩
    change eval (proj (M *ᵥ Pi.single j 1)) = 0
    rw [hproj0, map_zero]
  exact ⟨u, hu_ne, huM⟩

/-- Over a finite field `F`, for any surjective `Z : Matrix (Fin k) (Fin m) F`, a uniform
matrix `A : Matrix (Fin m) (Fin n) F` fails to make `Z * A` surjective with probability at most
`(|F|^k - 1) / |F|^n` (`000063` Theorem 5.2 exact rank-deficiency bound). -/
theorem prob_not_surj_ZA_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n m k : ℕ}
    (Z : Matrix (Fin k) (Fin m) F) (hZ : Function.Surjective (Matrix.mulVec Z)) :
    ∑ A : Matrix (Fin m) (Fin n) F,
        (unifPMF (Matrix (Fin m) (Fin n) F) A).toReal *
          @ite ℝ (¬ Function.Surjective (Matrix.mulVec (Z * A))) (Classical.propDecidable _) 1 0 ≤
      ((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n) := by
  classical
  let mulZ : Matrix (Fin m) (Fin n) F →+ Matrix (Fin k) (Fin n) F :=
    { toFun := fun A => Z * A
      map_zero' := Matrix.mul_zero Z
      map_add' := Matrix.mul_add Z }
  have hmulZ_surj : Function.Surjective mulZ := by
    intro M
    have hcol : ∀ j : Fin n, ∃ a : Fin m → F, Z *ᵥ a = fun i => M i j := fun j => hZ (fun i => M i j)
    choose a ha using hcol
    refine ⟨Matrix.of (fun r j => a j r), ?_⟩
    ext i j
    have hij := congrFun (ha j) i
    change (Z * Matrix.of (fun r j => a j r)) i j = M i j
    rw [Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct] using hij
  have hpush : (unifPMF (Matrix (Fin m) (Fin n) F)).map (fun A => Z * A) =
      unifPMF (Matrix (Fin k) (Fin n) F) :=
    unifPMF_map_surjective_addMonoidHom mulZ hmulZ_surj
  have hsumEq :
      (∑ A : Matrix (Fin m) (Fin n) F,
        (unifPMF (Matrix (Fin m) (Fin n) F) A).toReal *
          (if ¬ Function.Surjective (Matrix.mulVec (Z * A)) then (1 : ℝ) else 0)) =
      ∑ M : Matrix (Fin k) (Fin n) F,
        (unifPMF (Matrix (Fin k) (Fin n) F) M).toReal *
          (if ¬ Function.Surjective (Matrix.mulVec M) then (1 : ℝ) else 0) := by
    have h1 := pmf_map_pure_bool_toReal (unifPMF (Matrix (Fin m) (Fin n) F))
      (fun A => decide (¬ Function.Surjective (Matrix.mulVec (Z * A))))
    have h2 := pmf_map_pure_bool_toReal (unifPMF (Matrix (Fin k) (Fin n) F))
      (fun M => decide (¬ Function.Surjective (Matrix.mulVec M)))
    have hmapEq :
        ((unifPMF (Matrix (Fin m) (Fin n) F)).map
          (fun A => decide (¬ Function.Surjective (Matrix.mulVec (Z * A))))) =
        ((unifPMF (Matrix (Fin k) (Fin n) F)).map
          (fun M => decide (¬ Function.Surjective (Matrix.mulVec M)))) := by
      rw [← hpush, PMF.map_comp]
      rfl
    have heq := congrArg (fun p : PMF Bool => (p true).toReal) hmapEq
    rw [h1, h2] at heq
    simpa [decide_eq_true_eq] using heq
  have hsumEq' :
      (∑ A : Matrix (Fin m) (Fin n) F,
        (unifPMF (Matrix (Fin m) (Fin n) F) A).toReal *
          @ite ℝ (¬ Function.Surjective (Matrix.mulVec (Z * A))) (Classical.propDecidable _) 1 0) =
      ∑ M : Matrix (Fin k) (Fin n) F,
        (unifPMF (Matrix (Fin k) (Fin n) F) M).toReal *
          (if ¬ Function.Surjective (Matrix.mulVec M) then (1 : ℝ) else 0) := by
    rw [← hsumEq]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h : ¬ Function.Surjective (Matrix.mulVec (Z * A))
    · simp [h]
    · simp [h]
  rw [hsumEq']
  have hpt : ∀ M : Matrix (Fin k) (Fin n) F,
      (if ¬ Function.Surjective (Matrix.mulVec M) then (1 : ℝ) else 0) ≤
        ∑ u ∈ Finset.univ.erase (0 : Fin k → F), (if u ᵥ* M = 0 then (1 : ℝ) else 0) := by
    intro M
    by_cases hns : ¬ Function.Surjective (Matrix.mulVec M)
    · rw [ite_eq_left hns]
      rcases exists_left_ker_of_not_surj M hns with ⟨u₀, hu₀ne, hu₀M⟩
      have hmem : u₀ ∈ Finset.univ.erase (0 : Fin k → F) :=
        Finset.mem_erase.mpr ⟨hu₀ne, Finset.mem_univ _⟩
      calc (1 : ℝ) = (if u₀ ᵥ* M = 0 then (1 : ℝ) else 0) := by rw [ite_eq_left hu₀M]
        _ ≤ ∑ u ∈ Finset.univ.erase (0 : Fin k → F), (if u ᵥ* M = 0 then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun u : Fin k → F => if u ᵥ* M = 0 then (1 : ℝ) else 0)
            (fun u _ => by split_ifs <;> norm_num) hmem
    · rw [ite_eq_right hns]
      exact Finset.sum_nonneg fun u _ => by split_ifs <;> norm_num
  have hperU : ∀ u : Fin k → F, u ≠ 0 →
      (∑ M : Matrix (Fin k) (Fin n) F,
        (unifPMF (Matrix (Fin k) (Fin n) F) M).toReal * (if u ᵥ* M = 0 then (1 : ℝ) else 0)) =
      ((Fintype.card F : ℝ) ^ n)⁻¹ := by
    intro u hu
    let ψ : Matrix (Fin k) (Fin n) F →+ (Fin n → F) :=
      { toFun := fun M => u ᵥ* M
        map_zero' := Matrix.vecMul_zero u
        map_add' := fun M₁ M₂ => Matrix.vecMul_add M₁ M₂ u }
    have hψ_surj : Function.Surjective ψ := by
      have hex : ∃ i₀ : Fin k, u i₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hu (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      intro w
      refine ⟨fun i j => if i = i₀ then (u i₀)⁻¹ * w j else 0, ?_⟩
      ext j
      simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.vecMul, dotProduct]
      rw [Finset.sum_eq_single i₀]
      · simp only [↓reduceIte]
        rw [mul_inv_cancel_left₀ hi₀]
      · intro i _ hi; simp [hi]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    have hmapU : (unifPMF (Matrix (Fin k) (Fin n) F)).map (fun M => u ᵥ* M) =
        unifPMF (Fin n → F) := unifPMF_map_surjective_addMonoidHom ψ hψ_surj
    have h0 := congrArg (fun p : PMF (Fin n → F) => (p 0).toReal) hmapU
    rw [unifPMF_toReal, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h0
    rw [← h0]
    have hlhs : ((unifPMF (Matrix (Fin k) (Fin n) F)).map (fun M => u ᵥ* M) 0).toReal =
        ∑ M : Matrix (Fin k) (Fin n) F,
          (unifPMF (Matrix (Fin k) (Fin n) F) M).toReal * (if u ᵥ* M = 0 then (1 : ℝ) else 0) := by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun M _ => ?_
        by_cases hM : u ᵥ* M = 0
        · simp [hM]
        · simp [hM, eq_comm]
      · intro M _
        split_ifs
        · exact pmf_ne_top _ _
        · exact ENNReal.zero_ne_top
    rw [hlhs]
  calc
    ∑ M : Matrix (Fin k) (Fin n) F,
        (unifPMF (Matrix (Fin k) (Fin n) F) M).toReal *
          (if ¬ Function.Surjective (Matrix.mulVec M) then (1 : ℝ) else 0)
      ≤ ∑ M : Matrix (Fin k) (Fin n) F,
          (unifPMF (Matrix (Fin k) (Fin n) F) M).toReal *
            ∑ u ∈ Finset.univ.erase (0 : Fin k → F), (if u ᵥ* M = 0 then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun M _ =>
          mul_le_mul_of_nonneg_left (hpt M) (pmf_toReal_nonneg _ _)
    _ = ∑ u ∈ Finset.univ.erase (0 : Fin k → F),
          ∑ M : Matrix (Fin k) (Fin n) F,
            (unifPMF (Matrix (Fin k) (Fin n) F) M).toReal * (if u ᵥ* M = 0 then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ _u ∈ Finset.univ.erase (0 : Fin k → F), ((Fintype.card F : ℝ) ^ n)⁻¹ := by
        refine Finset.sum_congr rfl fun u hu => hperU u (Finset.mem_erase.mp hu).1
    _ = ((Finset.univ.erase (0 : Fin k → F)).card : ℝ) * ((Fintype.card F : ℝ) ^ n)⁻¹ := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n) := by
        rw [div_eq_mul_inv]
        congr 1
        have hcardEq : (Finset.univ.erase (0 : Fin k → F)).card = Fintype.card F ^ k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin]
        have hge1 : 1 ≤ Fintype.card F ^ k := one_le_pow₀ (Nat.succ_le_of_lt Fintype.card_pos)
        rw [hcardEq, Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one]

/-- Per-hint/per-error gap for `error_leak_field_pmf`. -/
private def leakyErrorGap {F : Type*} [CommRing F] [Fintype F] {n m k : ℕ}
    (D : Matrix (Fin m) (Fin n) F × (Fin m → F) × (Fin k → F) → Bool)
    (y : Fin k → F) (e : Fin m → F) : ℝ :=
  (((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
      (unifPMF (Fin n → F)).map fun s => D (A, A *ᵥ s + e, y)) true).toReal -
  (((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
      (unifPMF (Fin m → F)).map fun b => D (A, b, y)) true).toReal

/-- Key single-guess estimate for `000063` Theorem 5.2: for every guess `y : Fin k → F`, the
signed distinguishing gap of `errorLeakGuessRed Z y D` is within `(|F|^k - 1) / |F|^n` of
`∑_{e : Z *ᵥ e = y} χ(e) · gap(y, e)`. -/
private theorem errorLeakGuessRed_signed_gap {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n m k : ℕ} (Z : Matrix (Fin k) (Fin m) F) (hZ : Function.Surjective (Matrix.mulVec Z))
    (χ : PMF (Fin m → F))
    (D : Matrix (Fin m) (Fin n) F × (Fin m → F) × (Fin k → F) → Bool)
    (y : Fin k → F) :
    let pReal := ((noisyDist (unifPMF (Matrix (Fin m) (Fin n) F)) (unifPMF (Fin n → F)) χ).bind
      (errorLeakGuessRed Z y D) true).toReal
    let pUnif := ((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) F))).bind
      (errorLeakGuessRed Z y D) true).toReal
    |(pReal - pUnif) -
      ∑ e : Fin m → F, if Z *ᵥ e = y then (χ e).toReal * leakyErrorGap D y e else 0| ≤
      ((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n) := by
  classical
  intro pReal pUnif
  -- 1. Random side: for every `V_cols`, `(A, b) ↦ (A + V Z A, b + V(Z b - y))` is a bijection.
  have hunifEq :
      (unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) F))).bind (errorLeakGuessRed Z y D) =
      ((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
        (unifPMF (Fin m → F)).map fun b => D (A, b, y)) := by
    simp only [unifInstanceDist, errorLeakGuessRed, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm (unifPMF (Matrix (Fin m) (Fin n) F))]
    have hstep1 :
        ((unifPMF (Fin m → F)).bind fun b =>
          (unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
            (unifPMF (Fin k → KerVec Z)).map fun V_cols =>
              D (A + kerColsToMatrix V_cols * (Z * A), b + kerColsToMatrix V_cols *ᵥ (Z *ᵥ b - y), y)) =
        ((unifPMF (Fin k → KerVec Z)).bind fun V_cols =>
          (unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
            (unifPMF (Fin m → F)).map fun b =>
              D (A + kerColsToMatrix V_cols * (Z * A), b + kerColsToMatrix V_cols *ᵥ (Z *ᵥ b - y), y)) := by
      have hcommA : ∀ b : Fin m → F,
          ((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
            (unifPMF (Fin k → KerVec Z)).map fun V_cols =>
              D (A + kerColsToMatrix V_cols * (Z * A), b + kerColsToMatrix V_cols *ᵥ (Z *ᵥ b - y), y)) =
          ((unifPMF (Fin k → KerVec Z)).bind fun V_cols =>
            (unifPMF (Matrix (Fin m) (Fin n) F)).map fun A =>
              D (A + kerColsToMatrix V_cols * (Z * A), b + kerColsToMatrix V_cols *ᵥ (Z *ᵥ b - y), y)) :=
        fun b => pmf_bind_map_comm (unifPMF (Matrix (Fin m) (Fin n) F)) (unifPMF (Fin k → KerVec Z)) _
      simp_rw [hcommA]
      rw [PMF.bind_comm (unifPMF (Fin m → F)) (unifPMF (Fin k → KerVec Z))]
      refine congrArg _ (funext fun V_cols => ?_)
      exact pmf_bind_map_comm (unifPMF (Fin m → F)) (unifPMF (Matrix (Fin m) (Fin n) F)) _
    rw [hstep1]
    have hconst : ∀ V_cols : Fin k → KerVec Z,
        ((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
          (unifPMF (Fin m → F)).map fun b =>
            D (A + kerColsToMatrix V_cols * (Z * A), b + kerColsToMatrix V_cols *ᵥ (Z *ᵥ b - y), y)) =
        ((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A' =>
          (unifPMF (Fin m → F)).map fun b' => D (A', b', y)) := by
      intro V_cols
      have hA : (unifPMF (Matrix (Fin m) (Fin n) F)).map
          (fun A => A + kerColsToMatrix V_cols * (Z * A)) = unifPMF (Matrix (Fin m) (Fin n) F) :=
        unifPMF_map_bijective _ (add_VZA_bijective V_cols)
      have hb : (unifPMF (Fin m → F)).map
          (fun b => b + kerColsToMatrix V_cols *ᵥ (Z *ᵥ b - y)) = unifPMF (Fin m → F) :=
        unifPMF_map_bijective _ (add_VZb_sub_bijective V_cols y)
      conv_rhs => rw [← hA]
      rw [PMF.bind_map]
      refine congrArg _ (funext fun A => ?_)
      dsimp only [Function.comp_def]
      conv_rhs => rw [← hb, PMF.map_comp]
      rfl
    simp_rw [hconst, PMF.bind_const]
  -- 2. Real side: express `pReal - pUnif` as `∑ e, χ(e) * Δ(e)`.
  let realForE (e : Fin m → F) : PMF Bool :=
    (unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A' =>
      (unifPMF (Fin n → F)).bind fun s =>
        (unifPMF (Fin k → KerVec Z)).map fun V_cols =>
          D (A', A' *ᵥ s + e + kerColsToMatrix V_cols *ᵥ (Z *ᵥ e - y), y)
  let unifDistY : PMF Bool :=
    (unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A' =>
      (unifPMF (Fin m → F)).map fun b => D (A', b, y)
  have hrealDist :
      (noisyDist (unifPMF (Matrix (Fin m) (Fin n) F)) (unifPMF (Fin n → F)) χ).bind
        (errorLeakGuessRed Z y D) = χ.bind realForE := by
    simp only [noisyDist, errorLeakGuessRed, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    have hstep1 :
        ((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
          (unifPMF (Fin n → F)).bind fun s =>
            χ.bind fun e =>
              (unifPMF (Fin k → KerVec Z)).map fun V_cols =>
                D (A + kerColsToMatrix V_cols * (Z * A),
                   (A *ᵥ s + e) + kerColsToMatrix V_cols *ᵥ (Z *ᵥ (A *ᵥ s + e) - y), y)) =
        (χ.bind fun e =>
          (unifPMF (Fin k → KerVec Z)).bind fun V_cols =>
            (unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
              (unifPMF (Fin n → F)).map fun s =>
                D (A + kerColsToMatrix V_cols * (Z * A),
                   (A + kerColsToMatrix V_cols * (Z * A)) *ᵥ s + e +
                     kerColsToMatrix V_cols *ᵥ (Z *ᵥ e - y), y)) := by
      have halg : ∀ (A : Matrix (Fin m) (Fin n) F) (s : Fin n → F) (e : Fin m → F)
          (V_cols : Fin k → KerVec Z),
          (A *ᵥ s + e) + kerColsToMatrix V_cols *ᵥ (Z *ᵥ (A *ᵥ s + e) - y) =
          (A + kerColsToMatrix V_cols * (Z * A)) *ᵥ s + e +
            kerColsToMatrix V_cols *ᵥ (Z *ᵥ e - y) := by
        intro A s e V_cols
        set V := kerColsToMatrix V_cols
        rw [Matrix.add_mulVec, Matrix.mulVec_add,
            show Z *ᵥ (A *ᵥ s) + Z *ᵥ e - y = Z *ᵥ (A *ᵥ s) + (Z *ᵥ e - y) by abel,
            Matrix.mulVec_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        abel
      simp_rw [halg]
      have hcomm1 : ∀ A : Matrix (Fin m) (Fin n) F,
          ((unifPMF (Fin n → F)).bind fun s =>
            χ.bind fun e =>
              (unifPMF (Fin k → KerVec Z)).map fun V_cols =>
                D (A + kerColsToMatrix V_cols * (Z * A),
                   (A + kerColsToMatrix V_cols * (Z * A)) *ᵥ s + e +
                     kerColsToMatrix V_cols *ᵥ (Z *ᵥ e - y), y)) =
          (χ.bind fun e =>
            (unifPMF (Fin k → KerVec Z)).bind fun V_cols =>
              (unifPMF (Fin n → F)).map fun s =>
                D (A + kerColsToMatrix V_cols * (Z * A),
                   (A + kerColsToMatrix V_cols * (Z * A)) *ᵥ s + e +
                     kerColsToMatrix V_cols *ᵥ (Z *ᵥ e - y), y)) := by
        intro A
        rw [PMF.bind_comm (unifPMF (Fin n → F)) χ]
        refine congrArg _ (funext fun e => ?_)
        exact pmf_bind_map_comm (unifPMF (Fin n → F)) (unifPMF (Fin k → KerVec Z)) _
      simp_rw [hcomm1]
      rw [PMF.bind_comm (unifPMF (Matrix (Fin m) (Fin n) F)) χ]
      refine congrArg _ (funext fun e => ?_)
      exact PMF.bind_comm (unifPMF (Matrix (Fin m) (Fin n) F)) (unifPMF (Fin k → KerVec Z)) _
    rw [hstep1]
    refine congrArg _ (funext fun e => ?_)
    have hbij : ∀ V_cols : Fin k → KerVec Z,
        ((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
          (unifPMF (Fin n → F)).map fun s =>
            D (A + kerColsToMatrix V_cols * (Z * A),
               (A + kerColsToMatrix V_cols * (Z * A)) *ᵥ s + e +
                 kerColsToMatrix V_cols *ᵥ (Z *ᵥ e - y), y)) =
        ((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A' =>
          (unifPMF (Fin n → F)).map fun s =>
            D (A', A' *ᵥ s + e + kerColsToMatrix V_cols *ᵥ (Z *ᵥ e - y), y)) := by
      intro V_cols
      have hA : (unifPMF (Matrix (Fin m) (Fin n) F)).map
          (fun A => A + kerColsToMatrix V_cols * (Z * A)) = unifPMF (Matrix (Fin m) (Fin n) F) :=
        unifPMF_map_bijective _ (add_VZA_bijective V_cols)
      conv_rhs => rw [← hA, PMF.bind_map]
      rfl
    simp_rw [hbij]
    rw [PMF.bind_comm (unifPMF (Fin k → KerVec Z)) (unifPMF (Matrix (Fin m) (Fin n) F))]
    refine congrArg _ (funext fun A' => ?_)
    exact pmf_bind_map_comm (unifPMF (Fin k → KerVec Z)) (unifPMF (Fin n → F)) _
  -- 3. Analyze `realForE e` for `Z *ᵥ e = y` vs `Z *ᵥ e ≠ y`.
  have hcaseEq : ∀ e : Fin m → F, Z *ᵥ e = y →
      ((realForE e) true).toReal - (unifDistY true).toReal = leakyErrorGap D y e := by
    intro e he
    have hre : realForE e = ((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A' =>
        (unifPMF (Fin n → F)).map fun s => D (A', A' *ᵥ s + e, y)) := by
      dsimp only [realForE]
      refine congrArg _ (funext fun A' => ?_)
      have hinner : ∀ s : Fin n → F,
          ((unifPMF (Fin k → KerVec Z)).map fun V_cols =>
            D (A', A' *ᵥ s + e + kerColsToMatrix V_cols *ᵥ (Z *ᵥ e - y), y)) =
          PMF.pure (D (A', A' *ᵥ s + e, y)) := by
        intro s
        simp only [he, sub_self, Matrix.mulVec_zero, add_zero]
        exact PMF.map_const _ _
      simp_rw [hinner]
      rfl
    rw [hre]; rfl
  have hcaseNe : ∀ e : Fin m → F, Z *ᵥ e ≠ y →
      |((realForE e) true).toReal - (unifDistY true).toReal| ≤
        ((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n) := by
    intro e he
    have hd : Z *ᵥ e - y ≠ 0 := sub_ne_zero.mpr he
    have hreV : realForE e =
        (unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A' =>
          (prodPMF (unifPMF (Fin n → F)) (unifPMF (KerVec Z))).map fun sv =>
            D (A', (A' *ᵥ sv.1 + sv.2.1) + e, y) := by
      dsimp only [realForE]
      refine congrArg _ (funext fun A' => ?_)
      simp only [prodPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
      refine congrArg _ (funext fun s => ?_)
      rw [← kerColsToMatrix_mulVec_unif (Z := Z) hd, PMF.map_comp]
      congr 1; funext V_cols
      congr 2; rw [add_assoc, add_comm e, ← add_assoc]
    have hRealSum : ((realForE e) true).toReal =
        ∑ A' : Matrix (Fin m) (Fin n) F, (unifPMF (Matrix (Fin m) (Fin n) F) A').toReal *
          (((prodPMF (unifPMF (Fin n → F)) (unifPMF (KerVec Z))).map fun sv =>
              D (A', (A' *ᵥ sv.1 + sv.2.1) + e, y)) true).toReal := by
      rw [hreV]; exact pmf_bind_toReal _ _ _
    have hUnifSum : (unifDistY true).toReal =
        ∑ A' : Matrix (Fin m) (Fin n) F, (unifPMF (Matrix (Fin m) (Fin n) F) A').toReal *
          (((unifPMF (Fin m → F)).map fun b => D (A', b, y)) true).toReal :=
      pmf_bind_toReal _ _ _
    rw [hRealSum, hUnifSum, ← Finset.sum_sub_distrib]
    have hperA : ∀ A' : Matrix (Fin m) (Fin n) F,
        |(unifPMF (Matrix (Fin m) (Fin n) F) A').toReal *
          (((prodPMF (unifPMF (Fin n → F)) (unifPMF (KerVec Z))).map fun sv =>
              D (A', (A' *ᵥ sv.1 + sv.2.1) + e, y)) true).toReal -
         (unifPMF (Matrix (Fin m) (Fin n) F) A').toReal *
          (((unifPMF (Fin m → F)).map fun b => D (A', b, y)) true).toReal| ≤
        (unifPMF (Matrix (Fin m) (Fin n) F) A').toReal *
          (if ¬ Function.Surjective (Matrix.mulVec (Z * A')) then (1 : ℝ) else 0) := by
      intro A'
      rw [← mul_sub, abs_mul, abs_of_nonneg (pmf_toReal_nonneg _ _)]
      refine mul_le_mul_of_nonneg_left ?_ (pmf_toReal_nonneg _ _)
      by_cases hZA : Function.Surjective (Matrix.mulVec (Z * A'))
      · rw [ite_eq_right (not_not.mpr hZA)]
        have hdistEq :
            ((prodPMF (unifPMF (Fin n → F)) (unifPMF (KerVec Z))).map fun sv =>
              D (A', (A' *ᵥ sv.1 + sv.2.1) + e, y)) =
            ((unifPMF (Fin m → F)).map fun b => D (A', b, y)) := by
          have h1 := surj_ZA_masks_uniform hZA
          have h2 := unifPMF_map_add_right (G := Fin m → F) e
          have hcomp :
              ((prodPMF (unifPMF (Fin n → F)) (unifPMF (KerVec Z))).map fun sv =>
                D (A', (A' *ᵥ sv.1 + sv.2.1) + e, y)) =
              (((prodPMF (unifPMF (Fin n → F)) (unifPMF (KerVec Z))).map
                (fun sv => A' *ᵥ sv.1 + sv.2.1)).map (fun x => x + e)).map
                (fun b => D (A', b, y)) := by
            simp only [PMF.map_comp]; rfl
          rw [hcomp, h1, h2]
        rw [hdistEq, sub_self, abs_zero]
      · rw [ite_eq_left hZA]
        have ha0 := pmf_toReal_nonneg ((prodPMF (unifPMF (Fin n → F)) (unifPMF (KerVec Z))).map
          fun sv => D (A', (A' *ᵥ sv.1 + sv.2.1) + e, y)) true
        have ha1 := pmf_toReal_le_one ((prodPMF (unifPMF (Fin n → F)) (unifPMF (KerVec Z))).map
          fun sv => D (A', (A' *ᵥ sv.1 + sv.2.1) + e, y)) true
        have hb0 := pmf_toReal_nonneg ((unifPMF (Fin m → F)).map fun b => D (A', b, y)) true
        have hb1 := pmf_toReal_le_one ((unifPMF (Fin m → F)).map fun b => D (A', b, y)) true
        rw [abs_le]; constructor <;> linarith
    calc
      |∑ A' : Matrix (Fin m) (Fin n) F,
          ((unifPMF (Matrix (Fin m) (Fin n) F) A').toReal *
            (((prodPMF (unifPMF (Fin n → F)) (unifPMF (KerVec Z))).map fun sv =>
                D (A', (A' *ᵥ sv.1 + sv.2.1) + e, y)) true).toReal -
           (unifPMF (Matrix (Fin m) (Fin n) F) A').toReal *
            (((unifPMF (Fin m → F)).map fun b => D (A', b, y)) true).toReal)|
        ≤ ∑ A' : Matrix (Fin m) (Fin n) F,
            |(unifPMF (Matrix (Fin m) (Fin n) F) A').toReal *
              (((prodPMF (unifPMF (Fin n → F)) (unifPMF (KerVec Z))).map fun sv =>
                  D (A', (A' *ᵥ sv.1 + sv.2.1) + e, y)) true).toReal -
             (unifPMF (Matrix (Fin m) (Fin n) F) A').toReal *
              (((unifPMF (Fin m → F)).map fun b => D (A', b, y)) true).toReal| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ A' : Matrix (Fin m) (Fin n) F,
            (unifPMF (Matrix (Fin m) (Fin n) F) A').toReal *
              @ite ℝ (¬ Function.Surjective (Matrix.mulVec (Z * A'))) (Classical.propDecidable _) 1 0 := by
          refine Finset.sum_le_sum fun A' _ => ?_
          convert hperA A'
      _ ≤ ((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n) := prob_not_surj_ZA_le Z hZ
  -- 4. Combine across `e : Fin m → F`.
  have hdiff : pReal - pUnif =
      ∑ e : Fin m → F, (χ e).toReal * (((realForE e) true).toReal - (unifDistY true).toReal) := by
    have hpR : pReal = ∑ e : Fin m → F, (χ e).toReal * ((realForE e) true).toReal := by
      dsimp only [pReal]; rw [hrealDist, pmf_bind_toReal]
    have hpU : pUnif = ∑ e : Fin m → F, (χ e).toReal * (unifDistY true).toReal := by
      dsimp only [pUnif]; rw [hunifEq, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
    rw [hpR, hpU, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [hdiff, ← Finset.sum_sub_distrib]
  have hfracNn : (0 : ℝ) ≤ ((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n) := by
    have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ k :=
      one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos)
    exact div_nonneg (by linarith) (by positivity)
  calc
    |∑ e : Fin m → F,
        ((χ e).toReal * (((realForE e) true).toReal - (unifDistY true).toReal) -
         if Z *ᵥ e = y then (χ e).toReal * leakyErrorGap D y e else 0)|
      ≤ ∑ e : Fin m → F,
          |(χ e).toReal * (((realForE e) true).toReal - (unifDistY true).toReal) -
           if Z *ᵥ e = y then (χ e).toReal * leakyErrorGap D y e else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e : Fin m → F, (χ e).toReal * (((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases he : Z *ᵥ e = y
        · rw [ite_eq_left he, hcaseEq e he, sub_self, abs_zero]
          exact mul_nonneg (pmf_toReal_nonneg _ _) hfracNn
        · rw [ite_eq_right he, sub_zero, abs_mul, abs_of_nonneg (pmf_toReal_nonneg _ _)]
          exact mul_le_mul_of_nonneg_left (hcaseNe e he) (pmf_toReal_nonneg _ _)
    _ = ((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n) := by
        rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]

private theorem leakyErrorAdv_eq_sum_gap {F : Type*} [CommRing F] [Fintype F]
    {n m k : ℕ} (Z : Matrix (Fin k) (Fin m) F) (χ : PMF (Fin m → F))
    (D : Matrix (Fin m) (Fin n) F × (Fin m → F) × (Fin k → F) → Bool) :
    leakyErrorAdv F n m k Z χ D =
      |∑ e : Fin m → F, (χ e).toReal * leakyErrorGap D (Z *ᵥ e) e| := by
  unfold leakyErrorAdv leakyErrorRealDist leakyErrorUnifDist
  have hr :
      (((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
        (unifPMF (Fin n → F)).bind fun s =>
          χ.map fun e => (A, A *ᵥ s + e, Z *ᵥ e)).map D true).toReal =
      ∑ e : Fin m → F, (χ e).toReal *
        (((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
          (unifPMF (Fin n → F)).map fun s => D (A, A *ᵥ s + e, Z *ᵥ e)) true).toReal := by
    have hcomm :
        ((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
          (unifPMF (Fin n → F)).bind fun s =>
            χ.map fun e => (A, A *ᵥ s + e, Z *ᵥ e)).map D =
        (χ.bind fun e =>
          (unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
            (unifPMF (Fin n → F)).map fun s => D (A, A *ᵥ s + e, Z *ᵥ e)) := by
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      have h1 : ∀ A : Matrix (Fin m) (Fin n) F,
          ((unifPMF (Fin n → F)).bind fun s =>
            χ.map fun e => D (A, A *ᵥ s + e, Z *ᵥ e)) =
          (χ.bind fun e =>
            (unifPMF (Fin n → F)).map fun s => D (A, A *ᵥ s + e, Z *ᵥ e)) :=
        fun A => pmf_bind_map_comm (unifPMF (Fin n → F)) χ _
      simp_rw [h1]
      exact PMF.bind_comm (unifPMF (Matrix (Fin m) (Fin n) F)) χ _
    rw [hcomm, pmf_bind_toReal]
  have hu :
      (((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
        (unifPMF (Fin m → F)).bind fun b =>
          χ.map fun e => (A, b, Z *ᵥ e)).map D true).toReal =
      ∑ e : Fin m → F, (χ e).toReal *
        (((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
          (unifPMF (Fin m → F)).map fun b => D (A, b, Z *ᵥ e)) true).toReal := by
    have hcomm :
        ((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
          (unifPMF (Fin m → F)).bind fun b =>
            χ.map fun e => (A, b, Z *ᵥ e)).map D =
        (χ.bind fun e =>
          (unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
            (unifPMF (Fin m → F)).map fun b => D (A, b, Z *ᵥ e)) := by
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      have h1 : ∀ A : Matrix (Fin m) (Fin n) F,
          ((unifPMF (Fin m → F)).bind fun b =>
            χ.map fun e => D (A, b, Z *ᵥ e)) =
          (χ.bind fun e =>
            (unifPMF (Fin m → F)).map fun b => D (A, b, Z *ᵥ e)) :=
        fun A => pmf_bind_map_comm (unifPMF (Fin m → F)) χ _
      simp_rw [h1]
      exact PMF.bind_comm (unifPMF (Matrix (Fin m) (Fin n) F)) χ _
    rw [hcomm, pmf_bind_toReal]
  rw [hr, hu, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => by unfold leakyErrorGap; ring

/-- **Leaked Linear Equations on the Error over a Finite Field (`000063` Theorem 5.2, subset form)**:
For any finite field `F`, surjective `Z : Matrix (Fin k) (Fin m) F`, hint subset
`S : Finset (Fin k → F)`, and error distribution `χ`, if every guess reduction `W_y^D` (`y ∈ S`)
has advantage at most `ε`, then:
  `leakyErrorAdv F n m k Z χ D ≤ |S| · (ε + (|F|^k - 1) / |F|^n) + Pr_{e ← χ}[Z *ᵥ e ∉ S]`. -/
theorem error_leak_field_pmf_subset (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n m k : ℕ) (Z : Matrix (Fin k) (Fin m) F) (hZ : Function.Surjective (Matrix.mulVec Z))
    (S : Finset (Fin k → F)) (χ : PMF (Fin m → F))
    (D : Matrix (Fin m) (Fin n) F × (Fin m → F) × (Fin k → F) → Bool)
    (ε : ℝ) (hε : ∀ y ∈ S, plainAdvRand F n m χ (errorLeakGuessRed Z y D) ≤ ε) :
    leakyErrorAdv F n m k Z χ D ≤
      (S.card : ℝ) * (ε + ((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n)) +
      ∑ e : Fin m → F, if Z *ᵥ e ∉ S then (χ e).toReal else 0 := by
  rw [leakyErrorAdv_eq_sum_gap]
  have hsplit :
      (∑ e : Fin m → F, (χ e).toReal * leakyErrorGap D (Z *ᵥ e) e) =
      (∑ y ∈ S, ∑ e : Fin m → F, if Z *ᵥ e = y then (χ e).toReal * leakyErrorGap D y e else 0) +
      (∑ e : Fin m → F, if Z *ᵥ e ∉ S then (χ e).toReal * leakyErrorGap D (Z *ᵥ e) e else 0) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hmem : Z *ᵥ e ∈ S
    · rw [ite_eq_right (not_not.mpr hmem), add_zero]
      rw [Finset.sum_eq_single (Z *ᵥ e)]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro hn; exact absurd hmem hn
    · rw [ite_eq_left hmem]
      have h0 : (∑ y ∈ S, if Z *ᵥ e = y then (χ e).toReal * leakyErrorGap D y e else 0) = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        have hne : Z *ᵥ e ≠ y := fun heq => hmem (heq ▸ hy)
        simp [hne]
      rw [h0, zero_add]
  rw [hsplit]
  have hgapLe1 : ∀ y e, |leakyErrorGap D y e| ≤ 1 := by
    intro y e
    unfold leakyErrorGap
    have ha0 : 0 ≤ (((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
        (unifPMF (Fin n → F)).map fun s => D (A, A *ᵥ s + e, y)) true).toReal :=
      pmf_toReal_nonneg _ true
    have ha1 : (((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
        (unifPMF (Fin n → F)).map fun s => D (A, A *ᵥ s + e, y)) true).toReal ≤ 1 :=
      pmf_toReal_le_one _ true
    have hb0 : 0 ≤ (((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
        (unifPMF (Fin m → F)).map fun b => D (A, b, y)) true).toReal :=
      pmf_toReal_nonneg _ true
    have hb1 : (((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
        (unifPMF (Fin m → F)).map fun b => D (A, b, y)) true).toReal ≤ 1 :=
      pmf_toReal_le_one _ true
    rw [abs_le]; constructor <;> linarith
  have hinS :
      |∑ y ∈ S, ∑ e : Fin m → F, if Z *ᵥ e = y then (χ e).toReal * leakyErrorGap D y e else 0| ≤
      (S.card : ℝ) * (ε + ((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n)) := by
    calc
      |∑ y ∈ S, ∑ e : Fin m → F, if Z *ᵥ e = y then (χ e).toReal * leakyErrorGap D y e else 0|
        ≤ ∑ y ∈ S, |∑ e : Fin m → F, if Z *ᵥ e = y then (χ e).toReal * leakyErrorGap D y e else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ S, (ε + ((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n)) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hguess := errorLeakGuessRed_signed_gap Z hZ χ D y
          have hadvY : plainAdvRand F n m χ (errorLeakGuessRed Z y D) ≤ ε := hε y hy
          unfold plainAdvRand noisyAdvRand at hadvY
          set lhs := ∑ e : Fin m → F, if Z *ᵥ e = y then (χ e).toReal * leakyErrorGap D y e else 0
          set rhs := ((noisyDist (unifPMF (Matrix (Fin m) (Fin n) F)) (unifPMF (Fin n → F)) χ).bind
              (errorLeakGuessRed Z y D) true).toReal -
             ((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) F))).bind
              (errorLeakGuessRed Z y D) true).toReal
          have htri : |lhs| - |rhs| ≤ |rhs - lhs| := by
            have := abs_sub_abs_le_abs_sub lhs rhs
            rw [abs_sub_comm lhs rhs] at this
            exact this
          linarith
      _ = (S.card : ℝ) * (ε + ((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have houtS :
      |∑ e : Fin m → F, if Z *ᵥ e ∉ S then (χ e).toReal * leakyErrorGap D (Z *ᵥ e) e else 0| ≤
      ∑ e : Fin m → F, if Z *ᵥ e ∉ S then (χ e).toReal else 0 := by
    calc
      |∑ e : Fin m → F, if Z *ᵥ e ∉ S then (χ e).toReal * leakyErrorGap D (Z *ᵥ e) e else 0|
        ≤ ∑ e : Fin m → F, |if Z *ᵥ e ∉ S then (χ e).toReal * leakyErrorGap D (Z *ᵥ e) e else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : Fin m → F, if Z *ᵥ e ∉ S then (χ e).toReal else 0 := by
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases hmem : Z *ᵥ e ∉ S
          · rw [ite_eq_left hmem, ite_eq_left hmem, abs_mul, abs_of_nonneg (pmf_toReal_nonneg _ _)]
            calc (χ e).toReal * |leakyErrorGap D (Z *ᵥ e) e|
                ≤ (χ e).toReal * 1 := mul_le_mul_of_nonneg_left (hgapLe1 (Z *ᵥ e) e) (pmf_toReal_nonneg _ _)
              _ = (χ e).toReal := mul_one _
          · rw [ite_eq_right hmem, ite_eq_right hmem, abs_zero]
  exact le_trans (abs_add_le _ _) (add_le_add hinS houtS)

/-- **Leaked Linear Equations on the Error over a Finite Field (`000063` Theorem 5.2, full-space)**:
For any finite field `F` and `k` linearly independent equations `Z : Matrix (Fin k) (Fin m) F`
leaked on the error `e`, there exists a single-call randomized reduction `W` on `Plain_F(n, m, χ)`
(guessing `y ← U(F^k)` with optimal sign flip) such that:
  `leakyErrorAdv F n m k Z χ D ≤ |F|^k · (plainAdvRand F n m χ W + (|F|^k - 1) / |F|^n)`. -/
theorem error_leak_field_pmf (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n m k : ℕ) (Z : Matrix (Fin k) (Fin m) F) (hZ : Function.Surjective (Matrix.mulVec Z))
    (χ : PMF (Fin m → F))
    (D : Matrix (Fin m) (Fin n) F × (Fin m → F) × (Fin k → F) → Bool) :
    ∃ σ : (Fin k → F) → Bool,
      leakyErrorAdv F n m k Z χ D ≤
        ((Fintype.card F : ℝ) ^ k) *
          (plainAdvRand F n m χ (errorLeakRandRed Z σ D) +
            ((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n)) := by
  classical
  let diffY (y : Fin k → F) : ℝ :=
    ((noisyDist (unifPMF (Matrix (Fin m) (Fin n) F)) (unifPMF (Fin n → F)) χ).bind
      (errorLeakGuessRed Z y D) true).toReal -
    ((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) F))).bind
      (errorLeakGuessRed Z y D) true).toReal
  let σ : (Fin k → F) → Bool := fun y => decide (diffY y < 0)
  refine ⟨σ, ?_⟩
  have hrandAdv :
      plainAdvRand F n m χ (errorLeakRandRed Z σ D) =
      (((Fintype.card F : ℝ) ^ k)⁻¹) * ∑ y : Fin k → F, |diffY y| := by
    unfold plainAdvRand noisyAdvRand errorLeakRandRed
    have hreal :
        ((noisyDist (unifPMF (Matrix (Fin m) (Fin n) F)) (unifPMF (Fin n → F)) χ).bind
          (fun x => (unifPMF (Fin k → F)).bind fun y =>
            (errorLeakGuessRed Z y D x).map fun bit => xor (σ y) bit) true).toReal =
        ∑ y : Fin k → F, ((unifPMF (Fin k → F) y).toReal) *
          ((((noisyDist (unifPMF (Matrix (Fin m) (Fin n) F)) (unifPMF (Fin n → F)) χ).bind
            (errorLeakGuessRed Z y D)).map (fun bit => xor (σ y) bit)) true).toReal := by
      have hcomm :
          ((noisyDist (unifPMF (Matrix (Fin m) (Fin n) F)) (unifPMF (Fin n → F)) χ).bind
            (fun x => (unifPMF (Fin k → F)).bind fun y =>
              (errorLeakGuessRed Z y D x).map fun bit => xor (σ y) bit)) =
          ((unifPMF (Fin k → F)).bind fun y =>
            ((noisyDist (unifPMF (Matrix (Fin m) (Fin n) F)) (unifPMF (Fin n → F)) χ).bind
              (errorLeakGuessRed Z y D)).map (fun bit => xor (σ y) bit)) := by
        rw [PMF.bind_comm]
        refine congrArg _ (funext fun y => ?_)
        rw [PMF.map_bind]
      rw [hcomm, pmf_bind_toReal]
    have hunif :
        ((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) F))).bind
          (fun x => (unifPMF (Fin k → F)).bind fun y =>
            (errorLeakGuessRed Z y D x).map fun bit => xor (σ y) bit) true).toReal =
        ∑ y : Fin k → F, ((unifPMF (Fin k → F) y).toReal) *
          ((((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) F))).bind
            (errorLeakGuessRed Z y D)).map (fun bit => xor (σ y) bit)) true).toReal := by
      have hcomm :
          ((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) F))).bind
            (fun x => (unifPMF (Fin k → F)).bind fun y =>
              (errorLeakGuessRed Z y D x).map fun bit => xor (σ y) bit)) =
          ((unifPMF (Fin k → F)).bind fun y =>
            ((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) F))).bind
              (errorLeakGuessRed Z y D)).map (fun bit => xor (σ y) bit)) := by
        rw [PMF.bind_comm]
        refine congrArg _ (funext fun y => ?_)
        rw [PMF.map_bind]
      rw [hcomm, pmf_bind_toReal]
    rw [hreal, hunif, ← Finset.sum_sub_distrib]
    have hterm : ∀ y : Fin k → F,
        (unifPMF (Fin k → F) y).toReal *
          ((((noisyDist (unifPMF (Matrix (Fin m) (Fin n) F)) (unifPMF (Fin n → F)) χ).bind
            (errorLeakGuessRed Z y D)).map (fun bit => xor (σ y) bit)) true).toReal -
        (unifPMF (Fin k → F) y).toReal *
          ((((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) F))).bind
            (errorLeakGuessRed Z y D)).map (fun bit => xor (σ y) bit)) true).toReal =
        (((Fintype.card F : ℝ) ^ k)⁻¹) * |diffY y| := by
      intro y
      rw [unifPMF_toReal, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← mul_sub]
      congr 1
      by_cases hneg : diffY y < 0
      · have hσ : σ y = true := decide_eq_true hneg
        simp only [hσ, Bool.true_xor]
        rw [pmf_bool_not_true, pmf_bool_not_true, abs_of_neg hneg]
        dsimp only [diffY]; ring
      · have hσ : σ y = false := decide_eq_false hneg
        simp only [hσ, Bool.false_xor]
        rw [pmf_map_id', pmf_map_id', abs_of_nonneg (not_lt.mp hneg)]
    simp_rw [hterm, ← Finset.mul_sum]
    exact abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hboundSum :
      leakyErrorAdv F n m k Z χ D ≤
        ∑ y : Fin k → F, (|diffY y| + ((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n)) := by
    rw [leakyErrorAdv_eq_sum_gap]
    have hgroup :
        (∑ e : Fin m → F, (χ e).toReal * leakyErrorGap D (Z *ᵥ e) e) =
        ∑ y : Fin k → F, ∑ e : Fin m → F,
          if Z *ᵥ e = y then (χ e).toReal * leakyErrorGap D y e else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single (Z *ᵥ e)]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [hgroup]
    calc
      |∑ y : Fin k → F, ∑ e : Fin m → F,
          if Z *ᵥ e = y then (χ e).toReal * leakyErrorGap D y e else 0|
        ≤ ∑ y : Fin k → F, |∑ e : Fin m → F,
            if Z *ᵥ e = y then (χ e).toReal * leakyErrorGap D y e else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : Fin k → F, (|diffY y| + ((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n)) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hg := errorLeakGuessRed_signed_gap Z hZ χ D y
          set lhs := ∑ e : Fin m → F, if Z *ᵥ e = y then (χ e).toReal * leakyErrorGap D y e else 0
          have htri : |lhs| - |diffY y| ≤ |diffY y - lhs| := by
            have := abs_sub_abs_le_abs_sub lhs (diffY y)
            rw [abs_sub_comm lhs (diffY y)] at this
            exact this
          linarith
  rw [hrandAdv, mul_add]
  have hFkPos : (0 : ℝ) < (Fintype.card F : ℝ) ^ k := by
    have : 0 < Fintype.card F := Fintype.card_pos
    positivity
  rw [← mul_assoc, mul_inv_cancel₀ hFkPos.ne', one_mul]
  rw [Finset.sum_add_distrib] at hboundSum
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] using hboundSum

/-! ### 4b. Random-Matrix Primal-LPN ↔ Dual-LPN over Finite Fields (`000063` Thm 4.4) -/

/-- Over a field `F`, `Matrix.mulVec A` is injective iff `Matrix.mulVec Aᵀ` is surjective. -/
private theorem mulVec_injective_iff_transpose_surjective {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    Function.Injective (Matrix.mulVec A) ↔ Function.Surjective (Matrix.mulVec Aᵀ) := by
  have hvecT : ∀ u : Fin n → F, u ᵥ* Aᵀ = A *ᵥ u := by
    intro u; funext i
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hmulT : ∀ v : Fin m → F, Aᵀ *ᵥ v = v ᵥ* A := by
    intro v; funext j
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  constructor
  · intro hinj
    by_contra hns
    rcases exists_left_ker_of_not_surj Aᵀ hns with ⟨u, hu0, huA⟩
    rw [hvecT] at huA
    have h0 : A *ᵥ u = A *ᵥ 0 := by rw [huA, Matrix.mulVec_zero]
    exact hu0 (hinj h0)
  · intro hsurj s₁ s₂ hEq
    have hdiff : A *ᵥ (s₁ - s₂) = 0 := by rw [Matrix.mulVec_sub, hEq, sub_self]
    by_contra hne
    have hs0 : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hne
    have hex : ∃ j₀ : Fin n, (s₁ - s₂) j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hs0 (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    rcases hsurj (Pi.single j₀ (1 : F)) with ⟨v, hv⟩
    have hdot1 : v ⬝ᵥ (A *ᵥ (s₁ - s₂)) = 0 := by rw [hdiff, dotProduct_zero]
    have hdot2 : v ⬝ᵥ (A *ᵥ (s₁ - s₂)) = (Aᵀ *ᵥ v) ⬝ᵥ (s₁ - s₂) := by
      rw [hmulT, Matrix.dotProduct_mulVec]
    rw [hdot2, hv] at hdot1
    have hsingle : (Pi.single j₀ (1 : F) : Fin n → F) ⬝ᵥ (s₁ - s₂) = (s₁ - s₂) j₀ := by
      simp [dotProduct, Pi.single_apply]
    rw [hsingle] at hdot1
    exact hj₀ hdot1

/-- Tight finite-field full-row-rank failure bound: a uniform `r × m` matrix over `F` fails to
have surjective `mulVec` with probability at most `(|F|^r - 1) / ((|F| - 1) · |F|^m)`.
When `m = n + r`, this is at most `|F|^{-n} / (|F| - 1)` (`000063` Eq. (4.2)). -/
theorem prob_not_surj_matrix_le (F : Type*) [Field F] [Fintype F] [DecidableEq F] (r m : ℕ) :
    ∑ M : Matrix (Fin r) (Fin m) F,
        (unifPMF (Matrix (Fin r) (Fin m) F) M).toReal *
          @ite ℝ (¬ Function.Surjective (Matrix.mulVec M)) (Classical.propDecidable _) 1 0 ≤
      ((Fintype.card F : ℝ) ^ r - 1) / (((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ m) := by
  classical
  have hcard2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hFsubPos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hcard2
    linarith
  -- Every non-surjective `M` has at least `|F| - 1` nonzero left-kernel vectors `c • u₀` (`c ≠ 0`).
  have hpt : ∀ M : Matrix (Fin r) (Fin m) F,
      ((Fintype.card F : ℝ) - 1) *
        @ite ℝ (¬ Function.Surjective (Matrix.mulVec M)) (Classical.propDecidable _) 1 0 ≤
      ∑ u ∈ Finset.univ.erase (0 : Fin r → F), (if u ᵥ* M = 0 then (1 : ℝ) else 0) := by
    intro M
    by_cases hns : ¬ Function.Surjective (Matrix.mulVec M)
    · rw [ite_eq_left hns, mul_one]
      rcases exists_left_ker_of_not_surj M hns with ⟨u₀, hu₀ne, hu₀M⟩
      have hex : ∃ i₀ : Fin r, u₀ i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hu₀ne (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      let S : Finset (Fin r → F) := (Finset.univ.erase (0 : F)).image (fun c : F => c • u₀)
      have hSsub : S ⊆ Finset.univ.erase (0 : Fin r → F) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨c, hc, rfl⟩
        have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h0
        have hi := congrFun h0 i₀
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
        exact hi.elim hc0 hi₀
      have hScard : S.card = Fintype.card F - 1 := by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        · intro c₁ c₂ hEq
          have hi := congrFun hEq i₀
          simp only [Pi.smul_apply, smul_eq_mul] at hi
          exact mul_right_cancel₀ hi₀ hi
      have hSinKer : ∀ v ∈ S, v ᵥ* M = 0 := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨c, _, rfl⟩
        rw [Matrix.smul_vecMul, hu₀M, smul_zero]
      have hsumS : ∑ v ∈ S, (if v ᵥ* M = 0 then (1 : ℝ) else 0) = (Fintype.card F : ℝ) - 1 := by
        have h1 : ∀ v ∈ S, (if v ᵥ* M = 0 then (1 : ℝ) else 0) = 1 := fun v hv =>
          ite_eq_left (hSinKer v hv)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, hScard, nsmul_eq_mul, mul_one,
          Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
      rw [← hsumS]
      exact Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => by split_ifs <;> norm_num
    · rw [ite_eq_right hns, mul_zero]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  -- Per nonzero `u`, `Pr_M[u ᵥ* M = 0] = |F|^{-m}`.
  have hperU : ∀ u : Fin r → F, u ≠ 0 →
      (∑ M : Matrix (Fin r) (Fin m) F,
        (unifPMF (Matrix (Fin r) (Fin m) F) M).toReal * (if u ᵥ* M = 0 then (1 : ℝ) else 0)) =
      ((Fintype.card F : ℝ) ^ m)⁻¹ := by
    intro u hu
    let ψ : Matrix (Fin r) (Fin m) F →+ (Fin m → F) :=
      { toFun := fun M => u ᵥ* M
        map_zero' := Matrix.vecMul_zero u
        map_add' := fun M₁ M₂ => Matrix.vecMul_add M₁ M₂ u }
    have hψ_surj : Function.Surjective ψ := by
      have hex : ∃ i₀ : Fin r, u i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hu (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      intro w
      refine ⟨fun i j => if i = i₀ then (u i₀)⁻¹ * w j else 0, ?_⟩
      ext j
      simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.vecMul, dotProduct]
      rw [Finset.sum_eq_single i₀]
      · simp only [↓reduceIte]; rw [mul_inv_cancel_left₀ hi₀]
      · intro i _ hi; simp [hi]
      · intro hn; exact absurd (Finset.mem_univ i₀) hn
    have hmapU := unifPMF_map_surjective_addMonoidHom ψ hψ_surj
    have h0 := congrArg (fun p : PMF (Fin m → F) => (p 0).toReal) hmapU
    rw [unifPMF_toReal, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h0
    rw [← h0, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun M _ => ?_
      by_cases hM : u ᵥ* M = 0
      · simp [ψ, hM]
      · simp [ψ, hM, eq_comm]
    · intro M _; split_ifs
      · exact pmf_ne_top _ _
      · exact ENNReal.zero_ne_top
  have hmulBound :
      ((Fintype.card F : ℝ) - 1) *
        ∑ M : Matrix (Fin r) (Fin m) F,
          (unifPMF (Matrix (Fin r) (Fin m) F) M).toReal *
            @ite ℝ (¬ Function.Surjective (Matrix.mulVec M)) (Classical.propDecidable _) 1 0 ≤
      ((Fintype.card F : ℝ) ^ r - 1) / (Fintype.card F : ℝ) ^ m := by
    rw [Finset.mul_sum]
    calc
      ∑ M : Matrix (Fin r) (Fin m) F,
          ((Fintype.card F : ℝ) - 1) *
            ((unifPMF (Matrix (Fin r) (Fin m) F) M).toReal *
              @ite ℝ (¬ Function.Surjective (Matrix.mulVec M)) (Classical.propDecidable _) 1 0)
        = ∑ M : Matrix (Fin r) (Fin m) F,
            (unifPMF (Matrix (Fin r) (Fin m) F) M).toReal *
              (((Fintype.card F : ℝ) - 1) *
                @ite ℝ (¬ Function.Surjective (Matrix.mulVec M)) (Classical.propDecidable _) 1 0) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ M : Matrix (Fin r) (Fin m) F,
            (unifPMF (Matrix (Fin r) (Fin m) F) M).toReal *
              ∑ u ∈ Finset.univ.erase (0 : Fin r → F), (if u ᵥ* M = 0 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun M _ =>
            mul_le_mul_of_nonneg_left (hpt M) (pmf_toReal_nonneg _ _)
      _ = ∑ u ∈ Finset.univ.erase (0 : Fin r → F),
            ∑ M : Matrix (Fin r) (Fin m) F,
              (unifPMF (Matrix (Fin r) (Fin m) F) M).toReal * (if u ᵥ* M = 0 then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ _u ∈ Finset.univ.erase (0 : Fin r → F), ((Fintype.card F : ℝ) ^ m)⁻¹ :=
          Finset.sum_congr rfl fun u hu => hperU u (Finset.mem_erase.mp hu).1
      _ = ((Fintype.card F : ℝ) ^ r - 1) / (Fintype.card F : ℝ) ^ m := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
          congr 1
          have hcardEq : (Finset.univ.erase (0 : Fin r → F)).card = Fintype.card F ^ r - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin]
          have hge1 : 1 ≤ Fintype.card F ^ r := one_le_pow₀ (Nat.succ_le_of_lt Fintype.card_pos)
          rw [hcardEq, Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one]
  rw [mul_comm (((Fintype.card F : ℝ) - 1)), ← div_div, le_div_iff₀' hFsubPos]
  exact hmulBound

/-- Fiber cardinality lemma for random-matrix Primal↔Dual (`000063` Thm 4.4):
for EVERY full-column-rank matrix `A : Matrix (Fin (n + r)) (Fin n) F`, the set of full-row-rank
parity-check matrices `H : Matrix (Fin r) (Fin (n + r)) F` satisfying `H * A = 0` is in bijection
with the invertible `r × r` matrices `{ P : Matrix (Fin r) (Fin r) F // Surjective (mulVec P) }`,
hence is nonempty and has the exact same cardinality independent of `A`! -/
private theorem exists_equiv_fullRow_orth {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n r : ℕ} (A : Matrix (Fin (n + r)) (Fin n) F) (hA : Function.Injective (Matrix.mulVec A)) :
    Nonempty ({ H : Matrix (Fin r) (Fin (n + r)) F //
        H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) } ≃
      { P : Matrix (Fin r) (Fin r) F // Function.Surjective (Matrix.mulVec P) }) := by
  let W_A := LinearMap.ker (Matrix.mulVecLin Aᵀ)
  have hATsurj : Function.Surjective (Matrix.mulVec Aᵀ) :=
    (mulVec_injective_iff_transpose_surjective A).mp hA
  have hrange : LinearMap.range (Matrix.mulVecLin Aᵀ) = ⊤ :=
    LinearMap.range_eq_top.mpr hATsurj
  have hrank : Module.finrank F W_A = r := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Aᵀ)
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    change n + Module.finrank F W_A = n + r at hrn
    omega
  let e : (Fin r → F) ≃ₗ[F] W_A :=
    LinearEquiv.ofFinrankEq (Fin r → F) W_A (by rw [Module.finrank_fin_fun, hrank])
  let H₀ : Matrix (Fin r) (Fin (n + r)) F := fun i j => (e (Pi.single i 1)).1 j
  have hH₀_row_mem : ∀ i : Fin r, H₀ i ∈ W_A := fun i => (e (Pi.single i 1)).2
  have hH₀_vecMul : ∀ u : Fin r → F, u ᵥ* H₀ = (e u).1 := by
    intro u
    have hu : u = ∑ i : Fin r, u i • Pi.single i (1 : F) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hu, map_sum]
    simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    funext j
    simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, H₀]
  have hH₀A : H₀ * A = 0 := by
    ext i j
    have hmem := hH₀_row_mem i
    rw [LinearMap.mem_ker] at hmem
    have hj := congrFun hmem j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.zero_apply] at hj
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    simpa [mul_comm] using hj
  have hH₀surj : Function.Surjective (Matrix.mulVec H₀) := by
    rw [← Matrix.transpose_transpose H₀, ← mulVec_injective_iff_transpose_surjective]
    intro u₁ u₂ hEq
    have h1 : H₀ᵀ *ᵥ u₁ = u₁ ᵥ* H₀ := by
      funext j; simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : H₀ᵀ *ᵥ u₂ = u₂ ᵥ* H₀ := by
      funext j; simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, h2, hH₀_vecMul, hH₀_vecMul] at hEq
    exact e.injective (Subtype.ext hEq)
  refine ⟨Equiv.symm ?_⟩
  refine Equiv.ofBijective
    (fun P : { P : Matrix (Fin r) (Fin r) F // Function.Surjective (Matrix.mulVec P) } =>
      ⟨P.1 * H₀,
        by rw [Matrix.mul_assoc, hH₀A, Matrix.mul_zero],
        by
          intro y
          rcases P.2 y with ⟨z, hz⟩
          rcases hH₀surj z with ⟨x, hx⟩
          exact ⟨x, by rw [← Matrix.mulVec_mulVec, hx, hz]⟩⟩)
    ⟨?_, ?_⟩
  · intro P₁ P₂ hEq
    have hM : P₁.1 * H₀ = P₂.1 * H₀ := congrArg Subtype.val hEq
    apply Subtype.ext
    ext i j
    rcases hH₀surj (Pi.single j 1) with ⟨x, hx⟩
    have h1 := congrFun (congrArg (fun M => M *ᵥ x) hM) i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx] at h1
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1
  · rintro ⟨H, hHA, hHsurj⟩
    have hrowMem : ∀ i : Fin r, H i ∈ W_A := by
      intro i
      rw [LinearMap.mem_ker]
      funext j
      have hij := congrFun (congrFun hHA i) j
      simp only [Matrix.mul_apply, Matrix.zero_apply] at hij
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.zero_apply]
      simpa [mul_comm] using hij
    let P : Matrix (Fin r) (Fin r) F := fun i => e.symm ⟨H i, hrowMem i⟩
    have hPH₀ : P * H₀ = H := by
      ext i j
      have hrow : P i ᵥ* H₀ = H i := by
        rw [hH₀_vecMul]
        change (e (e.symm ⟨H i, hrowMem i⟩)).1 = H i
        rw [e.apply_symm_apply]
      have hj := congrFun hrow j
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using hj
    have hPsurj : Function.Surjective (Matrix.mulVec P) := by
      intro y
      rcases hHsurj y with ⟨x, hx⟩
      refine ⟨H₀ *ᵥ x, ?_⟩
      rw [Matrix.mulVec_mulVec, hPH₀, hx]
    exact ⟨⟨P, hPsurj⟩, Subtype.ext hPH₀⟩

/-- Concrete randomized Primal→Dual reduction over any finite field `F` (`000063` Theorem 4.4):
given `(A, b) ∈ F^{(n+r) × n} × F^{n+r}`, if `A` has full column rank, samples a uniform
full-row-rank parity-check matrix `H` with `H * A = 0` and outputs `D(H, H *ᵥ b)`; otherwise
outputs `false`. -/
def primalToDualFieldRed {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n r : ℕ}
    (D : Matrix (Fin r) (Fin (n + r)) F × (Fin r → F) → Bool) :
    Matrix (Fin (n + r)) (Fin n) F × (Fin (n + r) → F) → PMF Bool :=
  fun (A, b) =>
    if hA : Function.Injective (Matrix.mulVec A) then
      haveI : Nonempty { H : Matrix (Fin r) (Fin (n + r)) F //
          H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) } := by
        rcases exists_equiv_fullRow_orth A hA with ⟨e⟩
        exact ⟨e.symm ⟨1, fun y => ⟨y, Matrix.one_mulVec y⟩⟩⟩
      (unifPMF { H : Matrix (Fin r) (Fin (n + r)) F //
          H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) }).map fun H =>
        D (H.1, H.1 *ᵥ b)
    else
      PMF.pure false

/-- **Random-Matrix Primal-LPN ↔ Dual-LPN Equivalence over Any Finite Field (`000063` Theorem 4.4)**:
For any finite field `F`, dimensions `n, r` with `r ≥ 1` (`m = n + r`), error distribution `χ`,
and Dual-LPN distinguisher `D`:
  `syndromeAdv (unifPMF (Matrix (Fin r) (Fin (n + r)) F)) χ D ≤`
  `(1 / (1 - |F|^{-r} / (|F| - 1))) · plainAdvRand F n (n + r) χ (primalToDualFieldRed D) + |F|^{-n} / (|F| - 1)`.
In particular, whenever `11 ≤ r`, the factor is `≤ 1001 / 1000 = 1.001`! -/
theorem primal_dual_random_field_pmf (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n r : ℕ) (hr : 1 ≤ r) (χ : PMF (Fin (n + r) → F))
    (D : Matrix (Fin r) (Fin (n + r)) F × (Fin r → F) → Bool) :
    syndromeAdv (unifPMF (Matrix (Fin r) (Fin (n + r)) F)) χ D ≤
      (1 / (1 - (Fintype.card F : ℝ) ^ (-(r : ℤ)) / ((Fintype.card F : ℝ) - 1))) *
        plainAdvRand F n (n + r) χ (primalToDualFieldRed D) +
      (Fintype.card F : ℝ) ^ (-(n : ℤ)) / ((Fintype.card F : ℝ) - 1) := by
  classical
  let qR : ℝ := (Fintype.card F : ℝ)
  have hcard2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqR2 : (2 : ℝ) ≤ qR := by dsimp only [qR]; exact_mod_cast hcard2
  have hqRpos : 0 < qR := by linarith
  have hqRm1 : 0 < qR - 1 := by linarith
  let FullCol : Finset (Matrix (Fin (n + r)) (Fin n) F) :=
    Finset.univ.filter (fun A => Function.Injective (Matrix.mulVec A))
  let FullRow : Finset (Matrix (Fin r) (Fin (n + r)) F) :=
    Finset.univ.filter (fun H => Function.Surjective (Matrix.mulVec H))
  let synGap (H : Matrix (Fin r) (Fin (n + r)) F) : ℝ :=
    ((χ.map fun e => D (H, H *ᵥ e)) true).toReal -
    (((unifPMF (Fin r → F)).map fun y => D (H, y)) true).toReal
  let cH : ℕ := Fintype.card { P : Matrix (Fin r) (Fin r) F // Function.Surjective (Matrix.mulVec P) }
  let cA : ℕ := Fintype.card { P : Matrix (Fin n) (Fin n) F // Function.Surjective (Matrix.mulVec P) }
  have hcHpos : 0 < cH := Fintype.card_pos_iff.mpr ⟨⟨1, fun y => ⟨y, Matrix.one_mulVec y⟩⟩⟩
  have hcApos : 0 < cA := Fintype.card_pos_iff.mpr ⟨⟨1, fun y => ⟨y, Matrix.one_mulVec y⟩⟩⟩
  -- Fiber cardinality of `H` given `A ∈ FullCol` is `cH`.
  have hfibH : ∀ A ∈ FullCol,
      (FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) F))).card = cH := by
    intro A hA
    have hAinj : Function.Injective (Matrix.mulVec A) := (Finset.mem_filter.mp hA).2
    rcases exists_equiv_fullRow_orth A hAinj with ⟨e⟩
    have h1 : (FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) F))).card =
        Fintype.card { H : Matrix (Fin r) (Fin (n + r)) F //
          H * A = (0 : Matrix (Fin r) (Fin n) F) ∧ Function.Surjective (Matrix.mulVec H) } := by
      rw [Fintype.card_subtype]
      congr 1; ext H; simp only [FullRow, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    rw [h1, Fintype.card_congr e]
  -- Fiber cardinality of `A` given `H ∈ FullRow` is `cA` (by transpose symmetry!).
  have hfibA : ∀ H ∈ FullRow,
      (FullCol.filter (fun A => H * A = (0 : Matrix (Fin r) (Fin n) F))).card = cA := by
    intro H hH
    have hHsurj : Function.Surjective (Matrix.mulVec H) := (Finset.mem_filter.mp hH).2
    have hHTinj : Function.Injective (Matrix.mulVec Hᵀ) := by
      rw [mulVec_injective_iff_transpose_surjective, Matrix.transpose_transpose]
      exact hHsurj
    -- Cast `n + r = r + n` via `Fin.cast (Nat.add_comm n r)` on rows of `Hᵀ`.
    let eCast : Fin (n + r) ≃ Fin (r + n) := finCongr (Nat.add_comm n r)
    let HT' : Matrix (Fin (r + n)) (Fin r) F := Matrix.of (fun i j => Hᵀ (eCast.symm i) j)
    have hHT'inj : Function.Injective (Matrix.mulVec HT') := by
      intro x₁ x₂ hEq
      apply hHTinj
      funext i
      have hi := congrFun hEq (eCast i)
      simpa [HT', Matrix.mulVec, dotProduct] using hi
    rcases exists_equiv_fullRow_orth HT' hHT'inj with ⟨e⟩
    have hbij :
        { A : Matrix (Fin (n + r)) (Fin n) F // H * A = 0 ∧ Function.Injective (Matrix.mulVec A) } ≃
        { B : Matrix (Fin n) (Fin (r + n)) F // B * HT' = 0 ∧ Function.Surjective (Matrix.mulVec B) } :=
      { toFun := fun A =>
          ⟨Matrix.of (fun i j => A.1 (eCast.symm j) i),
            by
              ext i k
              have hik := congrFun (congrFun A.2.1 k) i
              simp only [Matrix.mul_apply, Matrix.zero_apply] at hik ⊢
              change (∑ j : Fin (r + n), A.1 (eCast.symm j) i * HT' j k) = 0
              have hsum : ∑ j : Fin (r + n), A.1 (eCast.symm j) i * HT' j k =
                  ∑ j : Fin (n + r), H k j * A.1 j i := by
                refine Fintype.sum_bijective eCast.symm eCast.symm.bijective _ _ fun j => ?_
                simp [HT', Matrix.transpose_apply, mul_comm]
              rw [hsum, hik],
            by
              have hATs := (mulVec_injective_iff_transpose_surjective A.1).mp A.2.2
              intro y
              rcases hATs y with ⟨x, hx⟩
              refine ⟨fun j => x (eCast.symm j), ?_⟩
              funext i
              have hi := congrFun hx i
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hi ⊢
              change (∑ j : Fin (r + n), A.1 (eCast.symm j) i * x (eCast.symm j)) = y i
              have hsum : ∑ j : Fin (r + n), A.1 (eCast.symm j) i * x (eCast.symm j) =
                  ∑ j : Fin (n + r), A.1 j i * x j :=
                Fintype.sum_bijective eCast.symm eCast.symm.bijective _ _ fun _ => rfl
              rw [hsum, hi]⟩
        invFun := fun B =>
          ⟨Matrix.of (fun i j => B.1 j (eCast i)),
            by
              ext k i
              have hik := congrFun (congrFun B.2.1 i) k
              simp only [Matrix.mul_apply, Matrix.zero_apply] at hik ⊢
              change (∑ j : Fin (n + r), H k j * B.1 i (eCast j)) = 0
              have hsum : ∑ j : Fin (n + r), H k j * B.1 i (eCast j) =
                  ∑ j : Fin (r + n), B.1 i j * HT' j k := by
                refine Fintype.sum_bijective eCast eCast.bijective _ _ fun j => ?_
                simp [HT', Matrix.transpose_apply, mul_comm]
              rw [hsum, hik],
            by
              have hsurjT : Function.Surjective (Matrix.mulVec (Matrix.of (fun i j => B.1 j (eCast i)))ᵀ) := by
                intro y
                rcases B.2.2 y with ⟨x, hx⟩
                refine ⟨fun j => x (eCast j), ?_⟩
                funext i
                have hi := congrFun hx i
                simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hi ⊢
                change (∑ j : Fin (n + r), B.1 i (eCast j) * x (eCast j)) = y i
                have hsum : ∑ j : Fin (n + r), B.1 i (eCast j) * x (eCast j) =
                    ∑ j : Fin (r + n), B.1 i j * x j :=
                  Fintype.sum_bijective eCast eCast.bijective _ _ fun _ => rfl
                rw [hsum, hi]
              exact (mulVec_injective_iff_transpose_surjective _).mpr hsurjT⟩
        left_inv := fun A => by apply Subtype.ext; ext i j; simp
        right_inv := fun B => by apply Subtype.ext; ext i j; simp }
    have h1 : (FullCol.filter (fun A => H * A = (0 : Matrix (Fin r) (Fin n) F))).card =
        Fintype.card { A : Matrix (Fin (n + r)) (Fin n) F //
          H * A = (0 : Matrix (Fin r) (Fin n) F) ∧ Function.Injective (Matrix.mulVec A) } := by
      rw [Fintype.card_subtype]
      congr 1; ext A; simp only [FullCol, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    rw [h1, Fintype.card_congr hbij, Fintype.card_congr e]
  -- Double counting identity: `∑_{A ∈ FullCol} ∑_{H ∈ FullRow, HA=0} f H = cA * ∑_{H ∈ FullRow} f H`.
  have hdouble : ∀ f : Matrix (Fin r) (Fin (n + r)) F → ℝ,
      (∑ A ∈ FullCol, ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) F)), f H) =
      (cA : ℝ) * ∑ H ∈ FullRow, f H := by
    intro f
    have hswap :
        (∑ A ∈ FullCol, ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) F)), f H) =
        ∑ H ∈ FullRow, ∑ A ∈ FullCol.filter (fun A => H * A = (0 : Matrix (Fin r) (Fin n) F)), f H := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun H hH => ?_
    rw [Finset.sum_const, hfibA H hH, nsmul_eq_mul]
  -- In particular, `|FullCol| * cH = |FullRow| * cA`!
  have hcardRel : (FullCol.card : ℝ) * (cH : ℝ) = (FullRow.card : ℝ) * (cA : ℝ) := by
    have h1 := hdouble (fun _ => (1 : ℝ))
    have hlhs : (∑ A ∈ FullCol, ∑ _H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) F)), (1 : ℝ)) =
        (FullCol.card : ℝ) * (cH : ℝ) := by
      have hper : ∀ A ∈ FullCol,
          (∑ _H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) F)), (1 : ℝ)) = (cH : ℝ) := by
        intro A hA; rw [Finset.sum_const, hfibH A hA, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hper, Finset.sum_const, nsmul_eq_mul]
    rw [hlhs, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    linarith
  -- Compute exact probabilities `pCol = |FullCol| / |A_all|` and `pRow = |FullRow| / |H_all|`.
  let N_A : ℝ := (Fintype.card (Matrix (Fin (n + r)) (Fin n) F) : ℝ)
  let N_H : ℝ := (Fintype.card (Matrix (Fin r) (Fin (n + r)) F) : ℝ)
  have hNApos : 0 < N_A := by dsimp only [N_A]; exact_mod_cast Fintype.card_pos (α := Matrix (Fin (n + r)) (Fin n) F)
  have hNHpos : 0 < N_H := by dsimp only [N_H]; exact_mod_cast Fintype.card_pos (α := Matrix (Fin r) (Fin (n + r)) F)
  let pCol : ℝ := (FullCol.card : ℝ) / N_A
  let pRow : ℝ := (FullRow.card : ℝ) / N_H
  -- Bound `1 - pRow ≤ qR^{-n} / (qR - 1)` and `1 - pCol ≤ qR^{-r} / (qR - 1)`.
  have h1subRow : 1 - pRow ≤ qR ^ (-(n : ℤ)) / (qR - 1) := by
    have hfail := prob_not_surj_matrix_le F r (n + r)
    have hcompl :
        ∑ H : Matrix (Fin r) (Fin (n + r)) F,
          (unifPMF (Matrix (Fin r) (Fin (n + r)) F) H).toReal *
            @ite ℝ (¬ Function.Surjective (Matrix.mulVec H)) (Classical.propDecidable _) 1 0 =
        1 - pRow := by
      have hcardC : (Finset.univ.filter (fun H : Matrix (Fin r) (Fin (n + r)) F =>
          ¬ Function.Surjective (Matrix.mulVec H))).card =
          Fintype.card (Matrix (Fin r) (Fin (n + r)) F) - FullRow.card := by
        have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun H : Matrix (Fin r) (Fin (n + r)) F => Function.Surjective (Matrix.mulVec H))
        rw [Finset.card_univ] at hsum
        dsimp only [FullRow]; omega
      have hle : FullRow.card ≤ Fintype.card (Matrix (Fin r) (Fin (n + r)) F) := Finset.card_le_univ _
      have hfilt :
          (∑ H : Matrix (Fin r) (Fin (n + r)) F,
            (unifPMF (Matrix (Fin r) (Fin (n + r)) F) H).toReal *
              @ite ℝ (¬ Function.Surjective (Matrix.mulVec H)) (Classical.propDecidable _) 1 0) =
          ((Finset.univ.filter (fun H : Matrix (Fin r) (Fin (n + r)) F =>
            ¬ Function.Surjective (Matrix.mulVec H))).card : ℝ) / N_H := by
        dsimp only [N_H]
        simp_rw [unifPMF_toReal, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [hfilt, hcardC, Nat.cast_sub hle]
      dsimp only [pRow, N_H]; field_simp [hNHpos.ne']
    rw [← hcompl]
    have hpowEq : qR ^ r / ((qR - 1) * qR ^ (n + r)) = qR ^ (-(n : ℤ)) / (qR - 1) := by
      rw [_root_.zpow_neg, zpow_natCast, pow_add]
      field_simp [hqRpos.ne', hqRm1.ne']
    calc _ ≤ (qR ^ r - 1) / ((qR - 1) * qR ^ (n + r)) := hfail
      _ ≤ qR ^ r / ((qR - 1) * qR ^ (n + r)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = qR ^ (-(n : ℤ)) / (qR - 1) := hpowEq
  have h1subCol : 1 - pCol ≤ qR ^ (-(r : ℤ)) / (qR - 1) := by
    have hfail := prob_not_surj_matrix_le F n (n + r)
    have hcompl :
        ∑ M : Matrix (Fin n) (Fin (n + r)) F,
          (unifPMF (Matrix (Fin n) (Fin (n + r)) F) M).toReal *
            @ite ℝ (¬ Function.Surjective (Matrix.mulVec M)) (Classical.propDecidable _) 1 0 =
        1 - pCol := by
      have hcardT : (Finset.univ.filter (fun M : Matrix (Fin n) (Fin (n + r)) F =>
          Function.Surjective (Matrix.mulVec M))).card = FullCol.card := by
        refine Finset.card_bij (fun M _ => Mᵀ) ?_ ?_ ?_
        · intro M hM
          simp only [FullCol, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
          rw [mulVec_injective_iff_transpose_surjective, Matrix.transpose_transpose]
          exact hM
        · intro M₁ _ M₂ _ hEq
          simpa using congrArg Matrix.transpose hEq
        · intro A hA
          simp only [FullCol, Finset.mem_filter, Finset.mem_univ, true_and] at hA
          refine ⟨Aᵀ, ?_, Matrix.transpose_transpose A⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (mulVec_injective_iff_transpose_surjective A).mp hA
      have hcardMatEq : Fintype.card (Matrix (Fin n) (Fin (n + r)) F) =
          Fintype.card (Matrix (Fin (n + r)) (Fin n) F) :=
        Fintype.card_congr ⟨Matrix.transpose, Matrix.transpose, Matrix.transpose_transpose,
          Matrix.transpose_transpose⟩
      have hcardC : (Finset.univ.filter (fun M : Matrix (Fin n) (Fin (n + r)) F =>
          ¬ Function.Surjective (Matrix.mulVec M))).card =
          Fintype.card (Matrix (Fin (n + r)) (Fin n) F) - FullCol.card := by
        have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun M : Matrix (Fin n) (Fin (n + r)) F => Function.Surjective (Matrix.mulVec M))
        rw [Finset.card_univ, hcardT, hcardMatEq] at hsum
        omega
      have hle : FullCol.card ≤ Fintype.card (Matrix (Fin (n + r)) (Fin n) F) := Finset.card_le_univ _
      have hfilt :
          (∑ M : Matrix (Fin n) (Fin (n + r)) F,
            (unifPMF (Matrix (Fin n) (Fin (n + r)) F) M).toReal *
              @ite ℝ (¬ Function.Surjective (Matrix.mulVec M)) (Classical.propDecidable _) 1 0) =
          ((Finset.univ.filter (fun M : Matrix (Fin n) (Fin (n + r)) F =>
            ¬ Function.Surjective (Matrix.mulVec M))).card : ℝ) / N_A := by
        dsimp only [N_A]
        simp_rw [unifPMF_toReal, hcardMatEq, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [hfilt, hcardC, Nat.cast_sub hle]
      dsimp only [pCol, N_A]; field_simp [hNApos.ne']
    rw [← hcompl]
    have hpowEq : qR ^ n / ((qR - 1) * qR ^ (n + r)) = qR ^ (-(r : ℤ)) / (qR - 1) := by
      rw [_root_.zpow_neg, zpow_natCast, pow_add]
      field_simp [hqRpos.ne', hqRm1.ne']
    calc _ ≤ (qR ^ n - 1) / ((qR - 1) * qR ^ (n + r)) := hfail
      _ ≤ qR ^ n / ((qR - 1) * qR ^ (n + r)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = qR ^ (-(r : ℤ)) / (qR - 1) := hpowEq
  have hdenomPos : 0 < 1 - qR ^ (-(r : ℤ)) / (qR - 1) := by
    have hr1 : (2 : ℝ) ≤ qR ^ r := by
      calc (2 : ℝ) ≤ qR := hqR2
        _ = qR ^ 1 := (pow_one _).symm
        _ ≤ qR ^ r := pow_le_pow_right₀ (by linarith) hr
    have hlt1 : qR ^ (-(r : ℤ)) / (qR - 1) ≤ 1 / 2 := by
      rw [_root_.zpow_neg, zpow_natCast, inv_eq_one_div, div_div,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : (1 : ℝ) ≤ qR - 1 := by linarith
      nlinarith
    linarith
  have hpColPos : 0 < pCol := by linarith
  have hpRowLe1 : pRow ≤ 1 := by
    dsimp only [pRow]
    rw [div_le_one hNHpos]
    dsimp only [N_H]
    exact_mod_cast Finset.card_le_univ FullRow
  have hpRowNn : 0 ≤ pRow := div_nonneg (Nat.cast_nonneg _) hNHpos.le
  have hFullRowPos : (0 : ℝ) < (FullRow.card : ℝ) := by
    have hColCardPos : (0 : ℝ) < (FullCol.card : ℝ) := by
      dsimp only [pCol] at hpColPos
      exact (div_pos_iff_of_pos_right hNApos).mp hpColPos
    have : (0 : ℝ) < (FullCol.card : ℝ) * (cH : ℝ) := mul_pos hColCardPos (by exact_mod_cast hcHpos)
    rw [hcardRel] at this
    exact (mul_pos_iff_of_pos_right (by exact_mod_cast hcApos)).mp this
  -- Compute exact advantage of `primalToDualFieldRed D` on `Plain_F(n, n + r, χ)`.
  have hredDiff :
      ((noisyDist (unifPMF (Matrix (Fin (n + r)) (Fin n) F)) (unifPMF (Fin n → F)) χ).bind
        (primalToDualFieldRed D) true).toReal -
      ((unifInstanceDist (unifPMF (Matrix (Fin (n + r)) (Fin n) F))).bind
        (primalToDualFieldRed D) true).toReal =
      (pCol / pRow) * ((1 / N_H) * ∑ H ∈ FullRow, synGap H) := by
    have hreal :
        ((noisyDist (unifPMF (Matrix (Fin (n + r)) (Fin n) F)) (unifPMF (Fin n → F)) χ).bind
          (primalToDualFieldRed D) true).toReal =
        (1 / N_A) * ∑ A ∈ FullCol, ((cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) F)),
          ((χ.map fun e => D (H, H *ᵥ e)) true).toReal) := by
      unfold noisyDist
      rw [PMF.bind_bind, pmf_bind_toReal]
      have hperA : ∀ A : Matrix (Fin (n + r)) (Fin n) F,
          (((unifPMF (Fin n → F)).bind fun s => χ.bind fun e =>
            primalToDualFieldRed D (A, A *ᵥ s + e)) true).toReal =
          if A ∈ FullCol then
            (cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) F)),
              ((χ.map fun e => D (H, H *ᵥ e)) true).toReal
          else 0 := by
        intro A
        by_cases hA : Function.Injective (Matrix.mulVec A)
        · have hmem : A ∈ FullCol := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
          rw [ite_eq_left hmem]
          have : Nonempty { H : Matrix (Fin r) (Fin (n + r)) F //
              H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) } := by
            rcases exists_equiv_fullRow_orth A hA with ⟨e⟩
            exact ⟨e.symm ⟨1, fun y => ⟨y, Matrix.one_mulVec y⟩⟩⟩
          have hstep :
              ((unifPMF (Fin n → F)).bind fun s => χ.bind fun e =>
                primalToDualFieldRed D (A, A *ᵥ s + e)) =
              (unifPMF { H : Matrix (Fin r) (Fin (n + r)) F //
                  H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) }).bind fun H =>
                χ.map fun e => D (H.1, H.1 *ᵥ e) := by
            unfold primalToDualFieldRed
            simp only [dite_eq_left hA]
            have h1 : ∀ s : Fin n → F,
                (χ.bind fun e => (unifPMF { H : Matrix (Fin r) (Fin (n + r)) F //
                    H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) }).map fun H =>
                    D (H.1, H.1 *ᵥ (A *ᵥ s + e))) =
                (unifPMF { H : Matrix (Fin r) (Fin (n + r)) F //
                    H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) }).bind fun H =>
                  χ.map fun e => D (H.1, H.1 *ᵥ e) := by
              intro s
              rw [pmf_bind_map_comm]
              refine congrArg _ (funext fun H => ?_)
              congr 1; funext e
              rw [parity_check_cancels_secret H.1 A H.2.1 s e]
            simp_rw [h1, PMF.bind_const]
          rw [hstep, pmf_bind_toReal]
          have hcardSub : Fintype.card { H : Matrix (Fin r) (Fin (n + r)) F //
              H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) } = cH := by
            rcases exists_equiv_fullRow_orth A hA with ⟨e⟩
            exact Fintype.card_congr e
          simp_rw [unifPMF_toReal, hcardSub, ← Finset.mul_sum]
          congr 1
          refine Finset.sum_bij (fun H _ => H.1) ?_ ?_ ?_ ?_
          · intro H _
            simp only [FullRow, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨H.2.2, H.2.1⟩
          · intro H₁ _ H₂ _ hEq; exact Subtype.ext hEq
          · intro H hH
            simp only [FullRow, Finset.mem_filter, Finset.mem_univ, true_and] at hH
            exact ⟨⟨H, hH.2, hH.1⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        · have hmem : A ∉ FullCol := by simp [FullCol, hA]
          rw [ite_eq_right hmem]
          unfold primalToDualFieldRed
          simp only [dite_eq_right hA, PMF.bind_const, PMF.pure_apply]
          simp
      simp_rw [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      have hrewrite :
          (∑ A : Matrix (Fin (n + r)) (Fin n) F,
            (unifPMF (Matrix (Fin (n + r)) (Fin n) F) A).toReal *
              (((unifPMF (Fin n → F)).bind fun s => χ.bind fun e =>
                primalToDualFieldRed D (A, A *ᵥ s + e)) true).toReal) =
          (1 / N_A) * ∑ A ∈ FullCol, ((cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) F)),
            ((χ.map fun e => D (H, H *ᵥ e)) true).toReal) := by
        dsimp only [N_A]
        simp_rw [hperA, unifPMF_toReal, mul_ite, mul_zero, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum, one_div]
      exact hrewrite
    have hunif :
        ((unifInstanceDist (unifPMF (Matrix (Fin (n + r)) (Fin n) F))).bind
          (primalToDualFieldRed D) true).toReal =
        (1 / N_A) * ∑ A ∈ FullCol, ((cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) F)),
          (((unifPMF (Fin r → F)).map fun y => D (H, y)) true).toReal) := by
      unfold unifInstanceDist
      rw [PMF.bind_bind, pmf_bind_toReal]
      have hperA : ∀ A : Matrix (Fin (n + r)) (Fin n) F,
          (((unifPMF (Fin (n + r) → F)).bind fun b =>
            primalToDualFieldRed D (A, b)) true).toReal =
          if A ∈ FullCol then
            (cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) F)),
              (((unifPMF (Fin r → F)).map fun y => D (H, y)) true).toReal
          else 0 := by
        intro A
        by_cases hA : Function.Injective (Matrix.mulVec A)
        · have hmem : A ∈ FullCol := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
          rw [ite_eq_left hmem]
          have : Nonempty { H : Matrix (Fin r) (Fin (n + r)) F //
              H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) } := by
            rcases exists_equiv_fullRow_orth A hA with ⟨e⟩
            exact ⟨e.symm ⟨1, fun y => ⟨y, Matrix.one_mulVec y⟩⟩⟩
          have hstep :
              ((unifPMF (Fin (n + r) → F)).bind fun b =>
                primalToDualFieldRed D (A, b)) =
              (unifPMF { H : Matrix (Fin r) (Fin (n + r)) F //
                  H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) }).bind fun H =>
                (unifPMF (Fin r → F)).map fun y => D (H.1, y) := by
            unfold primalToDualFieldRed
            simp only [dite_eq_left hA]
            rw [pmf_bind_map_comm]
            refine congrArg _ (funext fun H => ?_)
            let φ : (Fin (n + r) → F) →+ (Fin r → F) :=
              { toFun := Matrix.mulVec H.1
                map_zero' := Matrix.mulVec_zero H.1
                map_add' := Matrix.mulVec_add H.1 }
            have hHhom := unifPMF_map_surjective_addMonoidHom φ H.2.2
            have hcomp : ((unifPMF (Fin (n + r) → F)).map fun b => D (H.1, H.1 *ᵥ b)) =
                ((unifPMF (Fin (n + r) → F)).map φ).map fun y => D (H.1, y) := by
              rw [PMF.map_comp]; rfl
            rw [hcomp, hHhom]
          rw [hstep, pmf_bind_toReal]
          have hcardSub : Fintype.card { H : Matrix (Fin r) (Fin (n + r)) F //
              H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) } = cH := by
            rcases exists_equiv_fullRow_orth A hA with ⟨e⟩
            exact Fintype.card_congr e
          simp_rw [unifPMF_toReal, hcardSub, ← Finset.mul_sum]
          congr 1
          refine Finset.sum_bij (fun H _ => H.1) ?_ ?_ ?_ ?_
          · intro H _
            simp only [FullRow, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨H.2.2, H.2.1⟩
          · intro H₁ _ H₂ _ hEq; exact Subtype.ext hEq
          · intro H hH
            simp only [FullRow, Finset.mem_filter, Finset.mem_univ, true_and] at hH
            exact ⟨⟨H, hH.2, hH.1⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        · have hmem : A ∉ FullCol := by simp [FullCol, hA]
          rw [ite_eq_right hmem]
          unfold primalToDualFieldRed
          simp only [dite_eq_right hA, PMF.bind_const, PMF.pure_apply]
          simp
      simp_rw [PMF.bind_map, Function.comp_def]
      dsimp only [N_A]
      simp_rw [hperA, unifPMF_toReal, mul_ite, mul_zero, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum, one_div]
    rw [hreal, hunif, ← mul_sub, ← Finset.sum_sub_distrib]
    have hsubA :
        (∑ A ∈ FullCol,
          ((cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) F)),
              ((χ.map fun e => D (H, H *ᵥ e)) true).toReal -
           (cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) F)),
              (((unifPMF (Fin r → F)).map fun y => D (H, y)) true).toReal)) =
        (cH : ℝ)⁻¹ * ((cA : ℝ) * ∑ H ∈ FullRow, synGap H) := by
      have h1 : ∀ A ∈ FullCol,
          ((cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) F)),
              ((χ.map fun e => D (H, H *ᵥ e)) true).toReal -
           (cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) F)),
              (((unifPMF (Fin r → F)).map fun y => D (H, y)) true).toReal) =
          (cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) F)), synGap H := by
        intro A _
        rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hdouble synGap]
    rw [hsubA]
    have hcoeff : (1 / N_A) * ((cH : ℝ)⁻¹ * (cA : ℝ)) = (pCol / pRow) * (1 / N_H) := by
      have hcHne : (cH : ℝ) ≠ 0 := by exact_mod_cast hcHpos.ne'
      have hpRowPos : 0 < pRow := div_pos hFullRowPos hNHpos
      dsimp only [pCol, pRow]
      field_simp [hNApos.ne', hNHpos.ne', hcHne, hFullRowPos.ne']
      linarith [hcardRel]
    calc (1 / N_A) * ((cH : ℝ)⁻¹ * ((cA : ℝ) * ∑ H ∈ FullRow, synGap H))
        = ((1 / N_A) * ((cH : ℝ)⁻¹ * (cA : ℝ))) * ∑ H ∈ FullRow, synGap H := by ring
      _ = ((pCol / pRow) * (1 / N_H)) * ∑ H ∈ FullRow, synGap H := by rw [hcoeff]
      _ = (pCol / pRow) * ((1 / N_H) * ∑ H ∈ FullRow, synGap H) := by ring
  -- Express `syndromeAdv` as `|(1 / N_H) * ∑_{H ∈ FullRow} synGap H + (1 / N_H) * ∑_{H ∉ FullRow} synGap H|`.
  have hsynEq :
      syndromeAdv (unifPMF (Matrix (Fin r) (Fin (n + r)) F)) χ D =
      |(1 / N_H) * ∑ H ∈ FullRow, synGap H +
       (1 / N_H) * ∑ H ∈ Finset.univ.filter (fun H => ¬ Function.Surjective (Matrix.mulVec H)),
         synGap H| := by
    unfold syndromeAdv syndromeDist unifSyndromeDist
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [pmf_bind_toReal, pmf_bind_toReal, ← Finset.sum_sub_distrib]
    have h1 :
        (∑ H : Matrix (Fin r) (Fin (n + r)) F,
          ((unifPMF (Matrix (Fin r) (Fin (n + r)) F) H).toReal *
              ((χ.map fun e => D (H, H *ᵥ e)) true).toReal -
           (unifPMF (Matrix (Fin r) (Fin (n + r)) F) H).toReal *
              (((unifPMF (Fin r → F)).map fun y => D (H, y)) true).toReal)) =
        (1 / N_H) * ∑ H : Matrix (Fin r) (Fin (n + r)) F, synGap H := by
      dsimp only [N_H, synGap]
      simp_rw [unifPMF_toReal, ← mul_sub, ← Finset.mul_sum, one_div]
    rw [h1, ← mul_add]
    congr 2
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun H : Matrix (Fin r) (Fin (n + r)) F => Function.Surjective (Matrix.mulVec H)) synGap).symm
  have hgapLe1 : ∀ H : Matrix (Fin r) (Fin (n + r)) F, |synGap H| ≤ 1 := by
    intro H
    dsimp only [synGap]
    have ha0 := pmf_toReal_nonneg (χ.map fun e => D (H, H *ᵥ e)) true
    have ha1 := pmf_toReal_le_one (χ.map fun e => D (H, H *ᵥ e)) true
    have hb0 := pmf_toReal_nonneg ((unifPMF (Fin r → F)).map fun y => D (H, y)) true
    have hb1 := pmf_toReal_le_one ((unifPMF (Fin r → F)).map fun y => D (H, y)) true
    rw [abs_le]; constructor <;> linarith
  have hbadTerm :
      |(1 / N_H) * ∑ H ∈ Finset.univ.filter (fun H => ¬ Function.Surjective (Matrix.mulVec H)),
        synGap H| ≤ 1 - pRow := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hcardC : (Finset.univ.filter (fun H : Matrix (Fin r) (Fin (n + r)) F =>
        ¬ Function.Surjective (Matrix.mulVec H))).card =
        Fintype.card (Matrix (Fin r) (Fin (n + r)) F) - FullRow.card := by
      have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun H : Matrix (Fin r) (Fin (n + r)) F => Function.Surjective (Matrix.mulVec H))
      rw [Finset.card_univ] at hsum; dsimp only [FullRow]; omega
    have hle : FullRow.card ≤ Fintype.card (Matrix (Fin r) (Fin (n + r)) F) := Finset.card_le_univ _
    calc (1 / N_H) * |∑ H ∈ Finset.univ.filter (fun H => ¬ Function.Surjective (Matrix.mulVec H)), synGap H|
        ≤ (1 / N_H) * ∑ H ∈ Finset.univ.filter (fun H => ¬ Function.Surjective (Matrix.mulVec H)), |synGap H| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / N_H) * ∑ _H ∈ Finset.univ.filter (fun H => ¬ Function.Surjective (Matrix.mulVec H)), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ => hgapLe1 H) (by positivity)
      _ = 1 - pRow := by
          rw [Finset.sum_const, hcardC, nsmul_eq_mul, mul_one, Nat.cast_sub hle]
          dsimp only [pRow, N_H]; field_simp [hNHpos.ne']
  have hgoodTerm :
      |(1 / N_H) * ∑ H ∈ FullRow, synGap H| ≤
      (1 / (1 - qR ^ (-(r : ℤ)) / (qR - 1))) *
        plainAdvRand F n (n + r) χ (primalToDualFieldRed D) := by
    have hpRowPos : 0 < pRow := div_pos hFullRowPos hNHpos
    have hEq : (1 / N_H) * ∑ H ∈ FullRow, synGap H =
        (pRow / pCol) *
          (((noisyDist (unifPMF (Matrix (Fin (n + r)) (Fin n) F)) (unifPMF (Fin n → F)) χ).bind
              (primalToDualFieldRed D) true).toReal -
           ((unifInstanceDist (unifPMF (Matrix (Fin (n + r)) (Fin n) F))).bind
              (primalToDualFieldRed D) true).toReal) := by
      rw [hredDiff]
      field_simp [hpColPos.ne', hpRowPos.ne']
    rw [hEq, abs_mul, abs_of_nonneg (div_nonneg hpRowNn hpColPos.le)]
    change (pRow / pCol) * plainAdvRand F n (n + r) χ (primalToDualFieldRed D) ≤ _
    have hratio : pRow / pCol ≤ 1 / (1 - qR ^ (-(r : ℤ)) / (qR - 1)) := by
      calc pRow / pCol ≤ 1 / pCol := div_le_div_of_nonneg_right hpRowLe1 hpColPos.le
        _ ≤ 1 / (1 - qR ^ (-(r : ℤ)) / (qR - 1)) :=
            one_div_le_one_div_of_le hdenomPos (by linarith)
    exact mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
  rw [hsynEq]
  exact le_trans (abs_add_le _ _) (add_le_add hgoodTerm (le_trans hbadTerm h1subRow))

/-! ### 5. Hybrid LWE+LPN & `F_2`-LPN → `Z_{2^λ}`-LPN (`000063` Thm 6.1 & `LWYY24` Thm 5) -/

/-- Lift a binary entry `x : ZMod 2` to `{0, 1}` inside `ZMod q`. -/
def liftBit (q : ℕ) (x : ZMod 2) : ZMod q :=
  (x.val : ZMod q)

/-- Lift a binary vector `v : Fin m → ZMod 2` coordinatewise into `Fin m → ZMod q`. -/
def liftVec (q : ℕ) {m : ℕ} (v : Fin m → ZMod 2) : Fin m → ZMod q :=
  fun i => liftBit q (v i)

/-- Lift a binary matrix `A₀ : Matrix (Fin m) (Fin n) (ZMod 2)` entrywise into `ZMod q`. -/
def liftMat (q : ℕ) {m n : ℕ} (A₀ : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Matrix (Fin m) (Fin n) (ZMod q) :=
  fun i j => liftBit q (A₀ i j)

/-- Uniform distribution on `w` consecutive integers `[a, a + w - 1]` reduced into `ZMod q`. -/
def uniformIntervalPMF (w q : ℕ) [NeZero w] (a : ℤ) : PMF (ZMod q) :=
  (unifPMF (Fin w)).map (fun i => ((a + (i.val : ℤ) : ℤ) : ZMod q))

/-- Sparse upper-bit error distribution `w · ∑_{i < j} 2^i · liftVec(x_i)` for `j` independent
binary noise layers `x_i ← χ₂` (`000063` Theorem 6.1 & `LWYY24` Theorem 5). -/
def sparseLayerErrPMF (w k : ℕ) {m : ℕ} (χ₂ : PMF (Fin m → ZMod 2)) :
    ℕ → PMF (Fin m → ZMod (w * 2 ^ k))
  | 0 => PMF.pure 0
  | j + 1 =>
    (sparseLayerErrPMF w k χ₂ j).bind fun e =>
      χ₂.map fun x => e + (((2 ^ j * w : ℕ) : ZMod (w * 2 ^ k))) • liftVec (w * 2 ^ k) x

/-- Single-call oracle reduction for `000063` Theorem 6.1(a): adds independent sparse error
`e_sparse` to LWE labels. -/
def hybridFromLWERed {R : Type*} [CommRing R] {n m : ℕ}
    (e_sparse : PMF (Fin m → R))
    (D : Matrix (Fin m) (Fin n) R × (Fin m → R) → Bool) :
    Matrix (Fin m) (Fin n) R × (Fin m → R) → PMF Bool :=
  fun (A, b) => e_sparse.map fun e_sp => D (A, b + e_sp)

/-- **Hybrid LWE+LPN from LWE (`000063` Theorem 6.1(a))**:
Adding any independent sparse error distribution `e_sparse` to LWE labels reduces
`Plain_{ZMod q}(n, m, ψ)` to `Plain_{ZMod q}(n, m, ψ * e_sparse)` with **EXACT bound `ε`**
(ZERO advantage loss)! -/
theorem hybrid_lwe_lpn_from_lwe_pmf {w k n m : ℕ} [NeZero (w * 2 ^ k)]
    (ψ_u : PMF (Fin m → ZMod (w * 2 ^ k)))
    (χ₂ : PMF (Fin m → ZMod 2))
    (D : Matrix (Fin m) (Fin n) (ZMod (w * 2 ^ k)) × (Fin m → ZMod (w * 2 ^ k)) → Bool) :
    let e_sp := sparseLayerErrPMF w k χ₂ k
    plainAdv (ZMod (w * 2 ^ k)) n m (addPMF ψ_u e_sp) D =
      plainAdvRand (ZMod (w * 2 ^ k)) n m ψ_u (hybridFromLWERed e_sp D) := by
  intro e_sp
  have hreal :
      (noisyDist (unifPMF (Matrix (Fin m) (Fin n) (ZMod (w * 2 ^ k))))
        (unifPMF (Fin n → ZMod (w * 2 ^ k))) ψ_u).bind (hybridFromLWERed e_sp D) =
      (noisyDist (unifPMF (Matrix (Fin m) (Fin n) (ZMod (w * 2 ^ k))))
        (unifPMF (Fin n → ZMod (w * 2 ^ k))) (addPMF ψ_u e_sp)).map D := by
    simp only [noisyDist, addPMF, hybridFromLWERed, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
      PMF.map_comp, Function.comp_def]
    refine congrArg _ (funext fun A => ?_)
    refine congrArg _ (funext fun s => ?_)
    refine congrArg _ (funext fun u => ?_)
    congr 1; funext e
    rw [add_assoc]
  have hunif :
      (unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) (ZMod (w * 2 ^ k))))).bind
        (hybridFromLWERed e_sp D) =
      (unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) (ZMod (w * 2 ^ k))))).map D := by
    simp only [unifInstanceDist, hybridFromLWERed, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
      PMF.map_comp, Function.comp_def]
    refine congrArg _ (funext fun A => ?_)
    rw [pmf_bind_map_comm (unifPMF (Fin m → ZMod (w * 2 ^ k))) e_sp]
    have hconst : ∀ e : Fin m → ZMod (w * 2 ^ k),
        ((unifPMF (Fin m → ZMod (w * 2 ^ k))).map fun b => D (A, b + e)) =
        ((unifPMF (Fin m → ZMod (w * 2 ^ k))).map fun b => D (A, b)) := by
      intro e
      have hsh := unifPMF_map_add_right (G := Fin m → ZMod (w * 2 ^ k)) e
      conv_rhs => rw [← hsh, PMF.map_comp]
      rfl
    simp_rw [hconst, PMF.bind_const]
  unfold plainAdv plainAdvRand noisyAdvRand
  change |(((noisyDist _ _ (addPMF ψ_u e_sp)).map D) true).toReal -
          (((unifInstanceDist _).map D) true).toReal| = _
  rw [← hreal, ← hunif]

/-- Helper: for `w ≥ 1, k ≥ 1`, `(i, v) ↦ (a + i) + w · v` pushes `U(Fin w) × U(ZMod (w * 2^k))`
identically to `U(ZMod (w * 2^k))`. -/
private theorem unifInterval_add_w_mul_unif {w k : ℕ} [NeZero w] [NeZero (w * 2 ^ k)]
    (hw : 0 < w) (a : ℤ) :
    (prodPMF (unifPMF (Fin w)) (unifPMF (ZMod (w * 2 ^ k)))).map
      (fun iv => (((a + (iv.1.val : ℤ) : ℤ) : ZMod (w * 2 ^ k))) +
        ((w : ZMod (w * 2 ^ k)) * iv.2)) =
    unifPMF (ZMod (w * 2 ^ k)) := by
  rw [prodPMF_unif]
  refine unifPMF_map_const_fibers _ w fun y => ?_
  set d : ZMod (w * 2 ^ k) := y - (a : ZMod (w * 2 ^ k))
  let i₀ : Fin w := ⟨d.val % w, Nat.mod_lt _ hw⟩
  let q₀ : ℕ := d.val / w
  have hdv : d.val = i₀.val + w * q₀ := by
    dsimp only [i₀, q₀]
    linarith [Nat.div_add_mod d.val w]
  have hcard :
      (Finset.univ.filter (fun iv : Fin w × ZMod (w * 2 ^ k) =>
        ((a + (iv.1.val : ℤ) : ℤ) : ZMod (w * 2 ^ k)) + (w : ZMod (w * 2 ^ k)) * iv.2 = y)).card =
      (Finset.univ : Finset (Fin w)).card := by
    refine Finset.card_bij
      (fun iv _ =>
        ⟨((iv.2 - (q₀ : ZMod (w * 2 ^ k))).val) / (2 ^ k),
          (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ k)).mpr
            (by simpa [Nat.mul_comm] using ZMod.val_lt _)⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro ⟨i₁, v₁⟩ h₁ ⟨i₂, v₂⟩ h₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have hmod : ∀ (i : Fin w) (v : ZMod (w * 2 ^ k)),
          ((a + (i.val : ℤ) : ℤ) : ZMod (w * 2 ^ k)) + (w : ZMod (w * 2 ^ k)) * v = y →
          i = i₀ ∧ (2 ^ k) ∣ (v - (q₀ : ZMod (w * 2 ^ k))).val := by
        intro i v hv
        have hsub : ((i.val : ℕ) : ZMod (w * 2 ^ k)) + (w : ZMod (w * 2 ^ k)) * v = d := by
          dsimp only [d]; push_cast at hv; linear_combination hv
        have hnat : (i.val + w * v.val) % (w * 2 ^ k) = d.val := by
          have hcast := congrArg ZMod.val hsub
          rw [← ZMod.val_natCast (n := w * 2 ^ k) (i.val + w * v.val), ← hcast]
          congr 1
          push_cast; simp
        have himod : i.val = d.val % w := by
          have h1 : (i.val + w * v.val) % w = d.val % w := by
            rw [← hnat, Nat.mod_mul_right_mod]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt] at h1
          exact h1
        have hiEq : i = i₀ := Fin.ext himod
        have hmul0 : (w : ZMod (w * 2 ^ k)) * (v - (q₀ : ZMod (w * 2 ^ k))) = 0 := by
          have hdEq : d = ((i₀.val : ℕ) : ZMod (w * 2 ^ k)) + (w : ZMod (w * 2 ^ k)) * (q₀ : ZMod (w * 2 ^ k)) := by
            rw [← ZMod.natCast_zmod_val d, hdv]; push_cast; rfl
          rw [hiEq, hdEq] at hsub
          linear_combination hsub
        have hdvd : (w * 2 ^ k) ∣ w * (v - (q₀ : ZMod (w * 2 ^ k))).val := by
          have hcast : ((w * (v - (q₀ : ZMod (w * 2 ^ k))).val : ℕ) : ZMod (w * 2 ^ k)) = 0 := by
            push_cast; simpa [ZMod.natCast_zmod_val] using hmul0
          exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
        exact ⟨hiEq, (Nat.mul_dvd_mul_iff_left hw).mp hdvd⟩
      rcases hmod i₁ v₁ h₁ with ⟨hi₁, hdvd₁⟩
      rcases hmod i₂ v₂ h₂ with ⟨hi₂, hdvd₂⟩
      have hdivEq : (v₁ - (q₀ : ZMod (w * 2 ^ k))).val / 2 ^ k =
          (v₂ - (q₀ : ZMod (w * 2 ^ k))).val / 2 ^ k := by
        simpa [Fin.ext_iff] using hEq
      have hvalEq : (v₁ - (q₀ : ZMod (w * 2 ^ k))).val = (v₂ - (q₀ : ZMod (w * 2 ^ k))).val := by
        rw [← Nat.mul_div_cancel' hdvd₁, ← Nat.mul_div_cancel' hdvd₂, hdivEq]
      have hvEq : v₁ = v₂ := sub_left_inj.mp (ZMod.val_injective _ hvalEq)
      exact Prod.ext (hi₁.trans hi₂.symm) hvEq
    · intro t _
      let v : ZMod (w * 2 ^ k) := (q₀ : ZMod (w * 2 ^ k)) + ((t.val * 2 ^ k : ℕ) : ZMod (w * 2 ^ k))
      refine ⟨(i₀, v), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hwt : (w : ZMod (w * 2 ^ k)) * ((t.val * 2 ^ k : ℕ) : ZMod (w * 2 ^ k)) = 0 := by
          have h1 : (w : ZMod (w * 2 ^ k)) * ((t.val * 2 ^ k : ℕ) : ZMod (w * 2 ^ k)) =
              ((t.val * (w * 2 ^ k) : ℕ) : ZMod (w * 2 ^ k)) := by push_cast; ring
          rw [h1, Nat.cast_mul, ZMod.natCast_self, mul_zero]
        have hdEq : d = ((i₀.val : ℕ) : ZMod (w * 2 ^ k)) + (w : ZMod (w * 2 ^ k)) * (q₀ : ZMod (w * 2 ^ k)) := by
          rw [← ZMod.natCast_zmod_val d, hdv]; push_cast; rfl
        dsimp only [v]
        rw [mul_add, hwt, add_zero]
        have hsumY : ((a + (i₀.val : ℤ) : ℤ) : ZMod (w * 2 ^ k)) + (w : ZMod (w * 2 ^ k)) * (q₀ : ZMod (w * 2 ^ k)) =
            (a : ZMod (w * 2 ^ k)) + d := by
          rw [hdEq]; push_cast; ring
        rw [hsumY]
        dsimp only [d]; ring
      · apply Fin.ext
        dsimp only [v]
        rw [add_sub_cancel_left]
        have hlt : t.val * 2 ^ k < w * 2 ^ k := Nat.mul_lt_mul_of_pos_right t.isLt (by positivity)
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ (by positivity)]
  simpa using hcard

/-- Helper: for any positive even modulus `q`, `(b, v) ↦ liftBit q b + 2 * v` pushes
`U(ZMod 2) × U(ZMod q)` identically to `U(ZMod q)`. -/
private theorem liftBit_add_two_mul_unif {q : ℕ} [NeZero q] (hqPos : 0 < q) (hEven : 2 ∣ q) :
    (prodPMF (unifPMF (ZMod 2)) (unifPMF (ZMod q))).map
      (fun bv => liftBit q bv.1 + 2 * bv.2) = unifPMF (ZMod q) := by
  set q' := q / 2
  have hqEq : 2 * q' = q := Nat.mul_div_cancel' hEven
  have hq'Pos : 0 < q' := by omega
  rw [prodPMF_unif]
  refine unifPMF_map_const_fibers _ 2 fun y => ?_
  let b₀ : ZMod 2 := (y.val % 2 : ℕ)
  let r₀ : ℕ := y.val / 2
  have hyv : y.val = b₀.val + 2 * r₀ := by
    have hlt2 : y.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hbval : b₀.val = y.val % 2 := ZMod.val_natCast_of_lt hlt2
    dsimp only [r₀]
    rw [hbval]
    linarith [Nat.div_add_mod y.val 2]
  have hcard : (Finset.univ.filter (fun bv : ZMod 2 × ZMod q =>
      liftBit q bv.1 + 2 * bv.2 = y)).card = (Finset.univ : Finset (Fin 2)).card := by
    refine Finset.card_bij
      (fun bv _ =>
        ⟨((bv.2 - (r₀ : ZMod q)).val) / q',
          (Nat.div_lt_iff_lt_mul hq'Pos).mpr (by rw [hqEq]; exact ZMod.val_lt _)⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro ⟨b₁, v₁⟩ h₁ ⟨b₂, v₂⟩ h₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have hsol : ∀ (b : ZMod 2) (v : ZMod q),
          liftBit q b + 2 * v = y →
          b = b₀ ∧ q' ∣ (v - (r₀ : ZMod q)).val := by
        intro b v hv
        have hnat : (b.val + 2 * v.val) % q = y.val := by
          have hc := congrArg ZMod.val hv
          rw [← ZMod.val_natCast (n := q) (b.val + 2 * v.val)]
          rw [← hc]
          congr 1
          simp [liftBit]
        have hbval : b.val = y.val % 2 := by
          have h1 : (b.val + 2 * v.val) % 2 = y.val % 2 := by
            rw [← hnat, Nat.mod_mod_of_dvd _ hEven]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt b)] at h1
          exact h1
        have hbEq : b = b₀ := ZMod.val_injective 2 (by
          rw [hbval, show b₀.val = y.val % 2 from ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num))])
        have hmul0 : (2 : ZMod q) * (v - (r₀ : ZMod q)) = 0 := by
          have hyEq : y = liftBit q b₀ + 2 * (r₀ : ZMod q) := by
            rw [← ZMod.natCast_zmod_val y, hyv]; simp [liftBit]
          rw [hbEq, hyEq] at hv
          linear_combination hv
        have hdvd : q ∣ 2 * (v - (r₀ : ZMod q)).val := by
          have hcast : ((2 * (v - (r₀ : ZMod q)).val : ℕ) : ZMod q) = 0 := by
            push_cast; simpa [ZMod.natCast_zmod_val] using hmul0
          exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
        have hdvd' : 2 * q' ∣ 2 * (v - (r₀ : ZMod q)).val := hqEq.symm ▸ hdvd
        exact ⟨hbEq, (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hdvd'⟩
      rcases hsol b₁ v₁ h₁ with ⟨hb₁, hdvd₁⟩
      rcases hsol b₂ v₂ h₂ with ⟨hb₂, hdvd₂⟩
      have hdivEq : (v₁ - (r₀ : ZMod q)).val / q' = (v₂ - (r₀ : ZMod q)).val / q' := by
        simpa [Fin.ext_iff] using hEq
      have hvalEq : (v₁ - (r₀ : ZMod q)).val = (v₂ - (r₀ : ZMod q)).val := by
        rw [← Nat.mul_div_cancel' hdvd₁, ← Nat.mul_div_cancel' hdvd₂, hdivEq]
      exact Prod.ext (hb₁.trans hb₂.symm) (sub_left_inj.mp (ZMod.val_injective _ hvalEq))
    · intro t _
      let v : ZMod q := (r₀ : ZMod q) + ((t.val * q' : ℕ) : ZMod q)
      refine ⟨(b₀, v), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h2t : (2 : ZMod q) * ((t.val * q' : ℕ) : ZMod q) = 0 := by
          have h1 : (2 : ZMod q) * ((t.val * q' : ℕ) : ZMod q) =
              ((t.val * (2 * q') : ℕ) : ZMod q) := by push_cast; ring
          rw [h1, hqEq, Nat.cast_mul, ZMod.natCast_self, mul_zero]
        have hyEq : y = liftBit q b₀ + 2 * (r₀ : ZMod q) := by
          rw [← ZMod.natCast_zmod_val y, hyv]; simp [liftBit]
        dsimp only [v]
        rw [mul_add, h2t, add_zero, ← hyEq]
      · apply Fin.ext
        dsimp only [v]
        rw [add_sub_cancel_left]
        have hlt : t.val * q' < q := by rw [← hqEq]; exact Nat.mul_lt_mul_of_pos_right t.isLt hq'Pos
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hq'Pos]
  simpa using hcard

/-- Key parity-lift lemma: if `b₀ = A₀ *ᵥ s₀ + x` in `ZMod 2` and `A = liftMat q A₀ + 2 • A₁`
for any `q : ℕ`, then `liftVec q b₀ - (A *ᵥ liftVec q s₀ + liftVec q x) = 2 • c` for
some `c : Fin m → ZMod q`! -/
private theorem liftVec_parity_diff {q m n : ℕ}
    (A₀ : Matrix (Fin m) (Fin n) (ZMod 2)) (A₁ : Matrix (Fin m) (Fin n) (ZMod q))
    (s₀ : Fin n → ZMod 2) (x : Fin m → ZMod 2) :
    ∃ c : Fin m → ZMod q,
      liftVec q (A₀ *ᵥ s₀ + x) = (liftMat q A₀ + (2 : ZMod q) • A₁) *ᵥ liftVec q s₀ +
        liftVec q x + (2 : ZMod q) • c := by
  have hperI : ∀ i : Fin m, ∃ ci : ZMod q,
      liftBit q ((A₀ *ᵥ s₀ + x) i) =
        ((liftMat q A₀ + (2 : ZMod q) • A₁) *ᵥ liftVec q s₀) i + liftBit q (x i) + 2 * ci := by
    intro i
    let S : ℕ := (∑ j : Fin n, (A₀ i j).val * (s₀ j).val) + (x i).val
    have hSmod2 : ((S : ℕ) : ZMod 2) = (A₀ *ᵥ s₀ + x) i := by
      simp only [S, Pi.add_apply, Matrix.mulVec, dotProduct, Nat.cast_add, Nat.cast_sum,
        Nat.cast_mul, ZMod.natCast_zmod_val]
    have hvalS : ((A₀ *ᵥ s₀ + x) i).val = S % 2 := by
      rw [← hSmod2, ZMod.val_natCast]
    have hdiv : S = ((A₀ *ᵥ s₀ + x) i).val + 2 * (S / 2) := by
      rw [hvalS]; linarith [Nat.div_add_mod S 2]
    let ci : ZMod q := -((S / 2 : ℕ) : ZMod q) - (A₁ *ᵥ liftVec q s₀) i
    refine ⟨ci, ?_⟩
    have hA : ((liftMat q A₀ + (2 : ZMod q) • A₁) *ᵥ liftVec q s₀) i + liftBit q (x i) =
        (S : ZMod q) + 2 * (A₁ *ᵥ liftVec q s₀) i := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        liftMat, liftVec, liftBit, S, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
      ring
    rw [hA]
    have hS_cast : (S : ZMod q) = liftBit q ((A₀ *ᵥ s₀ + x) i) + 2 * ((S / 2 : ℕ) : ZMod q) := by
      conv_lhs => rw [hdiv]
      simp [liftBit]
    rw [hS_cast]
    dsimp only [ci]
    ring
  choose c hc using hperI
  refine ⟨c, ?_⟩
  funext i
  simpa [liftVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hc i

/-- `j`-th hybrid distribution `H_j` in `000063` Theorem 6.1(b) (`0 ≤ j ≤ k`):
`(A, A s + u + w · ∑_{i < j} 2^i x_i + 2^j w · v)` for uniform `A, s, v`. -/
def hybridStepDist (w k : ℕ) [NeZero w] [NeZero (w * 2 ^ k)] {n m : ℕ}
    (a : ℤ) (χ₂ : PMF (Fin m → ZMod 2)) (j : ℕ) :
    PMF (Matrix (Fin m) (Fin n) (ZMod (w * 2 ^ k)) × (Fin m → ZMod (w * 2 ^ k))) :=
  let q := w * 2 ^ k
  (unifPMF (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
    (unifPMF (Fin n → ZMod q)).bind fun s =>
      (prodVecPMF m (uniformIntervalPMF w q a)).bind fun u =>
        (sparseLayerErrPMF w k χ₂ j).bind fun e_j =>
          (unifPMF (Fin m → ZMod q)).map fun v =>
            (A, A *ᵥ s + (u + e_j) + (((2 ^ j * w : ℕ) : ZMod q)) • v)

/-- `j`-th single-call binary-LPN oracle reduction `W_j^D` for `000063` Theorem 6.1(b) (`0 ≤ j < k`):
lifts `(A₀, b₀)` over `ZMod 2` to `(A₀ + 2 A₁, A r + u + e_j + 2^j w (b₀ + 2 v))` over `ZMod (w * 2^k)`. -/
def hybridFromLPNStepRed (w k : ℕ) [NeZero w] [NeZero (w * 2 ^ k)] {n m : ℕ}
    (a : ℤ) (χ₂ : PMF (Fin m → ZMod 2)) (j : Fin k)
    (D : Matrix (Fin m) (Fin n) (ZMod (w * 2 ^ k)) × (Fin m → ZMod (w * 2 ^ k)) → Bool) :
    Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2) → PMF Bool :=
  let q := w * 2 ^ k
  fun (A₀, b₀) =>
    (unifPMF (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A₁ =>
      (unifPMF (Fin n → ZMod q)).bind fun r =>
        (prodVecPMF m (uniformIntervalPMF w q a)).bind fun u =>
          (sparseLayerErrPMF w k χ₂ j.val).bind fun e_j =>
            (unifPMF (Fin m → ZMod q)).map fun v =>
              let A := liftMat q A₀ + (2 : ZMod q) • A₁
              let b := A *ᵥ r + (u + e_j) +
                (((2 ^ j.val * w : ℕ) : ZMod q)) • (liftVec q b₀ + (2 : ZMod q) • v)
              D (A, b)

/-- **Hybrid LWE+LPN from Binary LPN (`000063` Theorem 6.1(b))**:
For `w ≥ 1`, `k ≥ 1`, `q = w * 2^k`, uniform low error `ψ_u` on `[a, a + w - 1]`, and ANY
binary error distribution `χ₂ : PMF (Fin m → ZMod 2)` (Bernoulli, fixed-weight, or regular!),
the `k`-step hybrid reduction satisfies:
  `plainAdv (ZMod q) n m (addPMF ψ_u (sparseLayerErrPMF w k χ₂ k)) D ≤ ∑ j : Fin k, plainAdvRand (ZMod 2) n m χ₂ (W_j^D)`!
In particular, if every `W_j^D` has advantage `≤ ε`, then `Adv_hybrid(D) ≤ k · ε`! -/
theorem hybrid_lwe_lpn_from_lpn_pmf {w k n m : ℕ} [NeZero w] [NeZero (w * 2 ^ k)]
    (hw : 0 < w) (hk : 0 < k) (a : ℤ)
    (χ₂ : PMF (Fin m → ZMod 2))
    (D : Matrix (Fin m) (Fin n) (ZMod (w * 2 ^ k)) × (Fin m → ZMod (w * 2 ^ k)) → Bool) :
    plainAdv (ZMod (w * 2 ^ k)) n m
      (addPMF (prodVecPMF m (uniformIntervalPMF w (w * 2 ^ k) a)) (sparseLayerErrPMF w k χ₂ k)) D ≤
      ∑ j : Fin k, plainAdvRand (ZMod 2) n m χ₂ (hybridFromLPNStepRed w k a χ₂ j D) := by
  let q := w * 2 ^ k
  have hqPos : 0 < q := Nat.mul_pos hw (by positivity)
  have hqEven : 2 ∣ q := by
    refine dvd_mul_of_dvd_right ?_ w
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [hk1, pow_succ]
    exact dvd_mul_left 2 _
  have hscalar : (prodPMF (unifPMF (ZMod 2)) (unifPMF (ZMod q))).map
      (fun bv => liftBit q bv.1 + 2 * bv.2) = unifPMF (ZMod q) :=
    liftBit_add_two_mul_unif hqPos hqEven
  -- Helper: `(A₀, A₁) ↦ liftMat q A₀ + 2 • A₁` pushes `U × U` to `U(Matrix (Fin m) (Fin n) (ZMod q))`.
  have hliftMatUnif :
      (prodPMF (unifPMF (Matrix (Fin m) (Fin n) (ZMod 2)))
        (unifPMF (Matrix (Fin m) (Fin n) (ZMod q)))).map
        (fun AA => liftMat q AA.1 + (2 : ZMod q) • AA.2) =
      unifPMF (Matrix (Fin m) (Fin n) (ZMod q)) := by
    have hfib1 : ∀ y : ZMod q,
        (Finset.univ.filter (fun bv : ZMod 2 × ZMod q => liftBit q bv.1 + 2 * bv.2 = y)).card = 2 := by
      intro y
      have h := congrArg (fun p : PMF (ZMod q) => (p y).toReal) hscalar
      rw [prodPMF_unif, PMF.map_apply, tsum_fintype, unifPMF_toReal] at h
      have hfilt : (∑ x : ZMod 2 × ZMod q,
          @ite ENNReal (y = liftBit q x.1 + 2 * x.2) (Classical.propDecidable _)
            (unifPMF (ZMod 2 × ZMod q) x) 0) =
          ((Finset.univ.filter (fun bv : ZMod 2 × ZMod q => liftBit q bv.1 + 2 * bv.2 = y)).card : ENNReal) *
            (Fintype.card (ZMod 2 × ZMod q) : ENNReal)⁻¹ := by
        have h1 : (∑ x : ZMod 2 × ZMod q,
            @ite ENNReal (y = liftBit q x.1 + 2 * x.2) (Classical.propDecidable _)
              (unifPMF (ZMod 2 × ZMod q) x) 0) =
            ∑ x ∈ Finset.univ.filter (fun bv : ZMod 2 × ZMod q => liftBit q bv.1 + 2 * bv.2 = y),
              (Fintype.card (ZMod 2 × ZMod q) : ENNReal)⁻¹ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => by
            by_cases hxy : liftBit q x.1 + 2 * x.2 = y
            · simp [hxy]
            · simp [hxy, Ne.symm hxy]
        rw [h1, Finset.sum_const, nsmul_eq_mul]
      rw [hfilt, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, Fintype.card_prod, ZMod.card, ZMod.card] at h
      have hqPosR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqPos
      have hreal : ((Finset.univ.filter (fun bv : ZMod 2 × ZMod q =>
          liftBit q bv.1 + 2 * bv.2 = y)).card : ℝ) = 2 := by
        push_cast at h
        field_simp [hqPosR.ne'] at h
        linarith
      exact_mod_cast hreal
    rw [prodPMF_unif]
    refine unifPMF_map_const_fibers _ (2 ^ (m * n)) fun M => ?_
    have hcardProd :
        (Finset.univ.filter (fun AA : Matrix (Fin m) (Fin n) (ZMod 2) × Matrix (Fin m) (Fin n) (ZMod q) =>
          liftMat q AA.1 + (2 : ZMod q) • AA.2 = M)).card =
        ∏ p : Fin m × Fin n,
          (Finset.univ.filter (fun bv : ZMod 2 × ZMod q => liftBit q bv.1 + 2 * bv.2 = M p.1 p.2)).card := by
      let e : (Matrix (Fin m) (Fin n) (ZMod 2) × Matrix (Fin m) (Fin n) (ZMod q)) ≃
          (Fin m × Fin n → ZMod 2 × ZMod q) :=
        { toFun := fun AA p => (AA.1 p.1 p.2, AA.2 p.1 p.2)
          invFun := fun f => (fun i j => (f (i, j)).1, fun i j => (f (i, j)).2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.card_piFinset]
      refine Finset.card_bij (fun AA _ => e AA) ?_ ?_ ?_
      · intro AA hAA
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hAA
        rw [Fintype.mem_piFinset]
        intro ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, e]
        have hij := congrFun (congrFun hAA i) j
        simpa [liftMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hij
      · intro AA₁ _ AA₂ _ hEq; exact e.injective hEq
      · intro f hf
        rw [Fintype.mem_piFinset] at hf
        refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext i j
        have hij := hf (i, j)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
        change liftBit q (f (i, j)).1 + ((2 : ZMod q) • (fun r c => (f (r, c)).2)) i j = M i j
        simp only [Pi.smul_apply, smul_eq_mul]
        exact hij
    rw [hcardProd]
    simp [hfib1, Finset.prod_const, Fintype.card_prod]
  -- Helper: `(b₀, v) ↦ liftVec q b₀ + 2 • v` pushes `U × U` to `U(Fin m → ZMod q)`.
  have hliftVecUnif :
      (prodPMF (unifPMF (Fin m → ZMod 2)) (unifPMF (Fin m → ZMod q))).map
        (fun bv => liftVec q bv.1 + (2 : ZMod q) • bv.2) = unifPMF (Fin m → ZMod q) := by
    have hvec := prodVecPMF_map_comp m (prodPMF (unifPMF (ZMod 2)) (unifPMF (ZMod q)))
      (fun bv => liftBit q bv.1 + 2 * bv.2)
    rw [hscalar, prodVecPMF_unif, prodPMF_unif, prodVecPMF_unif] at hvec
    let e : ((Fin m → ZMod 2) × (Fin m → ZMod q)) ≃ (Fin m → ZMod 2 × ZMod q) :=
      { toFun := fun bv i => (bv.1 i, bv.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [prodPMF_unif, ← unifPMF_map_bijective e.symm e.symm.bijective, PMF.map_comp]
    have hfn : ((fun bv : (Fin m → ZMod 2) × (Fin m → ZMod q) => liftVec q bv.1 + (2 : ZMod q) • bv.2) ∘ e.symm) =
        (fun f i => liftBit q (f i).1 + 2 * (f i).2) := by
      funext f i; rfl
    rw [hfn]
    exact hvec
  -- Endpoint 1: `H_k` is identically the real Hybrid LWE+LPN instance.
  have hHk : hybridStepDist w k a χ₂ k =
      noisyDist (unifPMF (Matrix (Fin m) (Fin n) (ZMod q))) (unifPMF (Fin n → ZMod q))
        (addPMF (prodVecPMF m (uniformIntervalPMF w q a)) (sparseLayerErrPMF w k χ₂ k)) := by
    unfold hybridStepDist noisyDist addPMF
    dsimp only
    have hzero : (((2 ^ k * w : ℕ) : ZMod q)) = 0 := by
      have : 2 ^ k * w = q := Nat.mul_comm _ _
      rw [this, ZMod.natCast_self]
    refine congrArg _ (funext fun A => ?_)
    refine congrArg _ (funext fun s => ?_)
    simp only [hzero, zero_smul, add_zero, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg _ (funext fun u => ?_)
    have hinner : ∀ e_j : Fin m → ZMod q,
        ((unifPMF (Fin m → ZMod q)).map fun _ => (A, A *ᵥ s + (u + e_j))) =
        PMF.pure (A, A *ᵥ s + (u + e_j)) := fun _ => PMF.map_const _ _
    exact congrArg _ (funext fun e_j => hinner e_j)
  -- Endpoint 2: `H_0` is identically the random instance `unifInstanceDist`.
  have hH0 : hybridStepDist w k a χ₂ 0 =
      unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) (ZMod q))) := by
    unfold hybridStepDist unifInstanceDist
    dsimp only
    simp only [sparseLayerErrPMF, PMF.pure_bind, add_zero, pow_zero, one_mul]
    refine congrArg _ (funext fun A => ?_)
    have hstep : ∀ s : Fin n → ZMod q,
        ((prodVecPMF m (uniformIntervalPMF w q a)).bind fun u =>
          (unifPMF (Fin m → ZMod q)).map fun v => (A, A *ᵥ s + u + (w : ZMod q) • v)) =
        ((unifPMF (Fin m → ZMod q)).map fun b => (A, b)) := by
      intro s
      have huv :
          ((prodVecPMF m (uniformIntervalPMF w q a)).bind fun u =>
            (unifPMF (Fin m → ZMod q)).map fun v => u + (w : ZMod q) • v) =
          unifPMF (Fin m → ZMod q) := by
        have hcoord := unifInterval_add_w_mul_unif (k := k) hw a
        have hvec := prodVecPMF_map_comp m (prodPMF (unifPMF (Fin w)) (unifPMF (ZMod q)))
          (fun iv => (((a + (iv.1.val : ℤ) : ℤ) : ZMod q)) + (w : ZMod q) * iv.2)
        rw [hcoord, prodVecPMF_unif, prodPMF_unif, prodVecPMF_unif] at hvec
        let e : ((Fin m → Fin w) × (Fin m → ZMod q)) ≃ (Fin m → Fin w × ZMod q) :=
          { toFun := fun uv i => (uv.1 i, uv.2 i)
            invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        have hprod : (prodVecPMF m (uniformIntervalPMF w q a)) =
            (unifPMF (Fin m → Fin w)).map (fun u i => ((a + ((u i).val : ℤ) : ℤ) : ZMod q)) := by
          unfold uniformIntervalPMF
          rw [← prodVecPMF_map_comp, prodVecPMF_unif]
        rw [hprod, PMF.bind_map]
        have h1 :
            ((unifPMF (Fin m → Fin w)).bind
              ((fun u => (unifPMF (Fin m → ZMod q)).map fun v => u + (w : ZMod q) • v) ∘
                fun u i => ((a + ((u i).val : ℤ) : ℤ) : ZMod q))) =
            (prodPMF (unifPMF (Fin m → Fin w)) (unifPMF (Fin m → ZMod q))).map
              (fun uv => (fun i => ((a + ((uv.1 i).val : ℤ) : ℤ) : ZMod q)) + (w : ZMod q) • uv.2) := by
          simp only [prodPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
        rw [h1, prodPMF_unif, ← unifPMF_map_bijective e.symm e.symm.bijective, PMF.map_comp]
        have hfn : ((fun uv : (Fin m → Fin w) × (Fin m → ZMod q) =>
            (fun i => ((a + ((uv.1 i).val : ℤ) : ℤ) : ZMod q)) + (w : ZMod q) • uv.2) ∘ e.symm) =
            (fun f i => ((a + ((f i).1.val : ℤ) : ℤ) : ZMod q) + (w : ZMod q) * (f i).2) := by
          funext f i; rfl
        rw [hfn]
        exact hvec
      have hshift :
          ((prodVecPMF m (uniformIntervalPMF w q a)).bind fun u =>
            (unifPMF (Fin m → ZMod q)).map fun v => (A, A *ᵥ s + u + (w : ZMod q) • v)) =
          (((prodVecPMF m (uniformIntervalPMF w q a)).bind fun u =>
            (unifPMF (Fin m → ZMod q)).map fun v => u + (w : ZMod q) • v).map
            (fun y => A *ᵥ s + y)).map (fun b => (A, b)) := by
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
        refine congrArg _ (funext fun u => ?_)
        congr 1; funext v; rw [add_assoc]
      rw [hshift, huv, unifPMF_map_add_left]
    exact (congrArg _ (funext fun s => hstep s)).trans (PMF.bind_const _ _)
  -- Step `j → j + 1`: `hybridFromLPNStepRed j D` maps random F₂-LPN to `H_j` and real F₂-LPN to `H_{j+1}`.
  have hstepUnif : ∀ j : Fin k,
      (unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) (ZMod 2)))).bind
        (hybridFromLPNStepRed w k a χ₂ j D) = (hybridStepDist w k a χ₂ j.val).map D := by
    intro j
    unfold unifInstanceDist hybridFromLPNStepRed hybridStepDist
    dsimp only
    simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    have hcomm1 : ∀ A₀ : Matrix (Fin m) (Fin n) (ZMod 2),
        ((unifPMF (Fin m → ZMod 2)).bind fun b₀ =>
          (unifPMF (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A₁ =>
            (unifPMF (Fin n → ZMod q)).bind fun r =>
              (prodVecPMF m (uniformIntervalPMF w q a)).bind fun u =>
                (sparseLayerErrPMF w k χ₂ j.val).bind fun e_j =>
                  (unifPMF (Fin m → ZMod q)).map fun v =>
                    D (liftMat q A₀ + (2 : ZMod q) • A₁,
                       (liftMat q A₀ + (2 : ZMod q) • A₁) *ᵥ r + (u + e_j) +
                         (((2 ^ j.val * w : ℕ) : ZMod q)) • (liftVec q b₀ + (2 : ZMod q) • v))) =
        ((unifPMF (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A₁ =>
          (unifPMF (Fin n → ZMod q)).bind fun r =>
            (prodVecPMF m (uniformIntervalPMF w q a)).bind fun u =>
              (sparseLayerErrPMF w k χ₂ j.val).bind fun e_j =>
                (unifPMF (Fin m → ZMod 2)).bind fun b₀ =>
                  (unifPMF (Fin m → ZMod q)).map fun v =>
                    D (liftMat q A₀ + (2 : ZMod q) • A₁,
                       (liftMat q A₀ + (2 : ZMod q) • A₁) *ᵥ r + (u + e_j) +
                         (((2 ^ j.val * w : ℕ) : ZMod q)) • (liftVec q b₀ + (2 : ZMod q) • v))) := by
      intro A₀
      rw [PMF.bind_comm (unifPMF (Fin m → ZMod 2)) (unifPMF (Matrix (Fin m) (Fin n) (ZMod q)))]
      refine congrArg _ (funext fun A₁ => ?_)
      rw [PMF.bind_comm (unifPMF (Fin m → ZMod 2)) (unifPMF (Fin n → ZMod q))]
      refine congrArg _ (funext fun r => ?_)
      rw [PMF.bind_comm (unifPMF (Fin m → ZMod 2)) (prodVecPMF m (uniformIntervalPMF w q a))]
      refine congrArg _ (funext fun u => ?_)
      exact PMF.bind_comm (unifPMF (Fin m → ZMod 2)) (sparseLayerErrPMF w k χ₂ j.val) _
    refine (congrArg _ (funext fun A₀ => hcomm1 A₀)).trans ?_
    have hbv : ∀ (A : Matrix (Fin m) (Fin n) (ZMod q)) (r : Fin n → ZMod q)
        (u e_j : Fin m → ZMod q),
        ((unifPMF (Fin m → ZMod 2)).bind fun b₀ =>
          (unifPMF (Fin m → ZMod q)).map fun v =>
            D (A, A *ᵥ r + (u + e_j) + (((2 ^ j.val * w : ℕ) : ZMod q)) •
              (liftVec q b₀ + (2 : ZMod q) • v))) =
        ((unifPMF (Fin m → ZMod q)).map fun v =>
          D (A, A *ᵥ r + (u + e_j) + (((2 ^ j.val * w : ℕ) : ZMod q)) • v)) := by
      intro A r u e_j
      conv_rhs => rw [← hliftVecUnif, PMF.map_comp]
      simp only [prodPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
      rfl
    simp_rw [hbv]
    conv_rhs => rw [← hliftMatUnif]
    simp only [prodPMF, PMF.bind_map, PMF.bind_bind, Function.comp_def]
    rfl
  have hstepReal : ∀ j : Fin k,
      (noisyDist (unifPMF (Matrix (Fin m) (Fin n) (ZMod 2))) (unifPMF (Fin n → ZMod 2)) χ₂).bind
        (hybridFromLPNStepRed w k a χ₂ j D) = (hybridStepDist w k a χ₂ (j.val + 1)).map D := by
    intro j
    unfold noisyDist hybridFromLPNStepRed hybridStepDist
    dsimp only
    simp only [sparseLayerErrPMF, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def]
    have hinner : ∀ (A₀ : Matrix (Fin m) (Fin n) (ZMod 2)) (s₀ : Fin n → ZMod 2)
        (x : Fin m → ZMod 2) (A₁ : Matrix (Fin m) (Fin n) (ZMod q)) (u e_j : Fin m → ZMod q),
        ((unifPMF (Fin n → ZMod q)).bind fun r =>
          (unifPMF (Fin m → ZMod q)).map fun v =>
            D (liftMat q A₀ + (2 : ZMod q) • A₁,
               (liftMat q A₀ + (2 : ZMod q) • A₁) *ᵥ r + (u + e_j) +
                 (((2 ^ j.val * w : ℕ) : ZMod q)) •
                   (liftVec q (A₀ *ᵥ s₀ + x) + (2 : ZMod q) • v))) =
        ((unifPMF (Fin n → ZMod q)).bind fun s =>
          (unifPMF (Fin m → ZMod q)).map fun v' =>
            D (liftMat q A₀ + (2 : ZMod q) • A₁,
               (liftMat q A₀ + (2 : ZMod q) • A₁) *ᵥ s +
                 (u + (e_j + (((2 ^ j.val * w : ℕ) : ZMod q)) • liftVec q x)) +
                 (((2 ^ (j.val + 1) * w : ℕ) : ZMod q)) • v')) := by
      intro A₀ s₀ x A₁ u e_j
      set A := liftMat q A₀ + (2 : ZMod q) • A₁
      rcases liftVec_parity_diff A₀ A₁ s₀ x with ⟨c, hc⟩
      have hpow : (((2 ^ (j.val + 1) * w : ℕ) : ZMod q)) =
          (((2 ^ j.val * w : ℕ) : ZMod q)) * (2 : ZMod q) := by
        rw [pow_succ]; push_cast; ring
      have hvShift : ∀ r : Fin n → ZMod q,
          ((unifPMF (Fin m → ZMod q)).map fun v =>
            D (A, A *ᵥ r + (u + e_j) +
              (((2 ^ j.val * w : ℕ) : ZMod q)) • (liftVec q (A₀ *ᵥ s₀ + x) + (2 : ZMod q) • v))) =
          ((unifPMF (Fin m → ZMod q)).map fun v' =>
            D (A, A *ᵥ (r + (((2 ^ j.val * w : ℕ) : ZMod q)) • liftVec q s₀) +
              (u + (e_j + (((2 ^ j.val * w : ℕ) : ZMod q)) • liftVec q x)) +
              (((2 ^ (j.val + 1) * w : ℕ) : ZMod q)) • v')) := by
        intro r
        have hsh := unifPMF_map_add_right (G := Fin m → ZMod q) c
        conv_rhs => rw [← hsh, PMF.map_comp]
        congr 1; funext v
        dsimp only [Function.comp_def]
        congr 2
        rw [hc, Matrix.mulVec_add, Matrix.mulVec_smul, hpow]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      simp_rw [hvShift]
      have hrShift := unifPMF_map_add_right (G := Fin n → ZMod q)
        ((((2 ^ j.val * w : ℕ) : ZMod q)) • liftVec q s₀)
      conv_rhs => rw [← hrShift, PMF.bind_map]
      rfl
    have hlhs :
        ((unifPMF (Matrix (Fin m) (Fin n) (ZMod 2))).bind fun A₀ =>
          (unifPMF (Fin n → ZMod 2)).bind fun s₀ =>
            χ₂.bind fun x =>
              (unifPMF (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A₁ =>
                (unifPMF (Fin n → ZMod q)).bind fun r =>
                  (prodVecPMF m (uniformIntervalPMF w q a)).bind fun u =>
                    (sparseLayerErrPMF w k χ₂ j.val).bind fun e_j =>
                      (unifPMF (Fin m → ZMod q)).map fun v =>
                        D (liftMat q A₀ + (2 : ZMod q) • A₁,
                           (liftMat q A₀ + (2 : ZMod q) • A₁) *ᵥ r + (u + e_j) +
                             (((2 ^ j.val * w : ℕ) : ZMod q)) •
                               (liftVec q (A₀ *ᵥ s₀ + x) + (2 : ZMod q) • v))) =
        ((unifPMF (Matrix (Fin m) (Fin n) (ZMod 2))).bind fun A₀ =>
          (unifPMF (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A₁ =>
            (unifPMF (Fin n → ZMod q)).bind fun s =>
              (prodVecPMF m (uniformIntervalPMF w q a)).bind fun u =>
                (sparseLayerErrPMF w k χ₂ j.val).bind fun e_j =>
                  χ₂.bind fun x =>
                    (unifPMF (Fin m → ZMod q)).map fun v' =>
                      D (liftMat q A₀ + (2 : ZMod q) • A₁,
                         (liftMat q A₀ + (2 : ZMod q) • A₁) *ᵥ s +
                           (u + (e_j + (((2 ^ j.val * w : ℕ) : ZMod q)) • liftVec q x)) +
                           (((2 ^ (j.val + 1) * w : ℕ) : ZMod q)) • v')) := by
      refine congrArg _ (funext fun A₀ => ?_)
      have hsub1 : ∀ (s₀ : Fin n → ZMod 2) (x : Fin m → ZMod 2) (A₁ : Matrix (Fin m) (Fin n) (ZMod q)),
          ((unifPMF (Fin n → ZMod q)).bind fun r =>
            (prodVecPMF m (uniformIntervalPMF w q a)).bind fun u =>
              (sparseLayerErrPMF w k χ₂ j.val).bind fun e_j =>
                (unifPMF (Fin m → ZMod q)).map fun v =>
                  D (liftMat q A₀ + (2 : ZMod q) • A₁,
                     (liftMat q A₀ + (2 : ZMod q) • A₁) *ᵥ r + (u + e_j) +
                       (((2 ^ j.val * w : ℕ) : ZMod q)) •
                         (liftVec q (A₀ *ᵥ s₀ + x) + (2 : ZMod q) • v))) =
          ((prodVecPMF m (uniformIntervalPMF w q a)).bind fun u =>
            (sparseLayerErrPMF w k χ₂ j.val).bind fun e_j =>
              (unifPMF (Fin n → ZMod q)).bind fun s =>
                (unifPMF (Fin m → ZMod q)).map fun v' =>
                  D (liftMat q A₀ + (2 : ZMod q) • A₁,
                     (liftMat q A₀ + (2 : ZMod q) • A₁) *ᵥ s +
                       (u + (e_j + (((2 ^ j.val * w : ℕ) : ZMod q)) • liftVec q x)) +
                       (((2 ^ (j.val + 1) * w : ℕ) : ZMod q)) • v')) := by
        intro s₀ x A₁
        rw [PMF.bind_comm (unifPMF (Fin n → ZMod q)) (prodVecPMF m (uniformIntervalPMF w q a))]
        refine congrArg _ (funext fun u => ?_)
        rw [PMF.bind_comm (unifPMF (Fin n → ZMod q)) (sparseLayerErrPMF w k χ₂ j.val)]
        refine congrArg _ (funext fun e_j => ?_)
        exact hinner A₀ s₀ x A₁ u e_j
      simp_rw [hsub1]
      rw [PMF.bind_const (unifPMF (Fin n → ZMod 2))]
      rw [PMF.bind_comm χ₂ (unifPMF (Matrix (Fin m) (Fin n) (ZMod q)))]
      refine congrArg _ (funext fun A₁ => ?_)
      rw [PMF.bind_comm χ₂ (prodVecPMF m (uniformIntervalPMF w q a))]
      have h1 : ∀ u,
          (χ₂.bind fun x =>
            (sparseLayerErrPMF w k χ₂ j.val).bind fun e_j =>
              (unifPMF (Fin n → ZMod q)).bind fun s =>
                (unifPMF (Fin m → ZMod q)).map fun v' =>
                  D (liftMat q A₀ + (2 : ZMod q) • A₁,
                     (liftMat q A₀ + (2 : ZMod q) • A₁) *ᵥ s +
                       (u + (e_j + (((2 ^ j.val * w : ℕ) : ZMod q)) • liftVec q x)) +
                       (((2 ^ (j.val + 1) * w : ℕ) : ZMod q)) • v')) =
          ((unifPMF (Fin n → ZMod q)).bind fun s =>
            (sparseLayerErrPMF w k χ₂ j.val).bind fun e_j =>
              χ₂.bind fun x =>
                (unifPMF (Fin m → ZMod q)).map fun v' =>
                  D (liftMat q A₀ + (2 : ZMod q) • A₁,
                     (liftMat q A₀ + (2 : ZMod q) • A₁) *ᵥ s +
                       (u + (e_j + (((2 ^ j.val * w : ℕ) : ZMod q)) • liftVec q x)) +
                       (((2 ^ (j.val + 1) * w : ℕ) : ZMod q)) • v')) := by
        intro u
        rw [PMF.bind_comm χ₂ (sparseLayerErrPMF w k χ₂ j.val)]
        have h2 : ∀ e_j,
            (χ₂.bind fun x =>
              (unifPMF (Fin n → ZMod q)).bind fun s =>
                (unifPMF (Fin m → ZMod q)).map fun v' =>
                  D (liftMat q A₀ + (2 : ZMod q) • A₁,
                     (liftMat q A₀ + (2 : ZMod q) • A₁) *ᵥ s +
                       (u + (e_j + (((2 ^ j.val * w : ℕ) : ZMod q)) • liftVec q x)) +
                       (((2 ^ (j.val + 1) * w : ℕ) : ZMod q)) • v')) =
            ((unifPMF (Fin n → ZMod q)).bind fun s =>
              χ₂.bind fun x =>
                (unifPMF (Fin m → ZMod q)).map fun v' =>
                  D (liftMat q A₀ + (2 : ZMod q) • A₁,
                     (liftMat q A₀ + (2 : ZMod q) • A₁) *ᵥ s +
                       (u + (e_j + (((2 ^ j.val * w : ℕ) : ZMod q)) • liftVec q x)) +
                       (((2 ^ (j.val + 1) * w : ℕ) : ZMod q)) • v')) :=
          fun e_j => PMF.bind_comm χ₂ (unifPMF (Fin n → ZMod q)) _
        simp_rw [h2]
        exact PMF.bind_comm (sparseLayerErrPMF w k χ₂ j.val) (unifPMF (Fin n → ZMod q)) _
      simp_rw [h1]
      exact PMF.bind_comm (prodVecPMF m (uniformIntervalPMF w q a)) (unifPMF (Fin n → ZMod q)) _
    rw [hlhs]
    conv_rhs => rw [← hliftMatUnif]
    simp only [prodPMF, PMF.bind_map, PMF.bind_bind, Function.comp_def]
    rfl
  let pH (j : ℕ) : ℝ := ((hybridStepDist w k a χ₂ j).map D true).toReal
  have htele : pH k - pH 0 = ∑ j : Fin k, (pH (j.val + 1) - pH j.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => pH (j + 1) - pH j) k]
    exact (Finset.sum_range_sub pH k).symm
  have hLHS :
      plainAdv (ZMod q) n m
        (addPMF (prodVecPMF m (uniformIntervalPMF w q a)) (sparseLayerErrPMF w k χ₂ k)) D =
      |pH k - pH 0| := by
    unfold plainAdv plainAdvRand noisyAdvRand
    change |(((noisyDist _ _ _).map D) true).toReal - (((unifInstanceDist _).map D) true).toReal| = _
    rw [← hHk, ← hH0]
  rw [hLHS, htele]
  calc
    |∑ j : Fin k, (pH (j.val + 1) - pH j.val)|
      ≤ ∑ j : Fin k, |pH (j.val + 1) - pH j.val| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin k, plainAdvRand (ZMod 2) n m χ₂ (hybridFromLPNStepRed w k a χ₂ j D) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold plainAdvRand noisyAdvRand
        rw [hstepReal j, hstepUnif j]

/-- **Corollary (`LWYY24` Theorem 5 — `F_2`-LPN → `Z_{2^λ}`-LPN Bit-by-Bit Lift)**:
Specializing `w = 1, a = 0` (`q = 1 * 2^λ`), for ANY binary noise distribution `χ₂` (Bernoulli
`Ber` or exact Hamming weight `HW`), if every bit-plane reduction `W_j^D` (`j < λ`) has
advantage at most `ε`, then the `λ`-layer bit-independent LPN problem over `ZMod (1 * 2^λ)`
has advantage at most `λ · ε`! -/
theorem f2_lpn_to_z2k_lpn_pmf {lam n m : ℕ} [NeZero (1 * 2 ^ lam)] (hlam : 0 < lam)
    (χ₂ : PMF (Fin m → ZMod 2))
    (D : Matrix (Fin m) (Fin n) (ZMod (1 * 2 ^ lam)) × (Fin m → ZMod (1 * 2 ^ lam)) → Bool)
    (ε : ℝ)
    (hε : ∀ j : Fin lam,
      plainAdvRand (ZMod 2) n m χ₂ (hybridFromLPNStepRed 1 lam 0 χ₂ j D) ≤ ε) :
    plainAdv (ZMod (1 * 2 ^ lam)) n m (sparseLayerErrPMF 1 lam χ₂ lam) D ≤ (lam : ℝ) * ε := by
  have h1 := hybrid_lwe_lpn_from_lpn_pmf (w := 1) (k := lam) (n := n) (m := m)
    Nat.one_pos hlam 0 χ₂ D
  have hunit : prodVecPMF m (uniformIntervalPMF 1 (1 * 2 ^ lam) 0) = PMF.pure 0 := by
    ext v
    rw [prodVecPMF_apply]
    have hpt : uniformIntervalPMF 1 (1 * 2 ^ lam) 0 = PMF.pure 0 := by
      ext x
      unfold uniformIntervalPMF
      rw [PMF.map_apply, tsum_fintype]
      simp
    simp_rw [hpt]
    by_cases hv : v = 0
    · subst hv; simp
    · simp only [PMF.pure_apply, ite_eq_right hv]
      have hex : ∃ i : Fin m, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  have hadd0 : addPMF (prodVecPMF m (uniformIntervalPMF 1 (1 * 2 ^ lam) 0))
      (sparseLayerErrPMF 1 lam χ₂ lam) = sparseLayerErrPMF 1 lam χ₂ lam := by
    rw [hunit]
    simp only [addPMF, PMF.pure_bind, zero_add]
    exact pmf_map_id' _
  rw [hadd0] at h1
  calc
    plainAdv (ZMod (1 * 2 ^ lam)) n m (sparseLayerErrPMF 1 lam χ₂ lam) D
      ≤ ∑ j : Fin lam, plainAdvRand (ZMod 2) n m χ₂ (hybridFromLPNStepRed 1 lam 0 χ₂ j D) := h1
    _ ≤ ∑ _j : Fin lam, ε := Finset.sum_le_sum fun j _ => hε j
    _ = (lam : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]

/-! ### 6. Two-Call Rényi-2 Decision Transfer (`000063` Lemma 6.3 & Theorem 6.4 `OtherLaw`) -/

/-- Rényi divergence of order 2 on finite `PMF`s: `R₂(P ‖ Q) = ∑_x P(x)² / Q(x)` (`000063` §6.3). -/
def renyi2 {α : Type*} [Fintype α] (P Q : PMF α) : ℝ :=
  ∑ x : α, ((P x).toReal) ^ 2 / (Q x).toReal

theorem renyi2_nonneg {α : Type*} [Fintype α] (P Q : PMF α) : 0 ≤ renyi2 P Q :=
  Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (pmf_toReal_nonneg Q x)

/-- Product factorization `R₂(P₁ × P₂ ‖ Q₁ × Q₂) = R₂(P₁ ‖ Q₁) · R₂(P₂ ‖ Q₂)`. -/
theorem renyi2_prod {α β : Type*} [Fintype α] [Fintype β]
    (P₁ Q₁ : PMF α) (P₂ Q₂ : PMF β) :
    renyi2 (prodPMF P₁ P₂) (prodPMF Q₁ Q₂) = renyi2 P₁ Q₁ * renyi2 P₂ Q₂ := by
  unfold renyi2
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [prodPMF_apply, ENNReal.toReal_mul]
  ring

/-- Cauchy–Schwarz inequality in Rényi-2 form: for any `f : α → ℝ`, whenever `P.support ⊆ Q.support`,
`(∑_x P(x) f(x))² ≤ R₂(P ‖ Q) · (∑_x Q(x) f(x)²)`. -/
theorem renyi2_cauchy_schwarz {α : Type*} [Fintype α] (P Q : PMF α)
    (habs : ∀ x : α, P x ≠ 0 → Q x ≠ 0) (f : α → ℝ) :
    (∑ x : α, (P x).toReal * f x) ^ 2 ≤
      renyi2 P Q * ∑ x : α, (Q x).toReal * (f x) ^ 2 := by
  classical
  let a : α → ℝ := fun x => if Q x = 0 then 0 else (P x).toReal / Real.sqrt (Q x).toReal
  let b : α → ℝ := fun x => Real.sqrt (Q x).toReal * f x
  have hab : ∀ x : α, (P x).toReal * f x = a x * b x := by
    intro x
    by_cases hQ : Q x = 0
    · have hP : P x = 0 := by
        by_contra hPne
        exact absurd hQ (habs x hPne)
      simp [a, b, hP, hQ]
    · have hQpos : 0 < (Q x).toReal := ENNReal.toReal_pos hQ (pmf_ne_top Q x)
      have hsq : Real.sqrt (Q x).toReal ≠ 0 := (Real.sqrt_pos.mpr hQpos).ne'
      simp only [a, b, ite_eq_right hQ]
      field_simp [hsq]
  have ha2 : ∀ x : α, (a x) ^ 2 = ((P x).toReal) ^ 2 / (Q x).toReal := by
    intro x
    by_cases hQ : Q x = 0
    · have hP : P x = 0 := by
        by_contra hPne
        exact absurd hQ (habs x hPne)
      simp [a, hP, hQ]
    · have hQnn : 0 ≤ (Q x).toReal := pmf_toReal_nonneg Q x
      simp only [a, ite_eq_right hQ, div_pow, Real.sq_sqrt hQnn]
  have hb2 : ∀ x : α, (b x) ^ 2 = (Q x).toReal * (f x) ^ 2 := by
    intro x
    have hQnn : 0 ≤ (Q x).toReal := pmf_toReal_nonneg Q x
    simp only [b, mul_pow, Real.sq_sqrt hQnn]
  calc
    (∑ x : α, (P x).toReal * f x) ^ 2
      = (∑ x : α, a x * b x) ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun x _ => hab x
    _ ≤ (∑ x : α, (a x) ^ 2) * (∑ x : α, (b x) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    _ = renyi2 P Q * ∑ x : α, (Q x).toReal * (f x) ^ 2 := by
        unfold renyi2
        congr 1
        · exact Finset.sum_congr rfl fun x _ => ha2 x
        · exact Finset.sum_congr rfl fun x _ => hb2 x

/-- Signed gap of distinguisher `D` at fixed secret `s` and error `e` (`000063` Eq. (6.1)):
`f(s, e) = Pr_A[D(A, A s + e) = true] - Pr_{A, b}[D(A, b) = true]`. -/
def noisyGap {R : Type*} [CommRing R] [Fintype R] {n m : ℕ}
    (D : Matrix (Fin m) (Fin n) R × (Fin m → R) → Bool)
    (s : Fin n → R) (e : Fin m → R) : ℝ :=
  (((unifPMF (Matrix (Fin m) (Fin n) R)).map fun A => D (A, A *ᵥ s + e)) true).toReal -
  (((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) R))).map D) true).toReal

/-- Split a `(m + 2) × n` matrix into its top `m × n` block `A` and two extra rows `(z₁, z₂)`. -/
def splitRows2 {R : Type*} {m n : ℕ} (M : Matrix (Fin (m + 2)) (Fin n) R) :
    Matrix (Fin m) (Fin n) R × (Fin n → R) × (Fin n → R) :=
  (fun i => M (Fin.castAdd 2 i), M (Fin.natAdd m 0), M (Fin.natAdd m 1))

/-- Split a length-`(m + 2)` vector into its top `m` entries `b` and two extra scalars `(h₁, h₂)`. -/
def splitVec2 {R : Type*} {m : ℕ} (v : Fin (m + 2) → R) : (Fin m → R) × R × R :=
  (fun i => v (Fin.castAdd 2 i), v (Fin.natAdd m 0), v (Fin.natAdd m 1))

/-- Two-call rank-one-update oracle reduction `W^D` (`000063` Lemma 6.3):
given `(A_full, b_full)` of size `(m + 2) × n` (two extra error-free samples `(z₁, h₁), (z₂, h₂)`),
draws fair bits `t₁, t₂` and uniform `u₁, u₂ ∈ R^m`, queries `D` on
`(A + uᵢ zᵢᵀ, b + (hᵢ + tᵢ) uᵢ)` (`i = 1, 2`), and accepts iff `(ans₁ == !t₁) == (ans₂ == !t₂)`. -/
def twoCallRankOneRed {R : Type*} [CommRing R] [Fintype R] {n m : ℕ}
    (D : Matrix (Fin m) (Fin n) R × (Fin m → R) → Bool) :
    Matrix (Fin (m + 2)) (Fin n) R × (Fin (m + 2) → R) → PMF Bool :=
  fun (A_full, b_full) =>
    let (A, z₁, z₂) := splitRows2 A_full
    let (b, h₁, h₂) := splitVec2 b_full
    (unifPMF Bool).bind fun t₁ =>
      (unifPMF (Fin m → R)).bind fun u₁ =>
        (unifPMF Bool).bind fun t₂ =>
          (unifPMF (Fin m → R)).map fun u₂ =>
            let A₁ : Matrix (Fin m) (Fin n) R := fun i j => A i j + u₁ i * z₁ j
            let b₁ : Fin m → R := fun i => b i + (h₁ + (if t₁ then (1 : R) else 0)) * u₁ i
            let A₂ : Matrix (Fin m) (Fin n) R := fun i j => A i j + u₂ i * z₂ j
            let b₂ : Fin m → R := fun i => b i + (h₂ + (if t₂ then (1 : R) else 0)) * u₂ i
            ((D (A₁, b₁) == !t₁) == (D (A₂, b₂) == !t₂))

private theorem splitRows2_bijective {R : Type*} {m n : ℕ} :
    Function.Bijective (splitRows2 (R := R) (m := m) (n := n)) := by
  refine ⟨?_, ?_⟩
  · intro M₁ M₂ hEq
    rcases Prod.mk.inj hEq with ⟨hA, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hz₁, hz₂⟩
    ext i j
    refine Fin.addCases ?_ ?_ i
    · intro i₀; exact congrFun (congrFun hA i₀) j
    · intro k
      fin_cases k
      · exact congrFun hz₁ j
      · exact congrFun hz₂ j
  · rintro ⟨A, z₁, z₂⟩
    refine ⟨fun i => Fin.addCases A (fun k => if k.val = 0 then z₁ else z₂) i, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i j
      exact congrFun (Fin.addCases_left (motive := fun _ => Fin n → R)
        (left := fun i₀ => A i₀) (right := fun k => if k.val = 0 then z₁ else z₂) i) j
    · ext j
      exact congrFun (Fin.addCases_right (motive := fun _ => Fin n → R)
        (left := fun i₀ => A i₀) (right := fun k => if k.val = 0 then z₁ else z₂) 0) j
    · ext j
      exact congrFun (Fin.addCases_right (motive := fun _ => Fin n → R)
        (left := fun i₀ => A i₀) (right := fun k => if k.val = 0 then z₁ else z₂) 1) j

private theorem splitVec2_bijective {R : Type*} {m : ℕ} :
    Function.Bijective (splitVec2 (R := R) (m := m)) := by
  refine ⟨?_, ?_⟩
  · intro v₁ v₂ hEq
    rcases Prod.mk.inj hEq with ⟨hb, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hh₁, hh₂⟩
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro i₀; exact congrFun hb i₀
    · intro k
      fin_cases k
      · exact hh₁
      · exact hh₂
  · rintro ⟨b, h₁, h₂⟩
    refine ⟨Fin.addCases b (fun k => if k.val = 0 then h₁ else h₂), ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i; simp [splitVec2]
    · simp [splitVec2]
    · simp [splitVec2]

private theorem bool_eq_indicator (x y : Bool) :
    (if (x == y) then (1 : ℝ) else 0) =
      (1 + (if x then (1 : ℝ) else -1) * (if y then (1 : ℝ) else -1)) / 2 := by
  cases x <;> cases y <;> norm_num

/-- **Two-Call Rank-One-Update Mean-Square Lower Bound (`000063` Lemma 6.3)**:
For EVERY finite commutative ring `R`, ANY secret distribution `σ`, ANY error distribution `χ`,
and ANY distinguisher `D`, the two-call oracle program `twoCallRankOneRed D` satisfies:
  `(1 / 2) · 𝔼_{s ← σ, e ← χ}[ (noisyGap D s e)² ] ≤ noisyAdvRand U σ χ^{+2} (twoCallRankOneRed D)`. -/
theorem two_call_rank_one_update_pmf (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (n m : ℕ) (σ : PMF (Fin n → R)) (χ : PMF (Fin m → R))
    (D : Matrix (Fin m) (Fin n) R × (Fin m → R) → Bool) :
    (1 / 2 : ℝ) * ∑ s : Fin n → R, ∑ e : Fin m → R,
        (σ s).toReal * (χ e).toReal * (noisyGap D s e) ^ 2 ≤
      noisyAdvRand (unifPMF (Matrix (Fin (m + 2)) (Fin n) R)) σ
        (extendZeroPMF m 2 χ) (twoCallRankOneRed D) := by
  -- Convenient shorthand for the single-call signed random variable `X(A, b, z, h, t, u) ∈ {-1, +1}`.
  let X (A : Matrix (Fin m) (Fin n) R) (b : Fin m → R) (z : Fin n → R) (h : R)
      (t : Bool) (u : Fin m → R) : ℝ :=
    let A' : Matrix (Fin m) (Fin n) R := fun i j => A i j + u i * z j
    let b' : Fin m → R := fun i => b i + (h + (if t then (1 : R) else 0)) * u i
    if (D (A', b') == !t) then 1 else -1
  let unifA := unifPMF (Matrix (Fin m) (Fin n) R)
  let unifZ := unifPMF (Fin n → R)
  let unifU := unifPMF (Fin m → R)
  let unifH := unifPMF R
  -- Push `unifPMF (Matrix (Fin (m + 2)) (Fin n) R)` through `splitRows2` to `(A, z₁, z₂)`.
  have hsplitA :
      (unifPMF (Matrix (Fin (m + 2)) (Fin n) R)).map splitRows2 =
        prodPMF unifA (prodPMF unifZ unifZ) := by
    rw [prodPMF_unif, prodPMF_unif]
    exact unifPMF_map_bijective splitRows2 splitRows2_bijective
  have hsplitB :
      (unifPMF (Fin (m + 2) → R)).map splitVec2 =
        prodPMF unifU (prodPMF unifH unifH) := by
    rw [prodPMF_unif, prodPMF_unif]
    exact unifPMF_map_bijective splitVec2 splitVec2_bijective
  -- Helper: expectation of `(if (p == q) then 1 else 0)` over `(t₁, u₁, t₂, u₂)` is `(1 + E[X₁] * E[X₂]) / 2`!
  have htwoCallProb : ∀ (A : Matrix (Fin m) (Fin n) R) (b : Fin m → R)
      (z₁ z₂ : Fin n → R) (h₁ h₂ : R),
      (((unifPMF Bool).bind fun t₁ => unifU.bind fun u₁ =>
          (unifPMF Bool).bind fun t₂ => unifU.map fun u₂ =>
            ((D (fun i j => A i j + u₁ i * z₁ j,
                 fun i => b i + (h₁ + if t₁ then 1 else 0) * u₁ i) == !t₁) ==
             (D (fun i j => A i j + u₂ i * z₂ j,
                 fun i => b i + (h₂ + if t₂ then 1 else 0) * u₂ i) == !t₂))) true).toReal =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) *
        (∑ t₁ : Bool, ∑ u₁ : Fin m → R, (unifPMF Bool t₁).toReal * (unifU u₁).toReal * X A b z₁ h₁ t₁ u₁) *
        (∑ t₂ : Bool, ∑ u₂ : Fin m → R, (unifPMF Bool t₂).toReal * (unifU u₂).toReal * X A b z₂ h₂ t₂ u₂) := by
    intro A b z₁ z₂ h₁ h₂
    rw [pmf_bind_toReal]
    simp_rw [pmf_bind_toReal, pmf_map_pure_bool_toReal, bool_eq_indicator]
    have hsum1 : ∀ (a : Bool → (Fin m → R) → ℝ) (c : Bool → (Fin m → R) → ℝ),
        (∑ t₁ : Bool, (unifPMF Bool t₁).toReal *
          ∑ u₁ : Fin m → R, (unifU u₁).toReal *
            ∑ t₂ : Bool, (unifPMF Bool t₂).toReal *
              ∑ u₂ : Fin m → R, (unifU u₂).toReal * ((1 + a t₁ u₁ * c t₂ u₂) / 2)) =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) *
          (∑ t₁ : Bool, ∑ u₁ : Fin m → R, (unifPMF Bool t₁).toReal * (unifU u₁).toReal * a t₁ u₁) *
          (∑ t₂ : Bool, ∑ u₂ : Fin m → R, (unifPMF Bool t₂).toReal * (unifU u₂).toReal * c t₂ u₂) := by
      intro a c
      have hinner2 : ∀ t₁ u₁,
          (∑ t₂ : Bool, (unifPMF Bool t₂).toReal *
            ∑ u₂ : Fin m → R, (unifU u₂).toReal * ((1 + a t₁ u₁ * c t₂ u₂) / 2)) =
          (1 / 2 : ℝ) + (1 / 2 : ℝ) * a t₁ u₁ *
            (∑ t₂ : Bool, ∑ u₂ : Fin m → R, (unifPMF Bool t₂).toReal * (unifU u₂).toReal * c t₂ u₂) := by
        intro t₁ u₁
        have h1 : ∀ t₂ : Bool,
            (∑ u₂ : Fin m → R, (unifU u₂).toReal * ((1 + a t₁ u₁ * c t₂ u₂) / 2)) =
            (1 / 2 : ℝ) + (1 / 2 : ℝ) * a t₁ u₁ * ∑ u₂ : Fin m → R, (unifU u₂).toReal * c t₂ u₂ := by
          intro t₂
          have heq : ∀ u₂, (unifU u₂).toReal * ((1 + a t₁ u₁ * c t₂ u₂) / 2) =
              (unifU u₂).toReal * (1 / 2 : ℝ) + ((1 / 2 : ℝ) * a t₁ u₁) * ((unifU u₂).toReal * c t₂ u₂) := by
            intro u₂; ring
          simp_rw [heq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            pmf_sum_toReal_eq_one, one_mul]
        simp_rw [h1]
        have heq2 : ∀ t₂ : Bool,
            (unifPMF Bool t₂).toReal *
              ((1 / 2 : ℝ) + (1 / 2 : ℝ) * a t₁ u₁ * ∑ u₂ : Fin m → R, (unifU u₂).toReal * c t₂ u₂) =
            (unifPMF Bool t₂).toReal * (1 / 2 : ℝ) +
              ((1 / 2 : ℝ) * a t₁ u₁) * ∑ u₂ : Fin m → R, (unifPMF Bool t₂).toReal * (unifU u₂).toReal * c t₂ u₂ := by
          intro t₂
          rw [mul_add, ← mul_assoc, mul_left_comm ((unifPMF Bool t₂).toReal), Finset.mul_sum]
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u₂ _ => by ring
        simp_rw [heq2, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          pmf_sum_toReal_eq_one, one_mul]
      simp_rw [hinner2]
      set C := ∑ t₂ : Bool, ∑ u₂ : Fin m → R, (unifPMF Bool t₂).toReal * (unifU u₂).toReal * c t₂ u₂
      have h1 : ∀ t₁ : Bool,
          (∑ u₁ : Fin m → R, (unifU u₁).toReal * ((1 / 2 : ℝ) + (1 / 2 : ℝ) * a t₁ u₁ * C)) =
          (1 / 2 : ℝ) + (1 / 2 : ℝ) * (∑ u₁ : Fin m → R, (unifU u₁).toReal * a t₁ u₁) * C := by
        intro t₁
        have heq : ∀ u₁, (unifU u₁).toReal * ((1 / 2 : ℝ) + (1 / 2 : ℝ) * a t₁ u₁ * C) =
            (unifU u₁).toReal * (1 / 2 : ℝ) + ((1 / 2 : ℝ) * C) * ((unifU u₁).toReal * a t₁ u₁) := by
          intro u₁; ring
        simp_rw [heq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          pmf_sum_toReal_eq_one, one_mul]
        ring
      simp_rw [h1]
      have heq2 : ∀ t₁ : Bool,
          (unifPMF Bool t₁).toReal *
            ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (∑ u₁ : Fin m → R, (unifU u₁).toReal * a t₁ u₁) * C) =
          (unifPMF Bool t₁).toReal * (1 / 2 : ℝ) +
            ((1 / 2 : ℝ) * C) * ∑ u₁ : Fin m → R, (unifPMF Bool t₁).toReal * (unifU u₁).toReal * a t₁ u₁ := by
        intro t₁
        have hmul : ∀ X : ℝ,
            (unifPMF Bool t₁).toReal * ((1 / 2 : ℝ) * X * C) =
              ((1 / 2 : ℝ) * C) * ((unifPMF Bool t₁).toReal * X) := fun _ => by ring
        rw [mul_add, hmul]
        congr 1; congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₁ _ => by ring
      simp_rw [heq2, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        pmf_sum_toReal_eq_one, one_mul]
      ring
    exact hsum1 (X A b z₁ h₁) (X A b z₂ h₂)
  -- 1. Random side: `Pr_unif[twoCallRankOneRed D = true] = 1/2` (since uniform `h₂` makes `E[X₂] = 0`)!
  have hUnifHalf :
      ((unifInstanceDist (unifPMF (Matrix (Fin (m + 2)) (Fin n) R))).bind
        (twoCallRankOneRed D) true).toReal = (1 / 2 : ℝ) := by
    have hrewrite :
        (unifInstanceDist (unifPMF (Matrix (Fin (m + 2)) (Fin n) R))).bind (twoCallRankOneRed D) =
        (prodPMF unifA (prodPMF unifZ unifZ)).bind fun Az =>
          (prodPMF unifU (prodPMF unifH unifH)).bind fun bh =>
            (unifPMF Bool).bind fun t₁ =>
              unifU.bind fun u₁ =>
                (unifPMF Bool).bind fun t₂ =>
                  unifU.map fun u₂ =>
                    ((D (fun i j => Az.1 i j + u₁ i * Az.2.1 j,
                         fun i => bh.1 i + (bh.2.1 + if t₁ then 1 else 0) * u₁ i) == !t₁) ==
                     (D (fun i j => Az.1 i j + u₂ i * Az.2.2 j,
                         fun i => bh.1 i + (bh.2.2 + if t₂ then 1 else 0) * u₂ i) == !t₂)) := by
      unfold unifInstanceDist twoCallRankOneRed
      rw [← hsplitA, ← hsplitB]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      rfl
    rw [hrewrite, pmf_bind_toReal]
    have hperAz : ∀ Az : Matrix (Fin m) (Fin n) R × (Fin n → R) × (Fin n → R),
        (((prodPMF unifU (prodPMF unifH unifH)).bind fun bh =>
          (unifPMF Bool).bind fun t₁ =>
            unifU.bind fun u₁ =>
              (unifPMF Bool).bind fun t₂ =>
                unifU.map fun u₂ =>
                  ((D (fun i j => Az.1 i j + u₁ i * Az.2.1 j,
                       fun i => bh.1 i + (bh.2.1 + if t₁ then 1 else 0) * u₁ i) == !t₁) ==
                   (D (fun i j => Az.1 i j + u₂ i * Az.2.2 j,
                       fun i => bh.1 i + (bh.2.2 + if t₂ then 1 else 0) * u₂ i) == !t₂))) true).toReal =
        (1 / 2 : ℝ) := by
      intro ⟨A, z₁, z₂⟩
      rw [pmf_bind_toReal]
      simp_rw [htwoCallProb]
      -- Sum over `bh = (b, h₁, h₂)`: factor out `∑ h₂, unifH(h₂) * E_{t₂, u₂}[X₂]` which is 0!
      rw [Fintype.sum_prod_type]
      have hperB : ∀ b : Fin m → R,
          (∑ hh : R × R, (prodPMF unifU (prodPMF unifH unifH) (b, hh)).toReal *
            ((1 / 2 : ℝ) + (1 / 2 : ℝ) *
              (∑ t₁ : Bool, ∑ u₁ : Fin m → R, (unifPMF Bool t₁).toReal * (unifU u₁).toReal * X A b z₁ hh.1 t₁ u₁) *
              (∑ t₂ : Bool, ∑ u₂ : Fin m → R, (unifPMF Bool t₂).toReal * (unifU u₂).toReal * X A b z₂ hh.2 t₂ u₂))) =
          (unifU b).toReal * (1 / 2 : ℝ) := by
        intro b
        rw [Fintype.sum_prod_type]
        have hzeroH2 : ∀ u₂ : Fin m → R,
            (∑ h₂ : R, (unifH h₂).toReal *
              ∑ t₂ : Bool, (unifPMF Bool t₂).toReal * X A b z₂ h₂ t₂ u₂) = 0 := by
          intro u₂
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          have hshift :
              (∑ h₂ : R, (unifH h₂).toReal * X A b z₂ h₂ true u₂) =
              -(∑ h₂ : R, (unifH h₂).toReal * X A b z₂ h₂ false u₂) := by
            have hbij : (∑ h₂ : R, (unifH h₂).toReal * X A b z₂ h₂ true u₂) =
                ∑ h₂' : R, (unifH h₂').toReal *
                  (if (D (fun i j => A i j + u₂ i * z₂ j, fun i => b i + h₂' * u₂ i) == false)
                    then (1 : ℝ) else -1) := by
              refine Fintype.sum_bijective (fun h₂ : R => h₂ + 1) (Equiv.addRight (1 : R)).bijective _ _ fun h₂ => ?_
              simp only [unifH, unifPMF_toReal, X, ↓reduceIte, Bool.not_true]
            rw [hbij, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun h₂ _ => ?_
            simp only [X, Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false]
            cases D (fun i j => A i j + u₂ i * z₂ j, fun i => b i + h₂ * u₂ i) <;> simp
          simp only [Fintype.sum_bool, unifPMF_toReal, Fintype.card_bool, Nat.cast_ofNat]
          have hpull : ∀ t : Bool,
              (∑ h₂ : R, (unifH h₂).toReal * (2⁻¹ * X A b z₂ h₂ t u₂)) =
                2⁻¹ * ∑ h₂ : R, (unifH h₂).toReal * X A b z₂ h₂ t u₂ := by
            intro t; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hpull true, hpull false, hshift]
          ring
        have hzeroSumH2 :
            (∑ h₂ : R, (unifH h₂).toReal *
              (∑ t₂ : Bool, ∑ u₂ : Fin m → R, (unifPMF Bool t₂).toReal * (unifU u₂).toReal * X A b z₂ h₂ t₂ u₂)) = 0 := by
          calc
            (∑ h₂ : R, (unifH h₂).toReal *
                (∑ t₂ : Bool, ∑ u₂ : Fin m → R, (unifPMF Bool t₂).toReal * (unifU u₂).toReal * X A b z₂ h₂ t₂ u₂))
              = ∑ u₂ : Fin m → R, (unifU u₂).toReal *
                  (∑ h₂ : R, (unifH h₂).toReal *
                    ∑ t₂ : Bool, (unifPMF Bool t₂).toReal * X A b z₂ h₂ t₂ u₂) := by
                  simp_rw [Finset.mul_sum]
                  rw [Finset.sum_comm]
                  have hsw : ∀ t₂ : Bool,
                      (∑ h₂ : R, ∑ u₂ : Fin m → R,
                        (unifH h₂).toReal * ((unifPMF Bool t₂).toReal * (unifU u₂).toReal * X A b z₂ h₂ t₂ u₂)) =
                      ∑ u₂ : Fin m → R, ∑ h₂ : R,
                        (unifH h₂).toReal * ((unifPMF Bool t₂).toReal * (unifU u₂).toReal * X A b z₂ h₂ t₂ u₂) :=
                    fun _ => Finset.sum_comm
                  simp_rw [hsw]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun u₂ _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun h₂ _ => ?_
                  refine Finset.sum_congr rfl fun t₂ _ => by ring
            _ = 0 := Finset.sum_eq_zero fun u₂ _ => by rw [hzeroH2 u₂, mul_zero]
        have hperH1 : ∀ h₁ : R,
            (∑ h₂ : R, (prodPMF unifU (prodPMF unifH unifH) (b, h₁, h₂)).toReal *
              ((1 / 2 : ℝ) + (1 / 2 : ℝ) *
                (∑ t₁ : Bool, ∑ u₁ : Fin m → R, (unifPMF Bool t₁).toReal * (unifU u₁).toReal * X A b z₁ h₁ t₁ u₁) *
                (∑ t₂ : Bool, ∑ u₂ : Fin m → R, (unifPMF Bool t₂).toReal * (unifU u₂).toReal * X A b z₂ h₂ t₂ u₂))) =
            (unifU b).toReal * (unifH h₁).toReal * (1 / 2 : ℝ) := by
          intro h₁
          set C₁ := ∑ t₁ : Bool, ∑ u₁ : Fin m → R, (unifPMF Bool t₁).toReal * (unifU u₁).toReal * X A b z₁ h₁ t₁ u₁
          have hrew : ∀ h₂ : R,
              (prodPMF unifU (prodPMF unifH unifH) (b, h₁, h₂)).toReal *
                ((1 / 2 : ℝ) + (1 / 2 : ℝ) * C₁ *
                  (∑ t₂ : Bool, ∑ u₂ : Fin m → R, (unifPMF Bool t₂).toReal * (unifU u₂).toReal * X A b z₂ h₂ t₂ u₂)) =
              ((unifU b).toReal * (unifH h₁).toReal * (1 / 2 : ℝ)) * (unifH h₂).toReal +
              ((unifU b).toReal * (unifH h₁).toReal * (1 / 2 : ℝ) * C₁) *
                ((unifH h₂).toReal *
                  (∑ t₂ : Bool, ∑ u₂ : Fin m → R, (unifPMF Bool t₂).toReal * (unifU u₂).toReal * X A b z₂ h₂ t₂ u₂)) := by
            intro h₂
            simp only [prodPMF_apply, ENNReal.toReal_mul]; ring
          simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, pmf_sum_toReal_eq_one,
            hzeroSumH2, mul_one, mul_zero, add_zero]
        simp_rw [hperH1]
        rw [← Finset.sum_mul, ← Finset.mul_sum, pmf_sum_toReal_eq_one, mul_one]
      simp_rw [hperB, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
    simp_rw [hperAz, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
  -- 2. Real side: `Pr_real[twoCallRankOneRed D = true] ≥ 1/2 + (1/2) * E_{s, e}[(noisyGap D s e)^2]`!
  -- For fixed `(A, s, e)`, define `g(A, s, e) = E_{z, t, u}[X A (A s + e) z (z ⬝ᵥ s) t u]`.
  let g (A : Matrix (Fin m) (Fin n) R) (s : Fin n → R) (e : Fin m → R) : ℝ :=
    ∑ z : Fin n → R, (unifZ z).toReal *
      ∑ t : Bool, ∑ u : Fin m → R, (unifPMF Bool t).toReal * (unifU u).toReal *
        X A (A *ᵥ s + e) z (z ⬝ᵥ s) t u
  -- Check `E_A[g(A, s, e)] = noisyGap D s e`!
  have hmeanG : ∀ (s : Fin n → R) (e : Fin m → R),
      ∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * g A s e = noisyGap D s e := by
    intro s e
    -- Fix `z` and `u`: `A ↦ A + u zᵀ` is a bijection on `Matrix (Fin m) (Fin n) R`!
    have hforZU : ∀ (z : Fin n → R) (u : Fin m → R),
        (∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal *
          ∑ t : Bool, (unifPMF Bool t).toReal * X A (A *ᵥ s + e) z (z ⬝ᵥ s) t u) =
        (((unifA.map fun A' => D (A', A' *ᵥ s + e)) true).toReal -
         ((unifA.map fun A' => D (A', A' *ᵥ s + e + u)) true).toReal) := by
      intro z u
      let shiftA : Matrix (Fin m) (Fin n) R ≃ Matrix (Fin m) (Fin n) R :=
        Equiv.addRight (Matrix.of (fun i j => u i * z j))
      have hmul : ∀ A : Matrix (Fin m) (Fin n) R,
          (fun i => (A *ᵥ s + e) i + (z ⬝ᵥ s) * u i) = shiftA A *ᵥ s + e := by
        intro A
        funext i
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
        have hsum : ∑ j : Fin n, (A i j + u i * z j) * s j =
            (∑ j : Fin n, A i j * s j) + (∑ j : Fin n, z j * s j) * u i := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        change (∑ j : Fin n, A i j * s j) + e i + (∑ j : Fin n, z j * s j) * u i =
          (∑ j : Fin n, (A i j + u i * z j) * s j) + e i
        rw [hsum]; ring
      have hmul1 : ∀ A : Matrix (Fin m) (Fin n) R,
          (fun i => (A *ᵥ s + e) i + (z ⬝ᵥ s + 1) * u i) = shiftA A *ᵥ s + e + u := by
        intro A
        funext i
        have hi := congrFun (hmul A) i
        simp only [Pi.add_apply] at hi ⊢
        linear_combination hi
      have hfalse :
          (∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * X A (A *ᵥ s + e) z (z ⬝ᵥ s) false u) =
          2 * ((unifA.map fun A' => D (A', A' *ᵥ s + e)) true).toReal - 1 := by
        have hbij :
            (∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * X A (A *ᵥ s + e) z (z ⬝ᵥ s) false u) =
            ∑ A' : Matrix (Fin m) (Fin n) R, (unifA A').toReal *
              (2 * (if D (A', A' *ᵥ s + e) then (1 : ℝ) else 0) - 1) := by
          refine Fintype.sum_bijective shiftA shiftA.bijective _ _ fun A => ?_
          simp only [unifA, unifPMF_toReal, X, Bool.false_eq_true, ↓reduceIte, add_zero,
            Bool.not_false, hmul A]
          change _ * (if (D (shiftA A, shiftA A *ᵥ s + e) == true) then (1 : ℝ) else -1) = _
          cases D (shiftA A, shiftA A *ᵥ s + e) <;> simp; ring
        rw [hbij, pmf_map_pure_bool_toReal]
        have hsp : ∀ A' : Matrix (Fin m) (Fin n) R,
            (unifA A').toReal * (2 * (if D (A', A' *ᵥ s + e) then (1 : ℝ) else 0) - 1) =
            2 * ((unifA A').toReal * (if D (A', A' *ᵥ s + e) then (1 : ℝ) else 0)) - (unifA A').toReal := by
          intro A'; ring
        simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, pmf_sum_toReal_eq_one]
      have htrue :
          (∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * X A (A *ᵥ s + e) z (z ⬝ᵥ s) true u) =
          1 - 2 * ((unifA.map fun A' => D (A', A' *ᵥ s + e + u)) true).toReal := by
        have hbij :
            (∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * X A (A *ᵥ s + e) z (z ⬝ᵥ s) true u) =
            ∑ A' : Matrix (Fin m) (Fin n) R, (unifA A').toReal *
              (1 - 2 * (if D (A', A' *ᵥ s + e + u) then (1 : ℝ) else 0)) := by
          refine Fintype.sum_bijective shiftA shiftA.bijective _ _ fun A => ?_
          simp only [unifA, unifPMF_toReal, X, ↓reduceIte, Bool.not_true, hmul1 A]
          change _ * (if (D (shiftA A, shiftA A *ᵥ s + e + u) == false) then (1 : ℝ) else -1) = _
          cases D (shiftA A, shiftA A *ᵥ s + e + u) <;> simp; ring
        rw [hbij, pmf_map_pure_bool_toReal]
        have hsp : ∀ A' : Matrix (Fin m) (Fin n) R,
            (unifA A').toReal * (1 - 2 * (if D (A', A' *ᵥ s + e + u) then (1 : ℝ) else 0)) =
            (unifA A').toReal - 2 * ((unifA A').toReal * (if D (A', A' *ᵥ s + e + u) then (1 : ℝ) else 0)) := by
          intro A'; ring
        simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, pmf_sum_toReal_eq_one]
      simp only [Fintype.sum_bool, unifPMF_toReal, Fintype.card_bool, Nat.cast_ofNat]
      have hre : ∀ A : Matrix (Fin m) (Fin n) R,
          (unifA A).toReal * (2⁻¹ * X A (A *ᵥ s + e) z (z ⬝ᵥ s) true u +
            2⁻¹ * X A (A *ᵥ s + e) z (z ⬝ᵥ s) false u) =
          (2⁻¹ : ℝ) * ((unifA A).toReal * X A (A *ᵥ s + e) z (z ⬝ᵥ s) true u) +
          (2⁻¹ : ℝ) * ((unifA A).toReal * X A (A *ᵥ s + e) z (z ⬝ᵥ s) false u) := by
        intro A; ring
      simp_rw [hre, Finset.sum_add_distrib, ← Finset.mul_sum, htrue, hfalse]
      ring
    -- Average `hforZU` over `u ← unifU` and `z ← unifZ`!
    have hunifSum :
        (∑ u : Fin m → R, (unifU u).toReal * ((unifA.map fun A' => D (A', A' *ᵥ s + e + u)) true).toReal) =
        ((unifInstanceDist unifA).map D true).toReal := by
      have hdist :
          (unifU.bind fun u => unifA.map fun A' => D (A', A' *ᵥ s + e + u)) =
          (unifInstanceDist unifA).map D := by
        unfold unifInstanceDist
        rw [PMF.map_bind, pmf_bind_map_comm unifU unifA]
        refine congrArg _ (funext fun A' => ?_)
        rw [PMF.map_comp]
        have hsh := unifPMF_map_add_left (G := Fin m → R) (A' *ᵥ s + e)
        conv_rhs => rw [← hsh, PMF.map_comp]
        rfl
      rw [← hdist, pmf_bind_toReal]
    calc
      ∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * g A s e
        = ∑ z : Fin n → R, (unifZ z).toReal *
            ∑ u : Fin m → R, (unifU u).toReal *
              ∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal *
                ∑ t : Bool, (unifPMF Bool t).toReal * X A (A *ᵥ s + e) z (z ⬝ᵥ s) t u := by
            dsimp only [g]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            have hswap : ∀ A : Matrix (Fin m) (Fin n) R,
                (∑ t : Bool, ∑ u : Fin m → R,
                  (unifA A).toReal * ((unifZ z).toReal * ((unifPMF Bool t).toReal * (unifU u).toReal *
                    X A (A *ᵥ s + e) z (z ⬝ᵥ s) t u))) =
                ∑ u : Fin m → R, ∑ t : Bool,
                  (unifZ z).toReal * ((unifU u).toReal * ((unifA A).toReal *
                    ((unifPMF Bool t).toReal * X A (A *ᵥ s + e) z (z ⬝ᵥ s) t u))) := by
              intro A; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => by ring
            simp_rw [hswap]
            rw [Finset.sum_comm]
      _ = ∑ z : Fin n → R, (unifZ z).toReal *
            ∑ u : Fin m → R, (unifU u).toReal *
              (((unifA.map fun A' => D (A', A' *ᵥ s + e)) true).toReal -
               ((unifA.map fun A' => D (A', A' *ᵥ s + e + u)) true).toReal) := by
            refine Finset.sum_congr rfl fun z _ => congrArg _ (Finset.sum_congr rfl fun u _ =>
              congrArg _ (hforZU z u))
      _ = noisyGap D s e := by
            have hperZ :
                (∑ u : Fin m → R, (unifU u).toReal *
                  (((unifA.map fun A' => D (A', A' *ᵥ s + e)) true).toReal -
                   ((unifA.map fun A' => D (A', A' *ᵥ s + e + u)) true).toReal)) =
                noisyGap D s e := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, pmf_sum_toReal_eq_one,
                one_mul, hunifSum]
              rfl
            simp_rw [hperZ]
            rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
  -- Compute exact real-side acceptance probability = `1/2 + (1/2) * E_{s, e, A}[g(A, s, e)^2]`.
  have hRealEq :
      ((noisyDist (unifPMF (Matrix (Fin (m + 2)) (Fin n) R)) σ (extendZeroPMF m 2 χ)).bind
        (twoCallRankOneRed D) true).toReal =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) *
        ∑ s : Fin n → R, ∑ e : Fin m → R, (σ s).toReal * (χ e).toReal *
          ∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * (g A s e) ^ 2 := by
    have hsplitReal :
        (noisyDist (unifPMF (Matrix (Fin (m + 2)) (Fin n) R)) σ (extendZeroPMF m 2 χ)).bind
          (twoCallRankOneRed D) =
        σ.bind fun s => χ.bind fun e => unifA.bind fun A =>
          unifZ.bind fun z₁ => unifZ.bind fun z₂ =>
            (unifPMF Bool).bind fun t₁ => unifU.bind fun u₁ =>
              (unifPMF Bool).bind fun t₂ => unifU.map fun u₂ =>
                ((D (fun i j => A i j + u₁ i * z₁ j,
                     fun i => (A *ᵥ s + e) i + (z₁ ⬝ᵥ s + if t₁ then 1 else 0) * u₁ i) == !t₁) ==
                 (D (fun i j => A i j + u₂ i * z₂ j,
                     fun i => (A *ᵥ s + e) i + (z₂ ⬝ᵥ s + if t₂ then 1 else 0) * u₂ i) == !t₂)) := by
      unfold noisyDist extendZeroPMF twoCallRankOneRed
      have hcommA :
          ((unifPMF (Matrix (Fin (m + 2)) (Fin n) R)).bind fun A_full =>
            σ.bind fun s =>
              (χ.map fun e => Fin.append e (fun _ : Fin 2 => (0 : R))).bind fun e_full =>
                (unifPMF Bool).bind fun t₁ => unifU.bind fun u₁ =>
                  (unifPMF Bool).bind fun t₂ => unifU.map fun u₂ =>
                    ((D (fun i j => (splitRows2 A_full).1 i j + u₁ i * (splitRows2 A_full).2.1 j,
                         fun i => (splitVec2 (A_full *ᵥ s + e_full)).1 i +
                           ((splitVec2 (A_full *ᵥ s + e_full)).2.1 + if t₁ then 1 else 0) * u₁ i) == !t₁) ==
                     (D (fun i j => (splitRows2 A_full).1 i j + u₂ i * (splitRows2 A_full).2.2 j,
                         fun i => (splitVec2 (A_full *ᵥ s + e_full)).1 i +
                           ((splitVec2 (A_full *ᵥ s + e_full)).2.2 + if t₂ then 1 else 0) * u₂ i) == !t₂))) =
          (σ.bind fun s => χ.bind fun e =>
            ((unifPMF (Matrix (Fin (m + 2)) (Fin n) R)).map splitRows2).bind fun Az =>
              (unifPMF Bool).bind fun t₁ => unifU.bind fun u₁ =>
                (unifPMF Bool).bind fun t₂ => unifU.map fun u₂ =>
                  ((D (fun i j => Az.1 i j + u₁ i * Az.2.1 j,
                       fun i => (Az.1 *ᵥ s + e) i + (Az.2.1 ⬝ᵥ s + if t₁ then 1 else 0) * u₁ i) == !t₁) ==
                   (D (fun i j => Az.1 i j + u₂ i * Az.2.2 j,
                       fun i => (Az.1 *ᵥ s + e) i + (Az.2.2 ⬝ᵥ s + if t₂ then 1 else 0) * u₂ i) == !t₂))) := by
        simp only [PMF.bind_map, Function.comp_def]
        rw [PMF.bind_comm (unifPMF (Matrix (Fin (m + 2)) (Fin n) R)) σ]
        refine congrArg _ (funext fun s => ?_)
        rw [PMF.bind_comm (unifPMF (Matrix (Fin (m + 2)) (Fin n) R)) χ]
        refine congrArg _ (funext fun e => ?_)
        refine congrArg _ (funext fun A_full => ?_)
        have hsv : splitVec2 (A_full *ᵥ s + Fin.append e (fun _ : Fin 2 => (0 : R))) =
            ((splitRows2 A_full).1 *ᵥ s + e, (splitRows2 A_full).2.1 ⬝ᵥ s, (splitRows2 A_full).2.2 ⬝ᵥ s) := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · ext i; simp [splitVec2, splitRows2, Matrix.mulVec, Fin.append_left]
          · simp [splitVec2, splitRows2, Matrix.mulVec, Fin.append_right]
          · simp [splitVec2, splitRows2, Matrix.mulVec, Fin.append_right]
        simp only [hsv]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      rw [show ((unifPMF (Matrix (Fin (m + 2)) (Fin n) R)).bind fun a =>
            σ.bind fun a_1 =>
              χ.bind fun x =>
                (unifPMF Bool).bind fun t₁ =>
                  unifU.bind fun u₁ =>
                    (unifPMF Bool).bind fun t₂ =>
                      unifU.map fun u₂ =>
                        ((D (fun i j => (splitRows2 a).1 i j + u₁ i * (splitRows2 a).2.1 j,
                             fun i => (splitVec2 (a *ᵥ a_1 + Fin.append x fun _ => 0)).1 i +
                               ((splitVec2 (a *ᵥ a_1 + Fin.append x fun _ => 0)).2.1 + if t₁ then 1 else 0) * u₁ i) == !t₁) ==
                         (D (fun i j => (splitRows2 a).1 i j + u₂ i * (splitRows2 a).2.2 j,
                             fun i => (splitVec2 (a *ᵥ a_1 + Fin.append x fun _ => 0)).1 i +
                               ((splitVec2 (a *ᵥ a_1 + Fin.append x fun _ => 0)).2.2 + if t₂ then 1 else 0) * u₂ i) == !t₂))) =
          ((unifPMF (Matrix (Fin (m + 2)) (Fin n) R)).bind fun A_full =>
            σ.bind fun s =>
              (χ.map fun e => Fin.append e (fun _ : Fin 2 => (0 : R))).bind fun e_full =>
                (unifPMF Bool).bind fun t₁ => unifU.bind fun u₁ =>
                  (unifPMF Bool).bind fun t₂ => unifU.map fun u₂ =>
                    ((D (fun i j => (splitRows2 A_full).1 i j + u₁ i * (splitRows2 A_full).2.1 j,
                         fun i => (splitVec2 (A_full *ᵥ s + e_full)).1 i +
                           ((splitVec2 (A_full *ᵥ s + e_full)).2.1 + if t₁ then 1 else 0) * u₁ i) == !t₁) ==
                     (D (fun i j => (splitRows2 A_full).1 i j + u₂ i * (splitRows2 A_full).2.2 j,
                         fun i => (splitVec2 (A_full *ᵥ s + e_full)).1 i +
                           ((splitVec2 (A_full *ᵥ s + e_full)).2.2 + if t₂ then 1 else 0) * u₂ i) == !t₂))) by
        simp only [PMF.bind_map, Function.comp_def]]
      rw [hcommA, hsplitA]
      simp only [prodPMF, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [hsplitReal, pmf_bind_toReal]
    have hstepReal :
        (∑ s : Fin n → R, (σ s).toReal *
          ((χ.bind fun e => unifA.bind fun A => unifZ.bind fun z₁ => unifZ.bind fun z₂ =>
            (unifPMF Bool).bind fun t₁ => unifU.bind fun u₁ =>
              (unifPMF Bool).bind fun t₂ => unifU.map fun u₂ =>
                ((D (fun i j => A i j + u₁ i * z₁ j,
                     fun i => (A *ᵥ s + e) i + (z₁ ⬝ᵥ s + if t₁ then 1 else 0) * u₁ i) == !t₁) ==
                 (D (fun i j => A i j + u₂ i * z₂ j,
                     fun i => (A *ᵥ s + e) i + (z₂ ⬝ᵥ s + if t₂ then 1 else 0) * u₂ i) == !t₂))) true).toReal) =
        ∑ s : Fin n → R, (σ s).toReal *
          ∑ e : Fin m → R, (χ e).toReal *
            ∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal *
              ∑ z₁ : Fin n → R, (unifZ z₁).toReal *
                ∑ z₂ : Fin n → R, (unifZ z₂).toReal *
                  ((1 / 2 : ℝ) + (1 / 2 : ℝ) *
                    (∑ t₁ : Bool, ∑ u₁ : Fin m → R, (unifPMF Bool t₁).toReal * (unifU u₁).toReal *
                      X A (A *ᵥ s + e) z₁ (z₁ ⬝ᵥ s) t₁ u₁) *
                    (∑ t₂ : Bool, ∑ u₂ : Fin m → R, (unifPMF Bool t₂).toReal * (unifU u₂).toReal *
                      X A (A *ᵥ s + e) z₂ (z₂ ⬝ᵥ s) t₂ u₂)) := by
      refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
      rw [pmf_bind_toReal]; refine Finset.sum_congr rfl fun e _ => congrArg _ ?_
      rw [pmf_bind_toReal]; refine Finset.sum_congr rfl fun A _ => congrArg _ ?_
      rw [pmf_bind_toReal]; refine Finset.sum_congr rfl fun z₁ _ => congrArg _ ?_
      rw [pmf_bind_toReal]; refine Finset.sum_congr rfl fun z₂ _ => congrArg _ ?_
      exact htwoCallProb A (A *ᵥ s + e) z₁ z₂ (z₁ ⬝ᵥ s) (z₂ ⬝ᵥ s)
    rw [hstepReal]
    have hperA : ∀ (s : Fin n → R) (e : Fin m → R) (A : Matrix (Fin m) (Fin n) R),
        (∑ z₁ : Fin n → R, (unifZ z₁).toReal *
          ∑ z₂ : Fin n → R, (unifZ z₂).toReal *
            ((1 / 2 : ℝ) + (1 / 2 : ℝ) *
              (∑ t₁ : Bool, ∑ u₁ : Fin m → R, (unifPMF Bool t₁).toReal * (unifU u₁).toReal *
                X A (A *ᵥ s + e) z₁ (z₁ ⬝ᵥ s) t₁ u₁) *
              (∑ t₂ : Bool, ∑ u₂ : Fin m → R, (unifPMF Bool t₂).toReal * (unifU u₂).toReal *
                X A (A *ᵥ s + e) z₂ (z₂ ⬝ᵥ s) t₂ u₂))) =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * (g A s e) ^ 2 := by
      intro s e A
      let h (z : Fin n → R) : ℝ :=
        ∑ t : Bool, ∑ u : Fin m → R, (unifPMF Bool t).toReal * (unifU u).toReal *
          X A (A *ᵥ s + e) z (z ⬝ᵥ s) t u
      have hg : g A s e = ∑ z : Fin n → R, (unifZ z).toReal * h z := rfl
      have hinner : ∀ z₁ : Fin n → R,
          (∑ z₂ : Fin n → R, (unifZ z₂).toReal * ((1 / 2 : ℝ) + (1 / 2 : ℝ) * h z₁ * h z₂)) =
          (1 / 2 : ℝ) + (1 / 2 : ℝ) * h z₁ * g A s e := by
        intro z₁
        have hrw : ∀ z₂ : Fin n → R,
            (unifZ z₂).toReal * ((1 / 2 : ℝ) + (1 / 2 : ℝ) * h z₁ * h z₂) =
            (unifZ z₂).toReal * (1 / 2 : ℝ) + ((1 / 2 : ℝ) * h z₁) * ((unifZ z₂).toReal * h z₂) := by
          intro z₂; ring
        simp_rw [hrw, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          pmf_sum_toReal_eq_one, one_mul, hg]
      simp_rw [show ∀ z₁ z₂,
          (1 / 2 : ℝ) + (1 / 2 : ℝ) *
            (∑ t₁ : Bool, ∑ u₁ : Fin m → R, (unifPMF Bool t₁).toReal * (unifU u₁).toReal *
              X A (A *ᵥ s + e) z₁ (z₁ ⬝ᵥ s) t₁ u₁) *
            (∑ t₂ : Bool, ∑ u₂ : Fin m → R, (unifPMF Bool t₂).toReal * (unifU u₂).toReal *
              X A (A *ᵥ s + e) z₂ (z₂ ⬝ᵥ s) t₂ u₂) =
          (1 / 2 : ℝ) + (1 / 2 : ℝ) * h z₁ * h z₂ from fun _ _ => rfl, hinner]
      have hrw1 : ∀ z₁ : Fin n → R,
          (unifZ z₁).toReal * ((1 / 2 : ℝ) + (1 / 2 : ℝ) * h z₁ * g A s e) =
          (unifZ z₁).toReal * (1 / 2 : ℝ) + ((1 / 2 : ℝ) * g A s e) * ((unifZ z₁).toReal * h z₁) := by
        intro z₁; ring
      simp_rw [hrw1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        pmf_sum_toReal_eq_one, one_mul, ← hg]
      ring
    simp_rw [hperA]
    have hperSE : ∀ (s : Fin n → R) (e : Fin m → R),
        (∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (g A s e) ^ 2)) =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * ∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * (g A s e) ^ 2 := by
      intro s e
      have hrw : ∀ A, (unifA A).toReal * ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (g A s e) ^ 2) =
          (unifA A).toReal * (1 / 2 : ℝ) + (1 / 2 : ℝ) * ((unifA A).toReal * (g A s e) ^ 2) := fun _ => by ring
      simp_rw [hrw, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        pmf_sum_toReal_eq_one, one_mul]
    simp_rw [hperSE]
    have hperS : ∀ s : Fin n → R,
        (∑ e : Fin m → R, (χ e).toReal *
          ((1 / 2 : ℝ) + (1 / 2 : ℝ) * ∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * (g A s e) ^ 2)) =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * ∑ e : Fin m → R, (χ e).toReal *
          ∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * (g A s e) ^ 2 := by
      intro s
      have hrw : ∀ e, (χ e).toReal *
          ((1 / 2 : ℝ) + (1 / 2 : ℝ) * ∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * (g A s e) ^ 2) =
          (χ e).toReal * (1 / 2 : ℝ) + (1 / 2 : ℝ) * ((χ e).toReal *
            ∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * (g A s e) ^ 2) := fun _ => by ring
      simp_rw [hrw, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        pmf_sum_toReal_eq_one, one_mul]
    simp_rw [hperS]
    have hrwS : ∀ s : Fin n → R,
        (σ s).toReal * ((1 / 2 : ℝ) + (1 / 2 : ℝ) * ∑ e : Fin m → R, (χ e).toReal *
          ∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * (g A s e) ^ 2) =
        (σ s).toReal * (1 / 2 : ℝ) + (1 / 2 : ℝ) * ∑ e : Fin m → R, (σ s).toReal * (χ e).toReal *
          ∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * (g A s e) ^ 2 := by
      intro s
      rw [mul_add]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    simp_rw [hrwS, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      pmf_sum_toReal_eq_one, one_mul]
  -- 3. Apply Jensen's inequality `E_A[g(A, s, e)^2] ≥ (E_A[g(A, s, e)])^2 = (noisyGap D s e)^2`!
  have hjensen : ∀ (s : Fin n → R) (e : Fin m → R),
      (noisyGap D s e) ^ 2 ≤ ∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * (g A s e) ^ 2 := by
    intro s e
    rw [← hmeanG s e]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun A : Matrix (Fin m) (Fin n) R => Real.sqrt (unifA A).toReal)
      (fun A : Matrix (Fin m) (Fin n) R => Real.sqrt (unifA A).toReal * g A s e)
    have hlhs : (∑ A : Matrix (Fin m) (Fin n) R,
        Real.sqrt (unifA A).toReal * (Real.sqrt (unifA A).toReal * g A s e)) =
        ∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * g A s e := by
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (pmf_toReal_nonneg unifA A)]
    have hrhs1 : (∑ A : Matrix (Fin m) (Fin n) R, (Real.sqrt (unifA A).toReal) ^ 2) = 1 := by
      simp_rw [Real.sq_sqrt (pmf_toReal_nonneg unifA _), pmf_sum_toReal_eq_one]
    have hrhs2 : (∑ A : Matrix (Fin m) (Fin n) R, (Real.sqrt (unifA A).toReal * g A s e) ^ 2) =
        ∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * (g A s e) ^ 2 := by
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [mul_pow, Real.sq_sqrt (pmf_toReal_nonneg unifA A)]
    rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
    exact hcs
  unfold noisyAdvRand
  rw [hRealEq, hUnifHalf, add_sub_cancel_left]
  have hnonneg :
      0 ≤ (1 / 2 : ℝ) * ∑ s : Fin n → R, ∑ e : Fin m → R, (σ s).toReal * (χ e).toReal *
        ∑ A : Matrix (Fin m) (Fin n) R, (unifA A).toReal * (g A s e) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun e _ =>
      mul_nonneg (mul_nonneg (pmf_toReal_nonneg σ s) (pmf_toReal_nonneg χ e))
        (Finset.sum_nonneg fun A _ => mul_nonneg (pmf_toReal_nonneg unifA A) (sq_nonneg _)))
  rw [abs_of_nonneg hnonneg]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun e _ => ?_
  exact mul_le_mul_of_nonneg_left (hjensen s e)
    (mul_nonneg (pmf_toReal_nonneg σ s) (pmf_toReal_nonneg χ e))

/-- **Two-Call Rényi-2 Decision Transfer (`000063` Lemma 6.3 + Theorem 6.4 `OtherLaw`)**:
For ANY finite commutative ring `R`, secret distribution `σ`, error distributions `χ, χ'` with
`χ'.support ⊆ χ.support`, and distinguisher `D`:
  `Adv_{σ, χ'}(D) ≤ √(2 · R₂(χ' ‖ χ) · R₂(σ ‖ U) · Adv_{U, χ^{+2}}(twoCallRankOneRed D))`! -/
theorem other_law_renyi2_decision_pmf (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (n m : ℕ) (σ : PMF (Fin n → R)) (χ χ' : PMF (Fin m → R))
    (habs : ∀ e : Fin m → R, χ' e ≠ 0 → χ e ≠ 0)
    (D : Matrix (Fin m) (Fin n) R × (Fin m → R) → Bool) :
    noisyAdvRand (unifPMF (Matrix (Fin m) (Fin n) R)) σ χ' (fun x => PMF.pure (D x)) ≤
      Real.sqrt (2 * renyi2 χ' χ * renyi2 σ (unifPMF (Fin n → R)) *
        plainAdvRand R n (m + 2) (extendZeroPMF m 2 χ) (twoCallRankOneRed D)) := by
  let unifA := unifPMF (Matrix (Fin m) (Fin n) R)
  let unifS := unifPMF (Fin n → R)
  -- Express `Adv_{σ, χ'}(D) = |𝔼_{s ← σ, e ← χ'}[noisyGap D s e]|`.
  have hadvEq :
      noisyAdvRand unifA σ χ' (fun x => PMF.pure (D x)) =
      |∑ se : (Fin n → R) × (Fin m → R), (prodPMF σ χ' se).toReal * noisyGap D se.1 se.2| := by
    unfold noisyAdvRand noisyDist
    have hreal :
        (((unifA.bind fun A => σ.bind fun s => χ'.map fun e => (A, A *ᵥ s + e)).bind
          (fun x => PMF.pure (D x))) true).toReal =
        ∑ se : (Fin n → R) × (Fin m → R), (prodPMF σ χ' se).toReal *
          ((unifA.map fun A => D (A, A *ᵥ se.1 + se.2)) true).toReal := by
      have hcomm :
          ((unifA.bind fun A => σ.bind fun s => χ'.map fun e => (A, A *ᵥ s + e)).bind
            (fun x => PMF.pure (D x))) =
          ((prodPMF σ χ').bind fun se => unifA.map fun A => D (A, A *ᵥ se.1 + se.2)) := by
        simp only [prodPMF, PMF.bind_bind, PMF.bind_map, Function.comp_def]
        rw [PMF.bind_comm unifA σ]
        refine congrArg _ (funext fun s => ?_)
        exact pmf_bind_map_comm unifA χ' _
      rw [hcomm, pmf_bind_toReal]
    have hunif :
        (((unifInstanceDist unifA).bind (fun x => PMF.pure (D x))) true).toReal =
        ∑ se : (Fin n → R) × (Fin m → R), (prodPMF σ χ' se).toReal *
          (((unifInstanceDist unifA).map D) true).toReal := by
      rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
      rfl
    rw [hreal, hunif, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun se _ => by unfold noisyGap; ring
  have habsProd : ∀ se : (Fin n → R) × (Fin m → R),
      prodPMF σ χ' se ≠ 0 → prodPMF unifS χ se ≠ 0 := by
    intro ⟨s, e⟩ hne
    simp only [prodPMF_apply, mul_ne_zero_iff] at hne ⊢
    exact ⟨unifPMF_ne_zero _ s, habs e hne.2⟩
  have hcs := renyi2_cauchy_schwarz (prodPMF σ χ') (prodPMF unifS χ) habsProd
    (fun se => noisyGap D se.1 se.2)
  rw [renyi2_prod] at hcs
  have hlem := two_call_rank_one_update_pmf R n m unifS χ D
  have hsumProd :
      (∑ se : (Fin n → R) × (Fin m → R), (prodPMF unifS χ se).toReal * (noisyGap D se.1 se.2) ^ 2) =
      ∑ s : Fin n → R, ∑ e : Fin m → R, (unifS s).toReal * (χ e).toReal * (noisyGap D s e) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun e _ => ?_
    simp only [prodPMF_apply, ENNReal.toReal_mul]
  have hsq :
      (noisyAdvRand unifA σ χ' (fun x => PMF.pure (D x))) ^ 2 ≤
        2 * renyi2 χ' χ * renyi2 σ unifS *
          plainAdvRand R n (m + 2) (extendZeroPMF m 2 χ) (twoCallRankOneRed D) := by
    rw [hadvEq, sq_abs]
    have h2lem :
        ∑ s : Fin n → R, ∑ e : Fin m → R, (unifS s).toReal * (χ e).toReal * (noisyGap D s e) ^ 2 ≤
        2 * plainAdvRand R n (m + 2) (extendZeroPMF m 2 χ) (twoCallRankOneRed D) := by
      unfold plainAdvRand
      linarith
    calc
      (∑ se : (Fin n → R) × (Fin m → R), (prodPMF σ χ' se).toReal * noisyGap D se.1 se.2) ^ 2
        ≤ (renyi2 σ unifS * renyi2 χ' χ) *
            (∑ se : (Fin n → R) × (Fin m → R), (prodPMF unifS χ se).toReal * (noisyGap D se.1 se.2) ^ 2) := hcs
      _ = (renyi2 σ unifS * renyi2 χ' χ) *
            (∑ s : Fin n → R, ∑ e : Fin m → R, (unifS s).toReal * (χ e).toReal * (noisyGap D s e) ^ 2) := by
          rw [hsumProd]
      _ ≤ (renyi2 σ unifS * renyi2 χ' χ) *
            (2 * plainAdvRand R n (m + 2) (extendZeroPMF m 2 χ) (twoCallRankOneRed D)) :=
          mul_le_mul_of_nonneg_left h2lem (mul_nonneg (renyi2_nonneg _ _) (renyi2_nonneg _ _))
      _ = 2 * renyi2 χ' χ * renyi2 σ unifS *
            plainAdvRand R n (m + 2) (extendZeroPMF m 2 χ) (twoCallRankOneRed D) := by ring
  exact Real.le_sqrt_of_sq_le hsq

/-! ### 7. Probabilistic Error Cancellation `CheapSampler` (`000063` Theorem 6.5) -/

/-- Term weight in the signed shift decomposition `ψ' = μ * ψ + r` (`000063` Thm 6.5):
`.inl t` has weight `μ t` (shift `ψ` by `t`); `.inr x` has weight `r x` (point mass at `x`). -/
def cheapTermWeight {R : Type*} [CommRing R] [Fintype R]
    (ψ ψ' : PMF R) (μ : R → ℝ) : R ⊕ R → ℝ
  | .inl t => μ t
  | .inr x => (ψ' x).toReal - ∑ t : R, μ t * (ψ (x - t)).toReal

/-- Total `L¹` norm `ℓ = ∑_t |μ(t)| + ∑_x |r(x)|` of the signed shift decomposition. -/
def cheapL1Norm {R : Type*} [CommRing R] [Fintype R]
    (ψ ψ' : PMF R) (μ : R → ℝ) : ℝ :=
  ∑ a : R ⊕ R, |cheapTermWeight ψ ψ' μ a|

/-- Elementary lower bound `1 ≤ ℓ` for any signed shift decomposition of a probability distribution `ψ'`. -/
theorem one_le_cheapL1Norm {R : Type*} [CommRing R] [Fintype R]
    (ψ ψ' : PMF R) (μ : R → ℝ) :
    1 ≤ cheapL1Norm ψ ψ' μ := by
  have hrecon : ∀ x : R,
      (ψ' x).toReal = (∑ t : R, μ t * (ψ (x - t)).toReal) +
        cheapTermWeight ψ ψ' μ (.inr x) := by
    intro x; simp [cheapTermWeight]
  have h1 : (1 : ℝ) = ∑ x : R, (ψ' x).toReal := (pmf_sum_toReal_eq_one ψ').symm
  rw [h1]
  calc
    ∑ x : R, (ψ' x).toReal
      = (∑ x : R, ∑ t : R, μ t * (ψ (x - t)).toReal) +
        ∑ x : R, cheapTermWeight ψ ψ' μ (.inr x) := by
        simp_rw [hrecon, Finset.sum_add_distrib]
    _ = (∑ t : R, μ t) + ∑ x : R, cheapTermWeight ψ ψ' μ (.inr x) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.mul_sum]
        have hsh : (∑ x : R, (ψ (x - t)).toReal) = 1 := by
          have hb := Fintype.sum_bijective (fun x : R => x - t) (Equiv.subRight t).bijective
            (fun x => (ψ (x - t)).toReal) (fun y => (ψ y).toReal) (fun _ => rfl)
          rw [hb, pmf_sum_toReal_eq_one]
        rw [hsh, mul_one]
    _ ≤ (∑ t : R, |μ t|) + ∑ x : R, |cheapTermWeight ψ ψ' μ (.inr x)| :=
        add_le_add (Finset.sum_le_sum fun t _ => le_abs_self _)
          (Finset.sum_le_sum fun x _ => le_abs_self _)
    _ = cheapL1Norm ψ ψ' μ := by
        unfold cheapL1Norm
        rw [Fintype.sum_sum_type]
        rfl

/-- Sampling distribution `q(a) = |w(a)| / ℓ` over signed-decomposition terms `a : R ⊕ R`. -/
def cheapTermPMF {R : Type*} [CommRing R] [Fintype R]
    (ψ ψ' : PMF R) (μ : R → ℝ) : PMF (R ⊕ R) :=
  let ℓ := cheapL1Norm ψ ψ' μ
  PMF.ofFintype (fun a => ENNReal.ofReal (|cheapTermWeight ψ ψ' μ a| / ℓ)) <| by
    have hℓpos : 0 < ℓ := lt_of_lt_of_le zero_lt_one (one_le_cheapL1Norm ψ ψ' μ)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => div_nonneg (abs_nonneg _) hℓpos.le)]
    rw [← Finset.sum_div, show ∑ a : R ⊕ R, |cheapTermWeight ψ ψ' μ a| = ℓ from rfl,
      div_self hℓpos.ne', ENNReal.ofReal_one]

/-- Number of point-mass (`Sum.inr`) choices drawn across `m` samples. -/
def cheapRightCount {R : Type*} {m : ℕ} (choices : Fin m → R ⊕ R) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => (choices i).isRight)).card

/-- Number of strictly earlier point-mass choices before index `i` (used to assign distinct
error-free samples `m, m + 1, ..., m + J - 1`). -/
def cheapRightRank {R : Type*} {m : ℕ} (choices : Fin m → R ⊕ R) (i : Fin m) : ℕ :=
  (Finset.univ.filter (fun i' : Fin m => i' < i ∧ (choices i').isRight)).card

theorem cheapRightRank_lt {R : Type*} {m J : ℕ} (choices : Fin m → R ⊕ R)
    (hZ : cheapRightCount choices ≤ J) {i : Fin m} (hi : (choices i).isRight) :
    cheapRightRank choices i < J := by
  have hsub : Finset.univ.filter (fun i' : Fin m => i' < i ∧ (choices i').isRight) ⊂
      Finset.univ.filter (fun i' : Fin m => (choices i').isRight) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    · intro heq
      have hmem : i ∈ Finset.univ.filter (fun i' : Fin m => (choices i').isRight) := by
        simp [hi]
      rw [← heq] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact lt_irrefl i hmem.1
  exact lt_of_lt_of_le (Finset.card_lt_card hsub) hZ

/-- Injective row assignment `Fin m → Fin (m + J)` when `cheapRightCount choices ≤ J`:
`.inl` keeps row `i < m`; `.inr` takes the `(cheapRightRank choices i)`-th error-free row `≥ m`. -/
def cheapRowIdx {R : Type*} {m J : ℕ} (choices : Fin m → R ⊕ R)
    (hZ : cheapRightCount choices ≤ J) (i : Fin m) : Fin (m + J) :=
  match h : choices i with
  | .inl _ => Fin.castAdd J i
  | .inr _ => Fin.natAdd m ⟨cheapRightRank choices i, cheapRightRank_lt choices hZ (by simp [h])⟩

private theorem cheapRowIdx_injective {R : Type*} {m J : ℕ} (choices : Fin m → R ⊕ R)
    (hZ : cheapRightCount choices ≤ J) :
    Function.Injective (cheapRowIdx choices hZ) := by
  intro i₁ i₂ hEq
  unfold cheapRowIdx at hEq
  split at hEq <;> split at hEq
  · next h₁ _ h₂ =>
    exact Fin.castAdd_injective m J hEq
  · next h₁ _ h₂ =>
    have hlt := (Fin.castAdd J i₁).isLt
    have hval := congrArg Fin.val hEq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  · next h₁ _ h₂ =>
    have hval := congrArg Fin.val hEq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  · next x₁ h₁ x₂ h₂ =>
    have hrank : cheapRightRank choices i₁ = cheapRightRank choices i₂ := by
      have hval := congrArg Fin.val hEq
      simp only [Fin.val_natAdd] at hval
      omega
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exfalso
      have hsub : Finset.univ.filter (fun i' : Fin m => i' < i₁ ∧ (choices i').isRight) ⊂
          Finset.univ.filter (fun i' : Fin m => i' < i₂ ∧ (choices i').isRight) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨lt_trans hx.1 hlt, hx.2⟩
        · intro heq
          have hmem : i₁ ∈ Finset.univ.filter (fun i' : Fin m => i' < i₂ ∧ (choices i').isRight) := by
            simp [hlt, h₁]
          rw [← heq] at hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact lt_irrefl i₁ hmem.1
      exact ne_of_lt (Finset.card_lt_card hsub) hrank
    · rfl
    · exfalso
      have hsub : Finset.univ.filter (fun i' : Fin m => i' < i₂ ∧ (choices i').isRight) ⊂
          Finset.univ.filter (fun i' : Fin m => i' < i₁ ∧ (choices i').isRight) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨lt_trans hx.1 hgt, hx.2⟩
        · intro heq
          have hmem : i₂ ∈ Finset.univ.filter (fun i' : Fin m => i' < i₁ ∧ (choices i').isRight) := by
            simp [hgt, h₂]
          rw [← heq] at hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact lt_irrefl i₂ hmem.1
      exact ne_of_gt (Finset.card_lt_card hsub) hrank

/-- Parity bit of negative-weight terms drawn across `choices : Fin m → R ⊕ R`. -/
def cheapFlipSign {R : Type*} [CommRing R] [Fintype R] {m : ℕ}
    (ψ ψ' : PMF R) (μ : R → ℝ) (choices : Fin m → R ⊕ R) : Bool :=
  have : DecidablePred (fun i : Fin m => cheapTermWeight ψ ψ' μ (choices i) < 0) :=
    Classical.decPred _
  decide ((Finset.univ.filter (fun i : Fin m => cheapTermWeight ψ ψ' μ (choices i) < 0)).card % 2 = 1)

private theorem prod_sign_eq_flipSign {R : Type*} [CommRing R] [Fintype R] {m : ℕ}
    (ψ ψ' : PMF R) (μ : R → ℝ) (choices : Fin m → R ⊕ R) :
    (∏ i : Fin m, if cheapTermWeight ψ ψ' μ (choices i) < 0 then (-1 : ℝ) else 1) =
      if cheapFlipSign ψ ψ' μ choices then -1 else 1 := by
  classical
  set S := Finset.univ.filter (fun i : Fin m => cheapTermWeight ψ ψ' μ (choices i) < 0)
  have hprod : (∏ i : Fin m, if cheapTermWeight ψ ψ' μ (choices i) < 0 then (-1 : ℝ) else 1) =
      (-1 : ℝ) ^ S.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin m => cheapTermWeight ψ ψ' μ (choices i) < 0)]
    have h1 : (∏ i ∈ S, if cheapTermWeight ψ ψ' μ (choices i) < 0 then (-1 : ℝ) else 1) =
        (-1 : ℝ) ^ S.card := by
      have : ∀ i ∈ S, (if cheapTermWeight ψ ψ' μ (choices i) < 0 then (-1 : ℝ) else 1) = -1 := by
        intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ite_eq_left hi
      rw [Finset.prod_congr rfl this, Finset.prod_const]
    have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ cheapTermWeight ψ ψ' μ (choices i) < 0),
        if cheapTermWeight ψ ψ' μ (choices i) < 0 then (-1 : ℝ) else 1) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ite_eq_right hi
    rw [h1, h2, mul_one]
  rw [hprod]
  have hflip : cheapFlipSign ψ ψ' μ choices = decide (S.card % 2 = 1) := by
    unfold cheapFlipSign
    congr 2
  rw [hflip]
  rcases Nat.mod_two_eq_zero_or_one S.card with h0 | h1
  · have hfalse : decide (S.card % 2 = 1) = false := decide_eq_false (by omega)
    rw [hfalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (Even.neg_one_pow (Nat.even_iff.mpr h0))
  · have htrue : decide (S.card % 2 = 1) = true := decide_eq_true h1
    rw [htrue]
    simp only [↓reduceIte]
    exact (Odd.neg_one_pow (Nat.odd_iff.mpr h1))

/-- Shift value attached to choice `a : R ⊕ R` (`t` for `.inl t`, `x` for `.inr x`). -/
def cheapChoiceShift {R : Type*} : R ⊕ R → R
  | .inl t => t
  | .inr x => x

/-- Single-call answer-reversing oracle reduction for `000063` Theorem 6.5 (`CheapSampler`):
given an instance `(A_full, b_full)` of `Plain_R(n, m + J, (ψ^m)^{+J})`, draws `m` signed terms
independently from `cheapTermPMF`; rejects (`false`) if more than `J` point masses are drawn;
otherwise shifts/replaces rows and flips `D`'s answer according to `cheapFlipSign`. -/
def cheapSamplerRed {R : Type*} [CommRing R] [Fintype R] {n m J : ℕ}
    (ψ ψ' : PMF R) (μ : R → ℝ)
    (D : Matrix (Fin m) (Fin n) R × (Fin m → R) → Bool) :
    Matrix (Fin (m + J)) (Fin n) R × (Fin (m + J) → R) → PMF Bool :=
  fun (A_full, b_full) =>
    (prodVecPMF m (cheapTermPMF ψ ψ' μ)).map fun choices =>
      if hZ : cheapRightCount choices ≤ J then
        let idx := cheapRowIdx choices hZ
        let A' : Matrix (Fin m) (Fin n) R := fun i => A_full (idx i)
        let b' : Fin m → R := fun i => b_full (idx i) + cheapChoiceShift (choices i)
        xor (cheapFlipSign ψ ψ' μ choices) (D (A', b'))
      else
        false

/-- **Probabilistic Error Cancellation `CheapSampler` (`000063` Theorem 6.5)**:
For ANY finite commutative ring `R`, source/target error distributions `ψ, ψ' : PMF R`,
signed shift weights `μ : R → ℝ` with remainder `r(x) = ψ'(x) - ∑_t μ(t) ψ(x - t)` satisfying
`∑_x |r(x)| ≤ β`, `∑_t |μ(t)| + β ≤ L`, and Chernoff parameter `θ ≥ 1`, the single-call
answer-reversing reduction `cheapSamplerRed` over `Plain_R(n, m + J, (ψ^m)^{+J})` satisfies:
  `plainAdv R n m (prodVecPMF m ψ') D ≤ L^m · plainAdvRand R n (m + J) (ψ^m)^{+J} (W^D) + (L + β(θ - 1))^m / θ^{J + 1}`!
(Composing with `000063` Lemma 6.2(b) adds `2 J ν^{n - J + 1}` inside `L^m (...)`.) -/
theorem cheap_sampler_signed_decomp_pmf (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (n m J : ℕ) (ψ ψ' : PMF R) (μ : R → ℝ) (β L θ : ℝ)
    (hβ : ∑ x : R, |(ψ' x).toReal - ∑ t : R, μ t * (ψ (x - t)).toReal| ≤ β)
    (hL : (∑ t : R, |μ t|) + β ≤ L)
    (hθ : 1 ≤ θ)
    (D : Matrix (Fin m) (Fin n) R × (Fin m → R) → Bool) :
    plainAdv R n m (prodVecPMF m ψ') D ≤
      L ^ m * plainAdvRand R n (m + J) (extendZeroPMF m J (prodVecPMF m ψ))
        (cheapSamplerRed ψ ψ' μ D) +
      (L + β * (θ - 1)) ^ m / θ ^ (J + 1) := by
  classical
  let ℓ := cheapL1Norm ψ ψ' μ
  have hℓge1 : 1 ≤ ℓ := one_le_cheapL1Norm ψ ψ' μ
  have hℓpos : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓge1
  have hβrem : ∑ x : R, |cheapTermWeight ψ ψ' μ (.inr x)| ≤ β := hβ
  have hℓleL : ℓ ≤ L := by
    have hsum : ℓ = (∑ t : R, |μ t|) + ∑ x : R, |cheapTermWeight ψ ψ' μ (.inr x)| := by
      unfold ℓ cheapL1Norm; rw [Fintype.sum_sum_type]; rfl
    linarith
  have hLpos : 0 < L := lt_of_lt_of_le hℓpos hℓleL
  let qTerm := cheapTermPMF ψ ψ' μ
  let qVec := prodVecPMF m qTerm
  let termErr : R ⊕ R → PMF R
    | .inl t => ψ.map (fun x => x + t)
    | .inr x => PMF.pure x
  let sgn (a : R ⊕ R) : ℝ := if cheapTermWeight ψ ψ' μ a < 0 then -1 else 1
  -- Per-vector `e` gap: `gapVec e = Pr_{A, s}[D(A, As+e)=true] - Pr_{A, b}[D(A, b)=true]`.
  let gapVec (e : Fin m → R) : ℝ :=
    (((unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A =>
        (unifPMF (Fin n → R)).map fun s => D (A, A *ᵥ s + e)) true).toReal -
    (((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) R))).map D) true).toReal
  -- Per-choice expected gap `F(choices) = 𝔼_{e ← ∏ termErr(choices i)}[gapVec e]`.
  let F (choices : Fin m → R ⊕ R) : ℝ :=
    ∑ e : Fin m → R, (piPMF (fun i => termErr (choices i)) e).toReal * gapVec e
  -- 1. Key single-coordinate identity: `(ψ' x).toReal = ∑ a, ℓ * (qTerm a).toReal * sgn a * (termErr a x).toReal`.
  have hcoord : ∀ x : R,
      (ψ' x).toReal =
        ∑ a : R ⊕ R, ℓ * (qTerm a).toReal * sgn a * (termErr a x).toReal := by
    intro x
    have hqReal : ∀ a : R ⊕ R, ℓ * (qTerm a).toReal * sgn a = cheapTermWeight ψ ψ' μ a := by
      intro a
      have hqt : (qTerm a).toReal = |cheapTermWeight ψ ψ' μ a| / ℓ := by
        simp only [qTerm, cheapTermPMF, PMF.ofFintype_apply]
        exact ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hℓpos.le)
      rw [hqt, mul_div_cancel₀ _ hℓpos.ne']
      dsimp only [sgn]
      by_cases hneg : cheapTermWeight ψ ψ' μ a < 0
      · rw [ite_eq_left hneg, abs_of_neg hneg]; ring
      · rw [ite_eq_right hneg, abs_of_nonneg (not_lt.mp hneg)]; ring
    simp_rw [hqReal]
    rw [Fintype.sum_sum_type]
    have hleft : (∑ t : R, cheapTermWeight ψ ψ' μ (.inl t) * (termErr (.inl t) x).toReal) =
        ∑ t : R, μ t * (ψ (x - t)).toReal := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hmap : (termErr (.inl t) x).toReal = (ψ (x - t)).toReal := by
        simp only [termErr, PMF.map_apply, tsum_fintype]
        rw [Finset.sum_eq_single (x - t)]
        · simp
        · intro y _ hy
          have hne : x ≠ y + t := fun heq => hy (by rw [heq]; abel)
          simp [hne]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      rw [hmap]; rfl
    have hright : (∑ y : R, cheapTermWeight ψ ψ' μ (.inr y) * (termErr (.inr y) x).toReal) =
        cheapTermWeight ψ ψ' μ (.inr x) := by
      rw [Finset.sum_eq_single x]
      · simp [termErr]
      · intro y _ hy; simp [termErr, hy.symm]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [hleft, hright]
    simp [cheapTermWeight]
  -- 2. Multilinear expansion of `plainAdv R n m (prodVecPMF m ψ') D`!
  have htargetAdv :
      plainAdv R n m (prodVecPMF m ψ') D =
      ℓ ^ m * |∑ choices : Fin m → R ⊕ R, (qVec choices).toReal * (∏ i : Fin m, sgn (choices i)) * F choices| := by
    have hAdvGap :
        plainAdv R n m (prodVecPMF m ψ') D =
        |∑ e : Fin m → R, ((prodVecPMF m ψ') e).toReal * gapVec e| := by
      unfold plainAdv plainAdvRand noisyAdvRand noisyDist
      have hr :
          (((unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A =>
            (unifPMF (Fin n → R)).bind fun s =>
              (prodVecPMF m ψ').map fun e => (A, A *ᵥ s + e)).bind
            (fun x => PMF.pure (D x)) true).toReal =
          ∑ e : Fin m → R, ((prodVecPMF m ψ') e).toReal *
            (((unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A =>
              (unifPMF (Fin n → R)).map fun s => D (A, A *ᵥ s + e)) true).toReal := by
        have hcomm :
            ((unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A =>
              (unifPMF (Fin n → R)).bind fun s =>
                (prodVecPMF m ψ').map fun e => (A, A *ᵥ s + e)).bind
              (fun x => PMF.pure (D x)) =
            ((prodVecPMF m ψ').bind fun e =>
              (unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A =>
                (unifPMF (Fin n → R)).map fun s => D (A, A *ᵥ s + e)) := by
          simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
          have h1 : ∀ A, ((unifPMF (Fin n → R)).bind fun s =>
              (prodVecPMF m ψ').bind fun e => PMF.pure (D (A, A *ᵥ s + e))) =
              ((prodVecPMF m ψ').bind fun e =>
                (unifPMF (Fin n → R)).map fun s => D (A, A *ᵥ s + e)) := by
            intro A
            rw [PMF.bind_comm (unifPMF (Fin n → R)) (prodVecPMF m ψ')]
            rfl
          refine (congrArg _ (funext h1)).trans ?_
          exact PMF.bind_comm (unifPMF (Matrix (Fin m) (Fin n) R)) (prodVecPMF m ψ') _
        rw [hcomm, pmf_bind_toReal]
      have hu :
          (((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) R))).bind
            (fun x => PMF.pure (D x))) true).toReal =
          ∑ e : Fin m → R, ((prodVecPMF m ψ') e).toReal *
            (((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) R))).map D) true).toReal := by
        rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]; rfl
      rw [hr, hu, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun e _ => by unfold gapVec; ring
    have hexpand : ∀ e : Fin m → R,
        ((prodVecPMF m ψ') e).toReal =
        ℓ ^ m * ∑ choices : Fin m → R ⊕ R,
          (qVec choices).toReal * (∏ i : Fin m, sgn (choices i)) *
            (piPMF (fun i => termErr (choices i)) e).toReal := by
      intro e
      rw [prodVecPMF_apply, ENNReal.toReal_prod]
      simp_rw [hcoord]
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun choices _ => ?_
      rw [prodVecPMF_apply, piPMF_apply, ENNReal.toReal_prod, ENNReal.toReal_prod]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hAdvGap]
    have hsum :
        (∑ e : Fin m → R, ((prodVecPMF m ψ') e).toReal * gapVec e) =
        ℓ ^ m * ∑ choices : Fin m → R ⊕ R,
          (qVec choices).toReal * (∏ i : Fin m, sgn (choices i)) * F choices := by
      simp_rw [hexpand]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun choices _ => ?_
      dsimp only [F]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hsum, abs_mul, abs_of_nonneg (pow_nonneg hℓpos.le m)]
  -- 3. Analyze the reduction `cheapSamplerRed`: for every `choices` with `cheapRightCount choices ≤ J`,
  --    selecting injective rows `idx` maps uniform `(A_full, b_full)` to uniform `(A', b')` and
  --    real `(A_full, A_full *ᵥ s + (e, 0))` to real `(A', A' *ᵥ s + e')` with `e' ← ∏ termErr(choices i)`!
  have hredAdv :
      plainAdvRand R n (m + J) (extendZeroPMF m J (prodVecPMF m ψ)) (cheapSamplerRed ψ ψ' μ D) =
      |∑ choices : Fin m → R ⊕ R,
        if cheapRightCount choices ≤ J then
          (qVec choices).toReal * (∏ i : Fin m, sgn (choices i)) * F choices
        else 0| := by
    -- Helper: for any injective `idx : Fin m → Fin (m + J)`, row-restriction pushes `unifPMF` to `unifPMF`!
    have hrowMat : ∀ idx : Fin m → Fin (m + J), Function.Injective idx →
        (unifPMF (Matrix (Fin (m + J)) (Fin n) R)).map (fun A_full i => A_full (idx i)) =
          unifPMF (Matrix (Fin m) (Fin n) R) := by
      intro idx hinj
      let φ : Matrix (Fin (m + J)) (Fin n) R →+ Matrix (Fin m) (Fin n) R :=
        { toFun := fun A_full i => A_full (idx i)
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have hsurj : Function.Surjective φ := by
        intro A
        refine ⟨fun r j => if h : ∃ i : Fin m, idx i = r then A (Classical.choose h) j else 0, ?_⟩
        ext i j
        have hex : ∃ i' : Fin m, idx i' = idx i := ⟨i, rfl⟩
        change (if h : ∃ i' : Fin m, idx i' = idx i then A (Classical.choose h) j else 0) = A i j
        rw [dite_eq_left hex, hinj (Classical.choose_spec hex)]
      exact unifPMF_map_surjective_addMonoidHom φ hsurj
    have hrowVec : ∀ idx : Fin m → Fin (m + J), Function.Injective idx →
        (unifPMF (Fin (m + J) → R)).map (fun b_full i => b_full (idx i)) =
          unifPMF (Fin m → R) := by
      intro idx hinj
      let φ : (Fin (m + J) → R) →+ (Fin m → R) :=
        { toFun := fun b_full i => b_full (idx i)
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have hsurj : Function.Surjective φ := by
        intro b
        refine ⟨fun r => if h : ∃ i : Fin m, idx i = r then b (Classical.choose h) else 0, ?_⟩
        ext i
        have hex : ∃ i' : Fin m, idx i' = idx i := ⟨i, rfl⟩
        change (if h : ∃ i' : Fin m, idx i' = idx i then b (Classical.choose h) else 0) = b i
        rw [dite_eq_left hex, hinj (Classical.choose_spec hex)]
      exact unifPMF_map_surjective_addMonoidHom φ hsurj
    -- Helper: for any `choices` with `hZ`, the error induced by `(e, 0) ↦ (e_full (idx i) + shift i)` is `piPMF (termErr ∘ choices)`!
    have herrDist : ∀ (choices : Fin m → R ⊕ R) (hZ : cheapRightCount choices ≤ J),
        (prodVecPMF m ψ).map
          (fun e i => Fin.append e (fun _ : Fin J => (0 : R)) (cheapRowIdx choices hZ i) +
            cheapChoiceShift (choices i)) =
        piPMF (fun i => termErr (choices i)) := by
      intro choices hZ
      ext v
      rw [PMF.map_apply, tsum_fintype, piPMF_apply]
      have hcoordTerm : ∀ (e : Fin m → R) (i : Fin m),
          Fin.append e (fun _ : Fin J => (0 : R)) (cheapRowIdx choices hZ i) +
            cheapChoiceShift (choices i) =
          match choices i with
          | .inl t => e i + t
          | .inr x => x := by
        intro e i
        unfold cheapRowIdx
        split
        · next t ht => simp only [ht, cheapChoiceShift, Fin.append_left]
        · next x hx => simp only [hx, cheapChoiceShift, Fin.append_right, zero_add]
      have hrhs :
          (∏ i : Fin m, termErr (choices i) (v i)) =
          ∏ i : Fin m, ∑ a : R,
            (if v i = (match choices i with | .inl t => a + t | .inr x => x) then ψ a else 0) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        cases hci : choices i with
        | inl t =>
          simp only [termErr, PMF.map_apply, tsum_fintype]
          refine Finset.sum_congr rfl fun a _ => by
            by_cases h : v i = a + t <;> simp [h]
        | inr x =>
          simp only [termErr, PMF.pure_apply]
          by_cases hvx : v i = x
          · simp [hvx, pmf_sum_eq_one]
          · simp [hvx]
      rw [hrhs, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have heqFn : (v = fun i => Fin.append e (fun _ : Fin J => (0 : R)) (cheapRowIdx choices hZ i) +
          cheapChoiceShift (choices i)) ↔
          ∀ i : Fin m, v i = match choices i with | .inl t => e i + t | .inr x => x := by
        constructor
        · intro h i; rw [← hcoordTerm e i]; exact congrFun h i
        · intro h; funext i; rw [hcoordTerm e i]; exact h i
      by_cases h : ∀ i : Fin m, v i = match choices i with | .inl t => e i + t | .inr x => x
      · have h' : v = fun i => Fin.append e (fun _ : Fin J => (0 : R)) (cheapRowIdx choices hZ i) +
            cheapChoiceShift (choices i) := heqFn.mpr h
        rw [ite_eq_left h', prodVecPMF_apply]
        refine Finset.prod_congr rfl fun i _ => by rw [ite_eq_left (h i)]
      · have h' : ¬ (v = fun i => Fin.append e (fun _ : Fin J => (0 : R)) (cheapRowIdx choices hZ i) +
            cheapChoiceShift (choices i)) := fun heq => h (heqFn.mp heq)
        rw [ite_eq_right h']
        push Not at h
        rcases h with ⟨i₀, hi₀⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
    -- Commute `choices` to the outside on BOTH real and random sides!
    unfold plainAdvRand noisyAdvRand cheapSamplerRed
    have hreal :
        ((noisyDist (unifPMF (Matrix (Fin (m + J)) (Fin n) R)) (unifPMF (Fin n → R))
          (extendZeroPMF m J (prodVecPMF m ψ))).bind
          (fun (A_full, b_full) => qVec.map fun choices =>
            if hZ : cheapRightCount choices ≤ J then
              xor (cheapFlipSign ψ ψ' μ choices)
                (D (fun i => A_full (cheapRowIdx choices hZ i),
                    fun i => b_full (cheapRowIdx choices hZ i) + cheapChoiceShift (choices i)))
            else false) true).toReal =
        ∑ choices : Fin m → R ⊕ R, (qVec choices).toReal *
          if hZ : cheapRightCount choices ≤ J then
            ((((unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A' =>
              (unifPMF (Fin n → R)).bind fun s =>
                (piPMF (fun i => termErr (choices i))).map fun e' => D (A', A' *ᵥ s + e')).map
              (fun bit => xor (cheapFlipSign ψ ψ' μ choices) bit)) true).toReal
          else 0 := by
      have hcomm :
          ((noisyDist (unifPMF (Matrix (Fin (m + J)) (Fin n) R)) (unifPMF (Fin n → R))
            (extendZeroPMF m J (prodVecPMF m ψ))).bind
            (fun (A_full, b_full) => qVec.map fun choices =>
              if hZ : cheapRightCount choices ≤ J then
                xor (cheapFlipSign ψ ψ' μ choices)
                  (D (fun i => A_full (cheapRowIdx choices hZ i),
                      fun i => b_full (cheapRowIdx choices hZ i) + cheapChoiceShift (choices i)))
              else false)) =
          qVec.bind fun choices =>
            if hZ : cheapRightCount choices ≤ J then
              ((unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A' =>
                (unifPMF (Fin n → R)).bind fun s =>
                  (piPMF (fun i => termErr (choices i))).map fun e' => D (A', A' *ᵥ s + e')).map
                (fun bit => xor (cheapFlipSign ψ ψ' μ choices) bit)
            else PMF.pure false := by
        rw [pmf_bind_map_comm]
        refine congrArg _ (funext fun choices => ?_)
        by_cases hZ : cheapRightCount choices ≤ J
        · simp only [dite_eq_left hZ]
          unfold noisyDist extendZeroPMF
          simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
          let fMat : Matrix (Fin (m + J)) (Fin n) R → Matrix (Fin m) (Fin n) R :=
            fun A_full i => A_full (cheapRowIdx choices hZ i)
          have hrm : (unifPMF (Matrix (Fin (m + J)) (Fin n) R)).map fMat =
              unifPMF (Matrix (Fin m) (Fin n) R) :=
            hrowMat (cheapRowIdx choices hZ) (cheapRowIdx_injective choices hZ)
          rw [← hrm, PMF.bind_map]
          refine congrArg _ (funext fun A_full => ?_)
          refine congrArg _ (funext fun s => ?_)
          rw [← herrDist choices hZ, PMF.map_comp]
          congr 1; funext e
          dsimp only [Function.comp_def, fMat]
          congr 2; congr 1
          funext i
          simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
          ring
        · simp only [dite_eq_right hZ]
          exact PMF.map_const _ false
      rw [hcomm, pmf_bind_toReal]
      refine Finset.sum_congr rfl fun choices _ => ?_
      by_cases hZ : cheapRightCount choices ≤ J
      · simp [dite_eq_left hZ]
      · simp [dite_eq_right hZ]
    have hunif :
        ((unifInstanceDist (unifPMF (Matrix (Fin (m + J)) (Fin n) R))).bind
          (fun (A_full, b_full) => qVec.map fun choices =>
            if hZ : cheapRightCount choices ≤ J then
              xor (cheapFlipSign ψ ψ' μ choices)
                (D (fun i => A_full (cheapRowIdx choices hZ i),
                    fun i => b_full (cheapRowIdx choices hZ i) + cheapChoiceShift (choices i)))
            else false) true).toReal =
        ∑ choices : Fin m → R ⊕ R, (qVec choices).toReal *
          if cheapRightCount choices ≤ J then
            (((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) R))).map D).map
              (fun bit => xor (cheapFlipSign ψ ψ' μ choices) bit) true).toReal
          else 0 := by
      have hcomm :
          ((unifInstanceDist (unifPMF (Matrix (Fin (m + J)) (Fin n) R))).bind
            (fun (A_full, b_full) => qVec.map fun choices =>
              if hZ : cheapRightCount choices ≤ J then
                xor (cheapFlipSign ψ ψ' μ choices)
                  (D (fun i => A_full (cheapRowIdx choices hZ i),
                      fun i => b_full (cheapRowIdx choices hZ i) + cheapChoiceShift (choices i)))
              else false)) =
          qVec.bind fun choices =>
            if cheapRightCount choices ≤ J then
              ((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) R))).map D).map
                (fun bit => xor (cheapFlipSign ψ ψ' μ choices) bit)
            else PMF.pure false := by
        rw [pmf_bind_map_comm]
        refine congrArg _ (funext fun choices => ?_)
        by_cases hZ : cheapRightCount choices ≤ J
        · simp only [dite_eq_left hZ, ite_eq_left hZ]
          unfold unifInstanceDist
          simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
          let fMat : Matrix (Fin (m + J)) (Fin n) R → Matrix (Fin m) (Fin n) R :=
            fun A_full i => A_full (cheapRowIdx choices hZ i)
          have hrm : (unifPMF (Matrix (Fin (m + J)) (Fin n) R)).map fMat =
              unifPMF (Matrix (Fin m) (Fin n) R) :=
            hrowMat (cheapRowIdx choices hZ) (cheapRowIdx_injective choices hZ)
          rw [← hrm, PMF.bind_map]
          refine congrArg _ (funext fun A_full => ?_)
          have hbsh :
              ((unifPMF (Fin (m + J) → R)).map
                (fun b_full i => b_full (cheapRowIdx choices hZ i) + cheapChoiceShift (choices i))) =
              unifPMF (Fin m → R) := by
            have h1 : (fun (b_full : Fin (m + J) → R) (i : Fin m) =>
                  b_full (cheapRowIdx choices hZ i) + cheapChoiceShift (choices i)) =
                (fun b' : Fin m → R => b' + fun i => cheapChoiceShift (choices i)) ∘
                  (fun (b_full : Fin (m + J) → R) (i : Fin m) => b_full (cheapRowIdx choices hZ i)) := rfl
            rw [h1, ← PMF.map_comp, hrowVec (cheapRowIdx choices hZ) (cheapRowIdx_injective choices hZ),
              unifPMF_map_add_right]
          rw [Function.comp_apply, ← hbsh, PMF.map_comp]
          rfl
        · simp only [dite_eq_right hZ, ite_eq_right hZ]
          exact PMF.map_const _ false
      rw [hcomm, pmf_bind_toReal]
      refine Finset.sum_congr rfl fun choices _ => ?_
      by_cases hZ : cheapRightCount choices ≤ J
      · simp [hZ]
      · simp [hZ]
    rw [hreal, hunif, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun choices _ => ?_
    by_cases hZ : cheapRightCount choices ≤ J
    · simp only [dite_eq_left hZ, ite_eq_left hZ, ← mul_sub]
      -- Show the signed difference equals `(∏ i, sgn (choices i)) * F choices`!
      have hF :
          ((((unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A' =>
            (unifPMF (Fin n → R)).bind fun s =>
              (piPMF (fun i => termErr (choices i))).map fun e' => D (A', A' *ᵥ s + e')) true).toReal -
           (((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) R))).map D) true).toReal) = F choices := by
        have hcommE :
            ((unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A' =>
              (unifPMF (Fin n → R)).bind fun s =>
                (piPMF (fun i => termErr (choices i))).map fun e' => D (A', A' *ᵥ s + e')) =
            ((piPMF (fun i => termErr (choices i))).bind fun e' =>
              (unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A' =>
                (unifPMF (Fin n → R)).map fun s => D (A', A' *ᵥ s + e')) := by
          have h1 : ∀ A', ((unifPMF (Fin n → R)).bind fun s =>
              (piPMF (fun i => termErr (choices i))).map fun e' => D (A', A' *ᵥ s + e')) =
              ((piPMF (fun i => termErr (choices i))).bind fun e' =>
                (unifPMF (Fin n → R)).map fun s => D (A', A' *ᵥ s + e')) :=
            fun A' => pmf_bind_map_comm (unifPMF (Fin n → R)) (piPMF (fun i => termErr (choices i))) _
          simp_rw [h1]
          exact PMF.bind_comm (unifPMF (Matrix (Fin m) (Fin n) R)) (piPMF (fun i => termErr (choices i))) _
        rw [hcommE, pmf_bind_toReal]
        have huE :
            (((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) R))).map D) true).toReal =
            ∑ e' : Fin m → R, (piPMF (fun i => termErr (choices i)) e').toReal *
              (((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) R))).map D) true).toReal := by
          rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
        rw [huE, ← Finset.sum_sub_distrib]
        dsimp only [F]
        refine Finset.sum_congr rfl fun e' _ => by unfold gapVec; ring
      rw [mul_assoc]
      congr 1
      rw [prod_sign_eq_flipSign ψ ψ' μ choices]
      cases hfl : cheapFlipSign ψ ψ' μ choices
      · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, one_mul]
        rw [pmf_map_id', pmf_map_id', hF]
      · simp only [Bool.true_xor, ↓reduceIte]
        rw [pmf_bool_not_true, pmf_bool_not_true]
        linarith
    · simp [dite_eq_right hZ, ite_eq_right hZ]
  -- 4. Bound the tail `ℓ^m * Pr[Z > J] ≤ (L + β(θ - 1))^m / θ^{J + 1}` via Chernoff / Markov!
  have hchernoff :
      ℓ ^ m * ∑ choices : Fin m → R ⊕ R,
          (if ¬ cheapRightCount choices ≤ J then (qVec choices).toReal else 0) ≤
        (L + β * (θ - 1)) ^ m / θ ^ (J + 1) := by
    have hθpos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
    have hmarkov : ∀ choices : Fin m → R ⊕ R,
        (if ¬ cheapRightCount choices ≤ J then (qVec choices).toReal else 0) ≤
        (qVec choices).toReal * (θ ^ cheapRightCount choices / θ ^ (J + 1)) := by
      intro choices
      by_cases hgt : ¬ cheapRightCount choices ≤ J
      · rw [ite_eq_left hgt]
        have hge : J + 1 ≤ cheapRightCount choices := by omega
        have hpow : θ ^ (J + 1) ≤ θ ^ cheapRightCount choices :=
          pow_le_pow_right₀ hθ hge
        have hge1 : 1 ≤ θ ^ cheapRightCount choices / θ ^ (J + 1) :=
          (one_le_div (pow_pos hθpos _)).mpr hpow
        simpa using mul_le_mul_of_nonneg_left hge1 (pmf_toReal_nonneg qVec choices)
      · rw [ite_eq_right hgt]
        exact mul_nonneg (pmf_toReal_nonneg qVec choices) (div_nonneg (pow_nonneg hθpos.le _) (pow_nonneg hθpos.le _))
    -- Compute `E[θ^Z] = ((∑_t |μ t| + θ ∑_x |r x|) / ℓ)^m`!
    have hmgf :
        (∑ choices : Fin m → R ⊕ R, (qVec choices).toReal * θ ^ cheapRightCount choices) =
        ((ℓ + (∑ x : R, |cheapTermWeight ψ ψ' μ (.inr x)|) * (θ - 1)) / ℓ) ^ m := by
      have hpowZ : ∀ choices : Fin m → R ⊕ R,
          θ ^ cheapRightCount choices = ∏ i : Fin m, if (choices i).isRight then θ else 1 := by
        intro choices
        unfold cheapRightCount
        set S := Finset.univ.filter (fun i : Fin m => (choices i).isRight)
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => (choices i).isRight)]
        have h1 : (∏ i ∈ S, if (choices i).isRight then θ else 1) = θ ^ S.card := by
          have : ∀ i ∈ S, (if (choices i).isRight then θ else 1) = θ := by
            intro i hi
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [hi]
          rw [Finset.prod_congr rfl this, Finset.prod_const]
        have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (choices i).isRight),
            if (choices i).isRight then θ else 1) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [hi]
        rw [h1, h2, mul_one]
      have hprod :
          (∑ choices : Fin m → R ⊕ R, (qVec choices).toReal * θ ^ cheapRightCount choices) =
          (∑ a : R ⊕ R, (qTerm a).toReal * if a.isRight then θ else 1) ^ m := by
        have hterm : ∀ choices : Fin m → R ⊕ R,
            (qVec choices).toReal * θ ^ cheapRightCount choices =
            ∏ i : Fin m, ((qTerm (choices i)).toReal * if (choices i).isRight then θ else 1) := by
          intro choices
          rw [hpowZ choices, prodVecPMF_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
        simp_rw [hterm]
        have hps := (Fintype.prod_sum (fun (_ : Fin m) (a : R ⊕ R) =>
          (qTerm a).toReal * if a.isRight then θ else 1)).symm
        simpa [Finset.prod_const] using hps
      rw [hprod]
      congr 1
      rw [Fintype.sum_sum_type]
      have hqR : ∀ a : R ⊕ R, (qTerm a).toReal = |cheapTermWeight ψ ψ' μ a| / ℓ := by
        intro a
        simp only [qTerm, cheapTermPMF, PMF.ofFintype_apply]
        exact ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hℓpos.le)
      simp_rw [hqR, Sum.isRight_inl, Sum.isRight_inr]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      have hℓsplit : ℓ = (∑ t : R, |cheapTermWeight ψ ψ' μ (.inl t)|) +
          ∑ x : R, |cheapTermWeight ψ ψ' μ (.inr x)| := by
        unfold ℓ cheapL1Norm; rw [Fintype.sum_sum_type]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← Finset.sum_mul, ← add_div]
      congr 1
      rw [hℓsplit]; ring
    calc
      ℓ ^ m * ∑ choices : Fin m → R ⊕ R,
          (if ¬ cheapRightCount choices ≤ J then (qVec choices).toReal else 0)
        ≤ ℓ ^ m * ∑ choices : Fin m → R ⊕ R,
            (qVec choices).toReal * (θ ^ cheapRightCount choices / θ ^ (J + 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hmarkov c) (pow_nonneg hℓpos.le m)
      _ = ℓ ^ m * ((∑ choices : Fin m → R ⊕ R, (qVec choices).toReal * θ ^ cheapRightCount choices) /
            θ ^ (J + 1)) := by
          congr 1
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun c _ => by ring
      _ = (ℓ + (∑ x : R, |cheapTermWeight ψ ψ' μ (.inr x)|) * (θ - 1)) ^ m / θ ^ (J + 1) := by
          rw [hmgf, div_pow]
          field_simp [pow_ne_zero m hℓpos.ne']
      _ ≤ (L + β * (θ - 1)) ^ m / θ ^ (J + 1) := by
          refine div_le_div_of_nonneg_right ?_ (pow_nonneg hθpos.le _)
          refine pow_le_pow_left₀ ?_ ?_ m
          · exact add_nonneg hℓpos.le (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith))
          · have hmul : (∑ x : R, |cheapTermWeight ψ ψ' μ (.inr x)|) * (θ - 1) ≤ β * (θ - 1) :=
              mul_le_mul_of_nonneg_right hβrem (by linarith)
            linarith
  -- 5. Combine `htargetAdv`, `hredAdv`, `|F choices| ≤ 1`, and `hchernoff`!
  have hFbound : ∀ choices : Fin m → R ⊕ R, |F choices| ≤ 1 := by
    intro choices
    dsimp only [F]
    have hg1 : ∀ e : Fin m → R, |gapVec e| ≤ 1 := by
      intro e
      unfold gapVec
      have ha0 : 0 ≤ (((unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A =>
          (unifPMF (Fin n → R)).map fun s => D (A, A *ᵥ s + e)) true).toReal := pmf_toReal_nonneg _ _
      have ha1 : (((unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A =>
          (unifPMF (Fin n → R)).map fun s => D (A, A *ᵥ s + e)) true).toReal ≤ 1 := pmf_toReal_le_one _ _
      have hb0 : 0 ≤ (((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) R))).map D) true).toReal :=
        pmf_toReal_nonneg _ _
      have hb1 : (((unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) R))).map D) true).toReal ≤ 1 :=
        pmf_toReal_le_one _ _
      rw [abs_le]; constructor <;> linarith
    calc
      |∑ e : Fin m → R, (piPMF (fun i => termErr (choices i)) e).toReal * gapVec e|
        ≤ ∑ e : Fin m → R, |(piPMF (fun i => termErr (choices i)) e).toReal * gapVec e| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : Fin m → R, (piPMF (fun i => termErr (choices i)) e).toReal := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [abs_mul, abs_of_nonneg (pmf_toReal_nonneg _ _)]
          calc (piPMF (fun i => termErr (choices i)) e).toReal * |gapVec e|
              ≤ (piPMF (fun i => termErr (choices i)) e).toReal * 1 :=
                mul_le_mul_of_nonneg_left (hg1 e) (pmf_toReal_nonneg _ _)
            _ = (piPMF (fun i => termErr (choices i)) e).toReal := mul_one _
      _ = 1 := pmf_sum_toReal_eq_one _
  have hsgnAbs : ∀ choices : Fin m → R ⊕ R, |∏ i : Fin m, sgn (choices i)| = 1 := by
    intro choices
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    dsimp only [sgn]; split_ifs <;> norm_num
  have hsplitChoices :
      (∑ choices : Fin m → R ⊕ R, (qVec choices).toReal * (∏ i : Fin m, sgn (choices i)) * F choices) =
      (∑ choices : Fin m → R ⊕ R,
        if cheapRightCount choices ≤ J then
          (qVec choices).toReal * (∏ i : Fin m, sgn (choices i)) * F choices
        else 0) +
      (∑ choices : Fin m → R ⊕ R,
        if ¬ cheapRightCount choices ≤ J then
          (qVec choices).toReal * (∏ i : Fin m, sgn (choices i)) * F choices
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
  rw [htargetAdv, hsplitChoices]
  have htri :
      |((∑ choices : Fin m → R ⊕ R,
          if cheapRightCount choices ≤ J then
            (qVec choices).toReal * (∏ i : Fin m, sgn (choices i)) * F choices
          else 0) +
        ∑ choices : Fin m → R ⊕ R,
          if ¬ cheapRightCount choices ≤ J then
            (qVec choices).toReal * (∏ i : Fin m, sgn (choices i)) * F choices
          else 0)| ≤
      plainAdvRand R n (m + J) (extendZeroPMF m J (prodVecPMF m ψ)) (cheapSamplerRed ψ ψ' μ D) +
      ∑ choices : Fin m → R ⊕ R,
        (if ¬ cheapRightCount choices ≤ J then (qVec choices).toReal else 0) := by
    refine le_trans (abs_add_le _ _) ?_
    rw [← hredAdv]
    refine add_le_add le_rfl ?_
    calc
      |∑ choices : Fin m → R ⊕ R,
          if ¬ cheapRightCount choices ≤ J then
            (qVec choices).toReal * (∏ i : Fin m, sgn (choices i)) * F choices
          else 0|
        ≤ ∑ choices : Fin m → R ⊕ R,
            |if ¬ cheapRightCount choices ≤ J then
              (qVec choices).toReal * (∏ i : Fin m, sgn (choices i)) * F choices
            else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ choices : Fin m → R ⊕ R,
            (if ¬ cheapRightCount choices ≤ J then (qVec choices).toReal else 0) := by
          refine Finset.sum_le_sum fun c _ => ?_
          by_cases hgt : ¬ cheapRightCount c ≤ J
          · rw [ite_eq_left hgt, ite_eq_left hgt, abs_mul, abs_mul,
              abs_of_nonneg (pmf_toReal_nonneg _ _), hsgnAbs c, mul_one]
            calc (qVec c).toReal * |F c|
                ≤ (qVec c).toReal * 1 := mul_le_mul_of_nonneg_left (hFbound c) (pmf_toReal_nonneg _ _)
              _ = (qVec c).toReal := mul_one _
          · rw [ite_eq_right hgt, ite_eq_right hgt, abs_zero]
  have hℓmLe : ℓ ^ m ≤ L ^ m := pow_le_pow_left₀ hℓpos.le hℓleL m
  have hredNn : 0 ≤ plainAdvRand R n (m + J) (extendZeroPMF m J (prodVecPMF m ψ))
      (cheapSamplerRed ψ ψ' μ D) := abs_nonneg _
  calc
    ℓ ^ m * |_ + _|
      ≤ ℓ ^ m * (plainAdvRand R n (m + J) (extendZeroPMF m J (prodVecPMF m ψ))
            (cheapSamplerRed ψ ψ' μ D) +
          ∑ choices : Fin m → R ⊕ R,
            (if ¬ cheapRightCount choices ≤ J then (qVec choices).toReal else 0)) :=
        mul_le_mul_of_nonneg_left htri (pow_nonneg hℓpos.le m)
    _ = ℓ ^ m * plainAdvRand R n (m + J) (extendZeroPMF m J (prodVecPMF m ψ))
            (cheapSamplerRed ψ ψ' μ D) +
        ℓ ^ m * ∑ choices : Fin m → R ⊕ R,
            (if ¬ cheapRightCount choices ≤ J then (qVec choices).toReal else 0) := by ring
    _ ≤ L ^ m * plainAdvRand R n (m + J) (extendZeroPMF m J (prodVecPMF m ψ))
            (cheapSamplerRed ψ ψ' μ D) +
        (L + β * (θ - 1)) ^ m / θ ^ (J + 1) :=
        add_le_add (mul_le_mul_of_nonneg_right hℓmLe hredNn) hchernoff

/-! ### 7b. Error-Free Samples (`000063` Lemma 6.2(a) & 6.2(b)) & Closed `OtherLaw` / `CheapSampler` -/

/-- Number of non-units in a finite commutative ring `R`. -/
def nonUnitCount (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] : ℕ :=
  have : DecidablePred (fun x : R => ¬ IsUnit x) := Classical.decPred _
  (Finset.univ.filter (fun x : R => ¬ IsUnit x)).card

/-- Non-unit fraction `ν(R) = |{x ∈ R : ¬ IsUnit x}| / |R|` of a finite commutative ring `R`. -/
def nonUnitFrac (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] : ℝ :=
  (nonUnitCount R : ℝ) / (Fintype.card R : ℝ)

theorem nonUnitFrac_nonneg (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] :
    0 ≤ nonUnitFrac R :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem nonUnitFrac_le_one (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] :
    nonUnitFrac R ≤ 1 := by
  classical
  unfold nonUnitFrac nonUnitCount
  have hpos : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos (α := R)
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_le_univ _

theorem nonUnitCount_eq (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    [DecidablePred (fun x : R => ¬ IsUnit x)] :
    nonUnitCount R = (Finset.univ.filter (fun x : R => ¬ IsUnit x)).card := by
  unfold nonUnitCount
  apply congrArg Finset.card
  ext x; simp

theorem nonUnitFrac_lt_one_of_card_gt_one (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (_hcard : 1 < Fintype.card R) :
    nonUnitFrac R < 1 := by
  classical
  unfold nonUnitFrac
  rw [nonUnitCount_eq]
  have hpos : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos (α := R)
  rw [div_lt_one hpos]
  have hssub : (Finset.univ.filter (fun x : R => ¬ IsUnit x)) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun hEq => ?_⟩
    have h1mem : (1 : R) ∈ Finset.univ.filter (fun x : R => ¬ IsUnit x) := by
      rw [hEq]; exact Finset.mem_univ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1mem
    exact h1mem isUnit_one
  exact_mod_cast Finset.card_lt_card hssub

/-- Append a row `z : Fin (n + 1) → R` to an `m × (n + 1)` matrix `Atop` as row `Fin.last m`. -/
def matSnocRow {R : Type*} {m n : ℕ} (Atop : Matrix (Fin m) (Fin (n + 1)) R)
    (z : Fin (n + 1) → R) : Matrix (Fin (m + 1)) (Fin (n + 1)) R :=
  Matrix.of (Fin.snoc (α := fun _ => Fin (n + 1) → R) (fun i => Atop i) z)

@[simp]
private theorem matSnocRow_last {R : Type*} {m n : ℕ} (Atop : Matrix (Fin m) (Fin (n + 1)) R)
    (z : Fin (n + 1) → R) (j : Fin (n + 1)) :
    matSnocRow Atop z (Fin.last m) j = z j := by
  simp [matSnocRow]

@[simp]
private theorem matSnocRow_castSucc {R : Type*} {m n : ℕ} (Atop : Matrix (Fin m) (Fin (n + 1)) R)
    (z : Fin (n + 1) → R) (i : Fin m) (j : Fin (n + 1)) :
    matSnocRow Atop z (Fin.castSucc i) j = Atop i j := by
  simp [matSnocRow]

/-- One-step concrete randomized reduction for `000063` Lemma 6.2 (`errorFreeSample`):
lifts `Plain_R(n, m, χ)` to `Plain_R(n + 1, m + 1, extendZeroPMF m 1 χ)` by drawing a uniform
new row `z ∈ R^{n+1}`, pivoting on a unit coordinate `j₀` of `z` (when one exists), and
filling column `j₀` with a uniform mask `c ∈ R^m` and label `t ∈ R`; outputs `false` if `z`
has no unit entry (probability `(nonUnitFrac R)^(n + 1)`). -/
def errorFreeOneSampleRed {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] {n m : ℕ}
    (W : Matrix (Fin (m + 1)) (Fin (n + 1)) R × (Fin (m + 1) → R) → PMF Bool) :
    Matrix (Fin m) (Fin n) R × (Fin m → R) → PMF Bool :=
  fun (A, b) =>
    (unifPMF (Fin (n + 1) → R)).bind fun z =>
      if h : ∃ j : Fin (n + 1), IsUnit (z j) then
        let j₀ : Fin (n + 1) := Classical.choose h
        let u : Rˣ := (Classical.choose_spec h).unit
        (unifPMF (Fin m → R)).bind fun c =>
          (unifPMF R).bind fun t =>
            let Atop : Matrix (Fin m) (Fin (n + 1)) R :=
              Matrix.of fun i => Fin.insertNth (α := fun _ => R) j₀ (c i)
                (fun j => A i j + c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j))
            let A' : Matrix (Fin (m + 1)) (Fin (n + 1)) R := matSnocRow Atop z
            let b' : Fin (m + 1) → R :=
              Fin.snoc (α := fun _ => R) (fun i => b i + c i * ((u⁻¹ : Rˣ) : R) * t) t
            W (A', b')
      else
        PMF.pure false

private theorem errorFreeTopMat_bijective {R : Type*} [CommRing R] {m n : ℕ}
    (j₀ : Fin (n + 1)) (u : Rˣ) (z : Fin (n + 1) → R) :
    Function.Bijective (fun Ac : Matrix (Fin m) (Fin n) R × (Fin m → R) =>
      Matrix.of (fun i => Fin.insertNth (α := fun _ => R) j₀ (Ac.2 i)
        (fun j => Ac.1 i j + Ac.2 i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j)))) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A₁, c₁⟩ ⟨A₂, c₂⟩ hEq
    have hc : c₁ = c₂ := by
      ext i
      have hi := congrFun (congrFun hEq i) j₀
      simpa [Fin.insertNth_apply_same] using hi
    subst hc
    have hA : A₁ = A₂ := by
      ext i j
      have hij := congrFun (congrFun hEq i) (j₀.succAbove j)
      simp only [Matrix.of_apply, Fin.insertNth_apply_succAbove] at hij
      exact add_right_cancel hij
    exact Prod.ext hA rfl
  · intro Atop
    let c : Fin m → R := fun i => Atop i j₀
    let A : Matrix (Fin m) (Fin n) R :=
      Matrix.of fun i j => Atop i (j₀.succAbove j) - c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j)
    refine ⟨(A, c), ?_⟩
    ext i k
    refine Fin.succAboveCases j₀ ?_ ?_ k
    · simp [c]
    · intro j; simp [A]

private theorem errorFreeSecret_bijective {R : Type*} [CommRing R] {n : ℕ}
    (j₀ : Fin (n + 1)) (u : Rˣ) (z : Fin (n + 1) → R) (hu : (u : R) = z j₀) :
    Function.Bijective (fun st : (Fin n → R) × R =>
      Fin.insertNth (α := fun _ => R) j₀
        (((u⁻¹ : Rˣ) : R) * (st.2 - ∑ j : Fin n, z (j₀.succAbove j) * st.1 j)) st.1) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ hEq
    have hs : s₁ = s₂ := by
      ext j
      have hj := congrFun hEq (j₀.succAbove j)
      simpa [Fin.insertNth_apply_succAbove] using hj
    subst hs
    have h0 := congrFun hEq j₀
    simp only [Fin.insertNth_apply_same] at h0
    have hmul := congrArg (fun x => (u : R) * x) h0
    simp only [← mul_assoc, Units.mul_inv, one_mul] at hmul
    exact Prod.ext rfl (sub_left_inj.mp hmul)
  · intro s'
    let s : Fin n → R := fun j => s' (j₀.succAbove j)
    let t : R := z ⬝ᵥ s'
    refine ⟨(s, t), ?_⟩
    ext k
    refine Fin.succAboveCases j₀ ?_ ?_ k
    · simp only [Fin.insertNth_apply_same, t, dotProduct, s]
      rw [Fin.sum_univ_succAbove _ j₀, add_sub_cancel_right, ← hu, ← mul_assoc,
        Units.inv_mul, one_mul]
    · intro j; simp [s]

private theorem errorFreeSplitMat_bijective {R : Type*} {m n : ℕ} :
    Function.Bijective (fun A' : Matrix (Fin (m + 1)) (Fin (n + 1)) R =>
      ((fun i => A' (Fin.castSucc i) : Matrix (Fin m) (Fin (n + 1)) R), A' (Fin.last m))) := by
  refine ⟨?_, ?_⟩
  · intro A₁ A₂ hEq
    rcases Prod.mk.inj hEq with ⟨htop, hlast⟩
    ext i j
    refine Fin.lastCases ?_ ?_ i
    · exact congrFun hlast j
    · intro i₀; exact congrFun (congrFun htop i₀) j
  · rintro ⟨Atop, z⟩
    refine ⟨Fin.snoc (α := fun _ => Fin (n + 1) → R) Atop z, ?_⟩
    exact Prod.ext (by ext i j; simp) (by ext j; simp)

private theorem errorFreeSplitVec_bijective {R : Type*} {m : ℕ} :
    Function.Bijective (fun b' : Fin (m + 1) → R =>
      ((fun i => b' (Fin.castSucc i) : Fin m → R), b' (Fin.last m))) := by
  refine ⟨?_, ?_⟩
  · intro b₁ b₂ hEq
    rcases Prod.mk.inj hEq with ⟨htop, hlast⟩
    ext i
    refine Fin.lastCases ?_ ?_ i
    · exact hlast
    · intro i₀; exact congrFun htop i₀
  · rintro ⟨btop, t⟩
    refine ⟨Fin.snoc (α := fun _ => R) btop t, ?_⟩
    exact Prod.ext (by ext i; simp) (by simp)

private theorem extendZeroPMF_one_eq_snoc {R : Type*} [Zero R] {m : ℕ} (e : Fin m → R) :
    Fin.append e (fun _ : Fin 1 => (0 : R)) = Fin.snoc (α := fun _ => R) e 0 := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · have hidx : (Fin.last m : Fin (m + 1)) = Fin.natAdd m 0 := by ext; simp
    conv_lhs => rw [hidx, Fin.append_right]
    simp [Fin.snoc_last]
  · intro i₀
    have hidx : (Fin.castSucc i₀ : Fin (m + 1)) = Fin.castAdd 1 i₀ := by ext; simp
    conv_lhs => rw [hidx, Fin.append_left]
    simp [Fin.snoc_castSucc]

private theorem extendZeroPMF_succ {R : Type*} [Zero R] (m J : ℕ) (χ : PMF (Fin m → R)) :
    extendZeroPMF (m + J) 1 (extendZeroPMF m J χ) = extendZeroPMF m (J + 1) χ := by
  unfold extendZeroPMF
  rw [PMF.map_comp]
  congr 1; funext e i
  dsimp only [Function.comp_def]
  by_cases hi : i.val < m
  · have h1 : i = Fin.castAdd (J + 1) ⟨i.val, hi⟩ := by ext; rfl
    have h2 : i = Fin.castAdd 1 (Fin.castAdd J ⟨i.val, hi⟩) := by ext; rfl
    conv_rhs => rw [h1, Fin.append_left]
    conv_lhs => rw [h2, Fin.append_left, Fin.append_left]
  · have hge : m ≤ i.val := not_lt.mp hi
    have hilt : i.val < m + (J + 1) := i.isLt
    have h1 : i = Fin.natAdd m (⟨i.val - m, by omega⟩ : Fin (J + 1)) := by ext; simp; omega
    conv_rhs => rw [h1, Fin.append_right]
    by_cases hi2 : i.val < m + J
    · have h2 : i = Fin.castAdd 1 (Fin.natAdd m (⟨i.val - m, by omega⟩ : Fin J)) := by
        ext; simp; omega
      conv_lhs => rw [h2, Fin.append_left, Fin.append_right]
    · have h2 : i = Fin.natAdd (m + J) (⟨0, by omega⟩ : Fin 1) := by ext; simp; omega
      conv_lhs => rw [h2, Fin.append_right]

private theorem extendZeroPMF_zero {R : Type*} [Zero R] (m : ℕ) (χ : PMF (Fin m → R)) :
    extendZeroPMF m 0 χ = χ := by
  unfold extendZeroPMF
  have hfn : (fun e : Fin m → R => Fin.append e (fun _ : Fin 0 => (0 : R))) = id := by
    funext e i
    have hi : i = Fin.castAdd 0 i := by ext; rfl
    conv_lhs => rw [hi, Fin.append_left]
    rfl
  rw [hfn, PMF.map_id]

/-- **One-Step Error-Free Sample Reduction (`000063` Lemma 6.2)**:
For ANY finite commutative ring `R` and any randomized solver `W` on
`Plain_R(n + 1, m + 1, extendZeroPMF m 1 χ)`, the concrete single-call randomized reduction
`errorFreeOneSampleRed W` satisfies:
  `plainAdvRand R (n + 1) (m + 1) (extendZeroPMF m 1 χ) W ≤ plainAdvRand R n m χ (errorFreeOneSampleRed W) + (nonUnitFrac R) ^ (n + 1)`! -/
theorem error_free_one_sample_pmf (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (n m : ℕ) (χ : PMF (Fin m → R))
    (W : Matrix (Fin (m + 1)) (Fin (n + 1)) R × (Fin (m + 1) → R) → PMF Bool) :
    plainAdvRand R (n + 1) (m + 1) (extendZeroPMF m 1 χ) W ≤
      plainAdvRand R n m χ (errorFreeOneSampleRed W) + (nonUnitFrac R) ^ (n + 1) := by
  classical
  let unifZ := unifPMF (Fin (n + 1) → R)
  let unifAtop := unifPMF (Matrix (Fin m) (Fin (n + 1)) R)
  let unifS' := unifPMF (Fin (n + 1) → R)
  let unifBtop := unifPMF (Fin m → R)
  let unifT := unifPMF R
  -- Split `unifPMF (Matrix (Fin (m+1)) (Fin (n+1)) R)` into `(Atop, z)` and `unifPMF (Fin (m+1) → R)` into `(btop, t)`.
  have hsplitA :
      (prodPMF unifZ unifAtop).map (fun zA => matSnocRow zA.2 zA.1) =
      unifPMF (Matrix (Fin (m + 1)) (Fin (n + 1)) R) := by
    rw [prodPMF_unif]
    refine unifPMF_map_bijective _ ?_
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun A' => (A' (Fin.last m), Matrix.of fun i => A' (Fin.castSucc i)),
        fun ⟨z, Atop⟩ => Prod.ext (by ext j; simp) (by ext i j; simp),
        fun A' => by ext i j; refine Fin.lastCases (by simp) (fun i₀ => by simp) i⟩
  have hsplitB :
      (prodPMF unifBtop unifT).map (fun bt => Fin.snoc (α := fun _ => R) bt.1 bt.2) =
      unifPMF (Fin (m + 1) → R) := by
    rw [prodPMF_unif]
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun b' => (fun i => b' (Fin.castSucc i), b' (Fin.last m)),
        fun ⟨btop, t⟩ => by simp,
        fun b' => by ext i; refine Fin.lastCases (by simp) (fun i₀ => by simp) i⟩
      |> unifPMF_map_bijective _
  -- Conditional real & uniform probabilities given last row `z`:
  let condReal (z : Fin (n + 1) → R) : PMF Bool :=
    unifAtop.bind fun Atop => unifS'.bind fun s' => χ.bind fun e =>
      W (matSnocRow Atop z,
         Fin.snoc (α := fun _ => R) (Atop *ᵥ s' + e) (z ⬝ᵥ s'))
  let condUnif (z : Fin (n + 1) → R) : PMF Bool :=
    unifAtop.bind fun Atop => unifBtop.bind fun btop => unifT.bind fun t =>
      W (matSnocRow Atop z,
         Fin.snoc (α := fun _ => R) btop t)
  -- Express target Real and Unif distributions as `unifZ.bind condReal` and `unifZ.bind condUnif`!
  have hTargetReal :
      (noisyDist (unifPMF (Matrix (Fin (m + 1)) (Fin (n + 1)) R)) unifS' (extendZeroPMF m 1 χ)).bind W =
      unifZ.bind condReal := by
    unfold noisyDist extendZeroPMF condReal
    rw [← hsplitA]
    simp only [prodPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun z => ?_)
    refine congrArg _ (funext fun Atop => ?_)
    refine congrArg _ (funext fun s' => ?_)
    refine congrArg _ (funext fun e => ?_)
    congr 1
    refine Prod.ext rfl ?_
    rw [extendZeroPMF_one_eq_snoc]
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Matrix.mulVec, dotProduct]
    · intro i₀; simp [Matrix.mulVec, dotProduct]
  have hTargetUnif :
      (unifInstanceDist (unifPMF (Matrix (Fin (m + 1)) (Fin (n + 1)) R))).bind W =
      unifZ.bind condUnif := by
    unfold unifInstanceDist condUnif
    rw [← hsplitA, ← hsplitB]
    simp only [prodPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  -- Express reduction Real and Unif distributions as `unifZ.bind (fun z => if hasUnit z then cond* z else pure false)`!
  have hRedReal :
      (noisyDist (unifPMF (Matrix (Fin m) (Fin n) R)) (unifPMF (Fin n → R)) χ).bind
        (errorFreeOneSampleRed W) =
      unifZ.bind fun z => if ∃ j : Fin (n + 1), IsUnit (z j) then condReal z else PMF.pure false := by
    unfold noisyDist errorFreeOneSampleRed
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    have hcomm1 : ∀ A : Matrix (Fin m) (Fin n) R,
        ((unifPMF (Fin n → R)).bind fun s => χ.bind fun e => unifZ.bind fun z =>
          if h : ∃ j : Fin (n + 1), IsUnit (z j) then
            let j₀ := Classical.choose h
            let u := (Classical.choose_spec h).unit
            (unifPMF (Fin m → R)).bind fun c => (unifPMF R).bind fun t =>
              W (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => R) j₀ (c i)
                    (fun j => A i j + c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j))) z,
                 Fin.snoc (α := fun _ => R)
                  (fun i => (A *ᵥ s + e) i + c i * ((u⁻¹ : Rˣ) : R) * t) t)
          else PMF.pure false) =
        (unifZ.bind fun z => (unifPMF (Fin n → R)).bind fun s => χ.bind fun e =>
          if h : ∃ j : Fin (n + 1), IsUnit (z j) then
            let j₀ := Classical.choose h
            let u := (Classical.choose_spec h).unit
            (unifPMF (Fin m → R)).bind fun c => (unifPMF R).bind fun t =>
              W (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => R) j₀ (c i)
                    (fun j => A i j + c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j))) z,
                 Fin.snoc (α := fun _ => R)
                  (fun i => (A *ᵥ s + e) i + c i * ((u⁻¹ : Rˣ) : R) * t) t)
          else PMF.pure false) := by
      intro A
      have h2 : ∀ s : Fin n → R,
          (χ.bind fun e => unifZ.bind fun z =>
            if h : ∃ j : Fin (n + 1), IsUnit (z j) then
              let j₀ := Classical.choose h
              let u := (Classical.choose_spec h).unit
              (unifPMF (Fin m → R)).bind fun c => (unifPMF R).bind fun t =>
                W (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => R) j₀ (c i)
                      (fun j => A i j + c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j))) z,
                   Fin.snoc (α := fun _ => R)
                    (fun i => (A *ᵥ s + e) i + c i * ((u⁻¹ : Rˣ) : R) * t) t)
            else PMF.pure false) =
          (unifZ.bind fun z => χ.bind fun e =>
            if h : ∃ j : Fin (n + 1), IsUnit (z j) then
              let j₀ := Classical.choose h
              let u := (Classical.choose_spec h).unit
              (unifPMF (Fin m → R)).bind fun c => (unifPMF R).bind fun t =>
                W (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => R) j₀ (c i)
                      (fun j => A i j + c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j))) z,
                   Fin.snoc (α := fun _ => R)
                    (fun i => (A *ᵥ s + e) i + c i * ((u⁻¹ : Rˣ) : R) * t) t)
            else PMF.pure false) :=
        fun s => PMF.bind_comm χ unifZ _
      simp_rw [h2]
      exact PMF.bind_comm (unifPMF (Fin n → R)) unifZ _
    have hpullZ :
        ((unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A =>
          (unifPMF (Fin n → R)).bind fun s => χ.bind fun e => unifZ.bind fun z =>
            if h : ∃ j : Fin (n + 1), IsUnit (z j) then
              let j₀ := Classical.choose h
              let u := (Classical.choose_spec h).unit
              (unifPMF (Fin m → R)).bind fun c => (unifPMF R).bind fun t =>
                W (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => R) j₀ (c i)
                      (fun j => A i j + c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j))) z,
                   Fin.snoc (α := fun _ => R)
                    (fun i => (A *ᵥ s + e) i + c i * ((u⁻¹ : Rˣ) : R) * t) t)
            else PMF.pure false) =
        (unifZ.bind fun z =>
          (unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A =>
            (unifPMF (Fin n → R)).bind fun s => χ.bind fun e =>
              if h : ∃ j : Fin (n + 1), IsUnit (z j) then
                let j₀ := Classical.choose h
                let u := (Classical.choose_spec h).unit
                (unifPMF (Fin m → R)).bind fun c => (unifPMF R).bind fun t =>
                  W (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => R) j₀ (c i)
                        (fun j => A i j + c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j))) z,
                     Fin.snoc (α := fun _ => R)
                      (fun i => (A *ᵥ s + e) i + c i * ((u⁻¹ : Rˣ) : R) * t) t)
              else PMF.pure false) := by
      refine (congrArg _ (funext fun A => hcomm1 A)).trans ?_
      exact PMF.bind_comm (unifPMF (Matrix (Fin m) (Fin n) R)) unifZ _
    exact hpullZ.trans (congrArg _ (funext fun z => by
      by_cases h : ∃ j : Fin (n + 1), IsUnit (z j)
      · simp only [dite_eq_left h, ite_eq_left h]
        set j₀ : Fin (n + 1) := Classical.choose h
        set u : Rˣ := (Classical.choose_spec h).unit
        have hu : (u : R) = z j₀ := (Classical.choose_spec h).unit_spec
        -- Commute `c` next to `A` and `t` next to `s`, then apply both bijections!
        have hAtopBij :
            (prodPMF (unifPMF (Matrix (Fin m) (Fin n) R)) (unifPMF (Fin m → R))).map
              (fun Ac => Matrix.of (fun i => Fin.insertNth (α := fun _ => R) j₀ (Ac.2 i)
                (fun j => Ac.1 i j + Ac.2 i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j)))) = unifAtop := by
          rw [prodPMF_unif]
          exact unifPMF_map_bijective _ (errorFreeTopMat_bijective j₀ u z)
        have hSbij :
            (prodPMF (unifPMF (Fin n → R)) (unifPMF R)).map
              (fun st => Fin.insertNth (α := fun _ => R) j₀
                (((u⁻¹ : Rˣ) : R) * (st.2 - ∑ j : Fin n, z (j₀.succAbove j) * st.1 j)) st.1) =
            unifS' := by
          rw [prodPMF_unif]
          exact unifPMF_map_bijective _ (errorFreeSecret_bijective j₀ u z hu)
        -- Key algebraic identity for `(A, c, s, t, e)`:
        have halg : ∀ (A : Matrix (Fin m) (Fin n) R) (c : Fin m → R) (s : Fin n → R) (t : R) (e : Fin m → R),
            let Atop : Matrix (Fin m) (Fin (n + 1)) R :=
              Matrix.of fun i => Fin.insertNth (α := fun _ => R) j₀ (c i)
                (fun j => A i j + c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j))
            let s' : Fin (n + 1) → R :=
              Fin.insertNth (α := fun _ => R) j₀
                (((u⁻¹ : Rˣ) : R) * (t - ∑ j : Fin n, z (j₀.succAbove j) * s j)) s
            (fun i => (A *ᵥ s + e) i + c i * ((u⁻¹ : Rˣ) : R) * t) = Atop *ᵥ s' + e ∧
            t = z ⬝ᵥ s' := by
          intro A c s t e Atop s'
          constructor
          · funext i
            simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Atop, Matrix.of_apply, s']
            rw [Fin.sum_univ_succAbove _ j₀, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
            simp_rw [Fin.insertNth_apply_succAbove]
            have hsum : ∑ j : Fin n, (A i j + c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j)) * s j =
                (∑ j : Fin n, A i j * s j) +
                c i * ((u⁻¹ : Rˣ) : R) * (∑ j : Fin n, z (j₀.succAbove j) * s j) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [hsum]; ring
          · simp only [dotProduct, s']
            rw [Fin.sum_univ_succAbove _ j₀, Fin.insertNth_apply_same]
            simp_rw [Fin.insertNth_apply_succAbove]
            rw [← hu, ← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
        -- Reorder binds on LHS to `(A, c) → (s, t) → e`:
        have hreord :
            ((unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A =>
              (unifPMF (Fin n → R)).bind fun s => χ.bind fun e =>
                (unifPMF (Fin m → R)).bind fun c => (unifPMF R).bind fun t =>
                  W (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => R) j₀ (c i)
                        (fun j => A i j + c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j))) z,
                     Fin.snoc (α := fun _ => R)
                      (fun i => (A *ᵥ s + e) i + c i * ((u⁻¹ : Rˣ) : R) * t) t)) =
            ((unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A =>
              (unifPMF (Fin m → R)).bind fun c =>
                (unifPMF (Fin n → R)).bind fun s => (unifPMF R).bind fun t => χ.bind fun e =>
                  W (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => R) j₀ (c i)
                        (fun j => A i j + c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j))) z,
                     Fin.snoc (α := fun _ => R)
                      (fun i => (A *ᵥ s + e) i + c i * ((u⁻¹ : Rˣ) : R) * t) t)) := by
          refine congrArg _ (funext fun A => ?_)
          have h1 : ∀ s : Fin n → R,
              (χ.bind fun e => (unifPMF (Fin m → R)).bind fun c => (unifPMF R).bind fun t =>
                W (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => R) j₀ (c i)
                      (fun j => A i j + c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j))) z,
                   Fin.snoc (α := fun _ => R)
                    (fun i => (A *ᵥ s + e) i + c i * ((u⁻¹ : Rˣ) : R) * t) t)) =
              ((unifPMF (Fin m → R)).bind fun c => (unifPMF R).bind fun t => χ.bind fun e =>
                W (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => R) j₀ (c i)
                      (fun j => A i j + c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j))) z,
                   Fin.snoc (α := fun _ => R)
                    (fun i => (A *ᵥ s + e) i + c i * ((u⁻¹ : Rˣ) : R) * t) t)) := by
            intro s
            rw [PMF.bind_comm χ (unifPMF (Fin m → R))]
            refine congrArg _ (funext fun c => ?_)
            exact PMF.bind_comm χ (unifPMF R) _
          simp_rw [h1]
          exact PMF.bind_comm (unifPMF (Fin n → R)) (unifPMF (Fin m → R)) _
        rw [hreord]
        unfold condReal
        rw [← hAtopBij, ← hSbij]
        simp only [prodPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
        simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
        refine congrArg _ (funext fun A => ?_)
        refine congrArg _ (funext fun c => ?_)
        refine congrArg _ (funext fun s => ?_)
        refine congrArg _ (funext fun t => ?_)
        refine congrArg _ (funext fun e => ?_)
        rcases halg A c s t e with ⟨h1, h2⟩
        rw [h1, ← h2]
      · simp only [dite_eq_right h, ite_eq_right h, PMF.bind_const]))
  have hRedUnif :
      (unifInstanceDist (unifPMF (Matrix (Fin m) (Fin n) R))).bind (errorFreeOneSampleRed W) =
      unifZ.bind fun z => if ∃ j : Fin (n + 1), IsUnit (z j) then condUnif z else PMF.pure false := by
    unfold unifInstanceDist errorFreeOneSampleRed
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    have hcomm1 : ∀ A : Matrix (Fin m) (Fin n) R,
        ((unifPMF (Fin m → R)).bind fun b => unifZ.bind fun z =>
          if h : ∃ j : Fin (n + 1), IsUnit (z j) then
            let j₀ := Classical.choose h
            let u := (Classical.choose_spec h).unit
            (unifPMF (Fin m → R)).bind fun c => (unifPMF R).bind fun t =>
              W (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => R) j₀ (c i)
                    (fun j => A i j + c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j))) z,
                 Fin.snoc (α := fun _ => R)
                  (fun i => b i + c i * ((u⁻¹ : Rˣ) : R) * t) t)
          else PMF.pure false) =
        (unifZ.bind fun z => (unifPMF (Fin m → R)).bind fun b =>
          if h : ∃ j : Fin (n + 1), IsUnit (z j) then
            let j₀ := Classical.choose h
            let u := (Classical.choose_spec h).unit
            (unifPMF (Fin m → R)).bind fun c => (unifPMF R).bind fun t =>
              W (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => R) j₀ (c i)
                    (fun j => A i j + c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j))) z,
                 Fin.snoc (α := fun _ => R)
                  (fun i => b i + c i * ((u⁻¹ : Rˣ) : R) * t) t)
          else PMF.pure false) :=
      fun A => PMF.bind_comm (unifPMF (Fin m → R)) unifZ _
    refine (congrArg _ (funext fun A => hcomm1 A)).trans ?_
    rw [PMF.bind_comm (unifPMF (Matrix (Fin m) (Fin n) R)) unifZ]
    refine congrArg _ (funext fun z => ?_)
    by_cases h : ∃ j : Fin (n + 1), IsUnit (z j)
    · simp only [dite_eq_left h, ite_eq_left h]
      set j₀ : Fin (n + 1) := Classical.choose h
      set u : Rˣ := (Classical.choose_spec h).unit
      have hAtopBij :
          (prodPMF (unifPMF (Matrix (Fin m) (Fin n) R)) (unifPMF (Fin m → R))).map
            (fun Ac => Matrix.of (fun i => Fin.insertNth (α := fun _ => R) j₀ (Ac.2 i)
              (fun j => Ac.1 i j + Ac.2 i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j)))) = unifAtop := by
        rw [prodPMF_unif]
        exact unifPMF_map_bijective _ (errorFreeTopMat_bijective j₀ u z)
      have hreord :
          ((unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A =>
            (unifPMF (Fin m → R)).bind fun b =>
              (unifPMF (Fin m → R)).bind fun c => (unifPMF R).bind fun t =>
                W (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => R) j₀ (c i)
                      (fun j => A i j + c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j))) z,
                   Fin.snoc (α := fun _ => R) (fun i => b i + c i * ((u⁻¹ : Rˣ) : R) * t) t)) =
          ((unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A =>
            (unifPMF (Fin m → R)).bind fun c =>
              (unifPMF R).bind fun t => (unifPMF (Fin m → R)).bind fun b =>
                W (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => R) j₀ (c i)
                      (fun j => A i j + c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j))) z,
                   Fin.snoc (α := fun _ => R) (fun i => b i + c i * ((u⁻¹ : Rˣ) : R) * t) t)) := by
        refine congrArg _ (funext fun A => ?_)
        rw [PMF.bind_comm (unifPMF (Fin m → R)) (unifPMF (Fin m → R))]
        refine congrArg _ (funext fun c => ?_)
        exact PMF.bind_comm (unifPMF (Fin m → R)) (unifPMF R) _
      rw [hreord]
      unfold condUnif
      rw [← hAtopBij]
      simp only [prodPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      refine congrArg _ (funext fun A => ?_)
      refine congrArg _ (funext fun c => ?_)
      rw [PMF.bind_comm unifBtop unifT]
      refine congrArg _ (funext fun t => ?_)
      have hbsh := unifPMF_map_add_right (G := Fin m → R) (fun i => c i * ((u⁻¹ : Rˣ) : R) * t)
      set Atop_cur : Matrix (Fin m) (Fin (n + 1)) R :=
        Matrix.of fun i => Fin.insertNth (α := fun _ => R) j₀ (c i)
          (fun j => A i j + c i * ((u⁻¹ : Rˣ) : R) * z (j₀.succAbove j))
      change ((unifPMF (Fin m → R)).bind fun b =>
          W (matSnocRow Atop_cur z, Fin.snoc (α := fun _ => R) (fun i => b i + c i * ((u⁻¹ : Rˣ) : R) * t) t)) =
        ((unifPMF (Fin m → R)).bind fun a => W (matSnocRow Atop_cur z, Fin.snoc (α := fun _ => R) a t))
      conv_rhs => rw [← hbsh, PMF.bind_map]
      rfl
    · simp only [dite_eq_right h, ite_eq_right h, PMF.bind_const]
  -- Compute exact probability of bad event `¬ ∃ j, IsUnit (z j)` = `(nonUnitFrac R) ^ (n + 1)`!
  have hbadProb :
      (∑ z : Fin (n + 1) → R, (unifZ z).toReal *
        if ¬ ∃ j : Fin (n + 1), IsUnit (z j) then (1 : ℝ) else 0) =
      (nonUnitFrac R) ^ (n + 1) := by
    have hcard :
        (Finset.univ.filter (fun z : Fin (n + 1) → R => ¬ ∃ j : Fin (n + 1), IsUnit (z j))).card =
        (nonUnitCount R) ^ (n + 1) := by
      have hset : Finset.univ.filter (fun z : Fin (n + 1) → R => ¬ ∃ j : Fin (n + 1), IsUnit (z j)) =
          Fintype.piFinset (fun _ : Fin (n + 1) => Finset.univ.filter (fun x : R => ¬ IsUnit x)) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, not_exists]
      rw [hset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        nonUnitCount_eq]
    simp_rw [unifZ, unifPMF_toReal, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
      Finset.sum_const, hcard, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    unfold nonUnitFrac
    rw [div_pow, div_eq_mul_inv]
  -- Combine via triangle inequality!
  unfold plainAdvRand noisyAdvRand
  rw [hTargetReal, hTargetUnif, hRedReal, hRedUnif]
  rw [pmf_bind_toReal, pmf_bind_toReal, pmf_bind_toReal, pmf_bind_toReal]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  set tgtDiff := ∑ z : Fin (n + 1) → R,
    ((unifZ z).toReal * (condReal z true).toReal - (unifZ z).toReal * (condUnif z true).toReal)
  set redDiff := ∑ z : Fin (n + 1) → R,
    ((unifZ z).toReal * ((if ∃ j : Fin (n + 1), IsUnit (z j) then condReal z else PMF.pure false) true).toReal -
     (unifZ z).toReal * ((if ∃ j : Fin (n + 1), IsUnit (z j) then condUnif z else PMF.pure false) true).toReal)
  have hdiffBound : |tgtDiff - redDiff| ≤ (nonUnitFrac R) ^ (n + 1) := by
    rw [← hbadProb]
    dsimp only [tgtDiff, redDiff]
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ z : Fin (n + 1) → R, _|
        ≤ ∑ z : Fin (n + 1) → R, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z : Fin (n + 1) → R, (unifZ z).toReal *
            if ¬ ∃ j : Fin (n + 1), IsUnit (z j) then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases h : ∃ j : Fin (n + 1), IsUnit (z j)
          · simp only [h, ↓reduceIte, not_true_eq_false, mul_zero, sub_self, abs_zero, le_refl]
          · simp only [h, ↓reduceIte, not_false_eq_true, mul_one, PMF.pure_apply,
              Bool.true_eq_false, ENNReal.toReal_zero, mul_zero, sub_self, sub_zero]
            rw [← mul_sub, abs_mul, abs_of_nonneg (pmf_toReal_nonneg _ _)]
            have h1 : |(condReal z true).toReal - (condUnif z true).toReal| ≤ 1 := by
              have ha0 := pmf_toReal_nonneg (condReal z) true
              have ha1 := pmf_toReal_le_one (condReal z) true
              have hb0 := pmf_toReal_nonneg (condUnif z) true
              have hb1 := pmf_toReal_le_one (condUnif z) true
              rw [abs_le]; constructor <;> linarith
            calc (unifZ z).toReal * |(condReal z true).toReal - (condUnif z true).toReal|
                ≤ (unifZ z).toReal * 1 := mul_le_mul_of_nonneg_left h1 (pmf_toReal_nonneg _ _)
              _ = (unifZ z).toReal := mul_one _
  have htri := abs_sub_abs_le_abs_sub tgtDiff redDiff
  linarith

/-- Iterated `J`-step error-free sample reduction (`000063` Lemma 6.2):
reduces `Plain_R(nSrc + J, m + J, extendZeroPMF m J χ)` to plain `Plain_R(nSrc, m, χ)`. -/
def errorFreeIterRed {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] {nSrc m : ℕ} :
    (J : ℕ) →
    (Matrix (Fin (m + J)) (Fin (nSrc + J)) R × (Fin (m + J) → R) → PMF Bool) →
    (Matrix (Fin m) (Fin nSrc) R × (Fin m → R) → PMF Bool)
  | 0, W => W
  | J + 1, W => errorFreeIterRed J (errorFreeOneSampleRed W)

/-- Exact geometric-sum error-free sample reduction (`000063` Lemma 6.2):
for ANY finite commutative ring `R`, `nSrc m J : ℕ`, `χ`, and `W`:
  `plainAdvRand R (nSrc + J) (m + J) (extendZeroPMF m J χ) W ≤ plainAdvRand R nSrc m χ (errorFreeIterRed J W) + ∑ j ∈ Finset.range J, (nonUnitFrac R) ^ (nSrc + j + 1)`. -/
theorem error_free_samples_exact_pmf (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (nSrc m J : ℕ) (χ : PMF (Fin m → R))
    (W : Matrix (Fin (m + J)) (Fin (nSrc + J)) R × (Fin (m + J) → R) → PMF Bool) :
    plainAdvRand R (nSrc + J) (m + J) (extendZeroPMF m J χ) W ≤
      plainAdvRand R nSrc m χ (errorFreeIterRed J W) +
      ∑ j ∈ Finset.range J, (nonUnitFrac R) ^ (nSrc + j + 1) := by
  induction J with
  | zero =>
    simp [errorFreeIterRed, extendZeroPMF_zero]
  | succ J ih =>
    have hstep := error_free_one_sample_pmf R (nSrc + J) (m + J) (extendZeroPMF m J χ) W
    rw [extendZeroPMF_succ] at hstep
    have hih := ih (errorFreeOneSampleRed W)
    rw [Finset.sum_range_succ]
    dsimp only [errorFreeIterRed]
    exact le_trans hstep (by linarith)

/-- **General-Ring Error-Free Sample Reduction (`000063` Lemma 6.2(b))**:
for ANY finite commutative ring `R`, `nSrc m J : ℕ`, `χ`, and `W`:
  `plainAdvRand R (nSrc + J) (m + J) (extendZeroPMF m J χ) W ≤ plainAdvRand R nSrc m χ (errorFreeIterRed J W) + 2 * J * (nonUnitFrac R) ^ nSrc`! -/
theorem error_free_samples_general_pmf (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (nSrc m J : ℕ) (χ : PMF (Fin m → R))
    (W : Matrix (Fin (m + J)) (Fin (nSrc + J)) R × (Fin (m + J) → R) → PMF Bool) :
    plainAdvRand R (nSrc + J) (m + J) (extendZeroPMF m J χ) W ≤
      plainAdvRand R nSrc m χ (errorFreeIterRed J W) +
      2 * (J : ℝ) * (nonUnitFrac R) ^ nSrc := by
  have hex := error_free_samples_exact_pmf R nSrc m J χ W
  have hnu0 := nonUnitFrac_nonneg R
  have hnu1 := nonUnitFrac_le_one R
  have hsumLe :
      ∑ j ∈ Finset.range J, (nonUnitFrac R) ^ (nSrc + j + 1) ≤
      2 * (J : ℝ) * (nonUnitFrac R) ^ nSrc := by
    calc ∑ j ∈ Finset.range J, (nonUnitFrac R) ^ (nSrc + j + 1)
        ≤ ∑ _j ∈ Finset.range J, (nonUnitFrac R) ^ nSrc := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact pow_le_pow_of_le_one hnu0 hnu1 (by omega)
      _ = (J : ℝ) * (nonUnitFrac R) ^ nSrc := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (J : ℝ) * (nonUnitFrac R) ^ nSrc := by
          have hnn : 0 ≤ (J : ℝ) * (nonUnitFrac R) ^ nSrc := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hnu0 _)
          linarith
  linarith

/-- **Local-Ring Error-Free Sample Reduction (`000063` Lemma 6.2(a))**:
for ANY finite commutative ring `R` whose non-unit fraction satisfies `nonUnitFrac R ≤ 1 / ρ`
(`ρ ≥ 2`, e.g., any finite local ring with residue field size `ρ`), for ALL `nSrc m J : ℕ`:
  `plainAdvRand R (nSrc + J) (m + J) (extendZeroPMF m J χ) W ≤ plainAdvRand R nSrc m χ (errorFreeIterRed J W) + ρ^{-nSrc} / (ρ - 1)`! -/
theorem error_free_samples_local_ring_pmf (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (nSrc m J rho : ℕ) (hrho : 2 ≤ rho) (hnu : nonUnitFrac R ≤ 1 / (rho : ℝ))
    (χ : PMF (Fin m → R))
    (W : Matrix (Fin (m + J)) (Fin (nSrc + J)) R × (Fin (m + J) → R) → PMF Bool) :
    plainAdvRand R (nSrc + J) (m + J) (extendZeroPMF m J χ) W ≤
      plainAdvRand R nSrc m χ (errorFreeIterRed J W) +
      (rho : ℝ) ^ (-(nSrc : ℤ)) / ((rho : ℝ) - 1) := by
  have hex := error_free_samples_exact_pmf R nSrc m J χ W
  have hnu0 := nonUnitFrac_nonneg R
  have hrho2R : (2 : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hrho
  have hrhoPos : (0 : ℝ) < (rho : ℝ) := by linarith
  have hrhoM1Pos : (0 : ℝ) < (rho : ℝ) - 1 := by linarith
  set r : ℝ := (rho : ℝ)⁻¹
  have hrPos : 0 < r := inv_pos.mpr hrhoPos
  have hrLt1 : r < 1 := by
    dsimp only [r]; rw [inv_lt_one_iff₀]; exact Or.inr (by linarith)
  have hsumLe :
      ∑ j ∈ Finset.range J, (nonUnitFrac R) ^ (nSrc + j + 1) ≤
      (rho : ℝ) ^ (-(nSrc : ℤ)) / ((rho : ℝ) - 1) := by
    calc ∑ j ∈ Finset.range J, (nonUnitFrac R) ^ (nSrc + j + 1)
        ≤ ∑ j ∈ Finset.range J, r ^ (nSrc + j + 1) := by
          refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hnu0 (by simpa [r, one_div] using hnu) _
      _ = r ^ (nSrc + 1) * ∑ j ∈ Finset.range J, r ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by
            rw [← pow_add]; congr 1; omega
      _ = r ^ (nSrc + 1) * ((1 - r ^ J) / (1 - r)) := by
          rw [geom_sum_eq hrLt1.ne]
          congr 1
          have h1mr : 1 - r ≠ 0 := by linarith
          have hrm1 : r - 1 ≠ 0 := by linarith
          field_simp [h1mr, hrm1]; ring
      _ ≤ r ^ (nSrc + 1) * (1 / (1 - r)) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hrPos.le _)
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hrPos.le J]) (by linarith)
      _ = (rho : ℝ) ^ (-(nSrc : ℤ)) / ((rho : ℝ) - 1) := by
          dsimp only [r]
          rw [_root_.zpow_neg, zpow_natCast, pow_succ]
          field_simp [hrhoPos.ne', hrhoM1Pos.ne']
          rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hrhoPos.ne')]
  linarith

/-- **Closed End-to-End `OtherLaw` Rényi-2 Decision Transfer (`000063` Thm 6.4 + Lemma 6.2(a))**:
ZERO `extendZeroPMF` hypothesis! Composes `other_law_renyi2_decision_pmf` +
`error_free_samples_local_ring_pmf` (`J = 2`) directly from plain `Plain_R(nSrc, m, χ)` to
`Noisy(U, σ, χ')` at target dimension `nSrc + 2`:
  `Adv_{σ, χ'}(D) ≤ √(2 · R₂(χ' ‖ χ) · R₂(σ ‖ U) · (plainAdvRand R nSrc m χ (errorFreeIterRed 2 (twoCallRankOneRed D)) + ρ^{-nSrc} / (ρ - 1)))`! -/
theorem other_law_renyi2_closed_pmf (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (nSrc m rho : ℕ) (hrho : 2 ≤ rho) (hnu : nonUnitFrac R ≤ 1 / (rho : ℝ))
    (σ : PMF (Fin (nSrc + 2) → R)) (χ χ' : PMF (Fin m → R))
    (habs : ∀ e : Fin m → R, χ' e ≠ 0 → χ e ≠ 0)
    (D : Matrix (Fin m) (Fin (nSrc + 2)) R × (Fin m → R) → Bool) :
    noisyAdvRand (unifPMF (Matrix (Fin m) (Fin (nSrc + 2)) R)) σ χ' (fun x => PMF.pure (D x)) ≤
      Real.sqrt (2 * renyi2 χ' χ * renyi2 σ (unifPMF (Fin (nSrc + 2) → R)) *
        (plainAdvRand R nSrc m χ (errorFreeIterRed 2 (twoCallRankOneRed D)) +
          (rho : ℝ) ^ (-(nSrc : ℤ)) / ((rho : ℝ) - 1))) := by
  have h1 := other_law_renyi2_decision_pmf R (nSrc + 2) m σ χ χ' habs D
  have h2 := error_free_samples_local_ring_pmf R nSrc m 2 rho hrho hnu χ (twoCallRankOneRed D)
  have hcoeffNn : 0 ≤ 2 * renyi2 χ' χ * renyi2 σ (unifPMF (Fin (nSrc + 2) → R)) :=
    mul_nonneg (mul_nonneg (by norm_num) (renyi2_nonneg _ _)) (renyi2_nonneg _ _)
  exact le_trans h1 (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2 hcoeffNn))

/-- **Closed End-to-End `OtherLaw` Rényi-2 Decision Transfer (General Ring, `000063` Thm 6.4 + Lemma 6.2(b))**:
Composes `other_law_renyi2_decision_pmf` + `error_free_samples_general_pmf` (`J = 2`) directly
from plain `Plain_R(nSrc, m, χ)` over ANY finite commutative ring `R`! -/
theorem other_law_renyi2_closed_general_pmf (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (nSrc m : ℕ) (σ : PMF (Fin (nSrc + 2) → R)) (χ χ' : PMF (Fin m → R))
    (habs : ∀ e : Fin m → R, χ' e ≠ 0 → χ e ≠ 0)
    (D : Matrix (Fin m) (Fin (nSrc + 2)) R × (Fin m → R) → Bool) :
    noisyAdvRand (unifPMF (Matrix (Fin m) (Fin (nSrc + 2)) R)) σ χ' (fun x => PMF.pure (D x)) ≤
      Real.sqrt (2 * renyi2 χ' χ * renyi2 σ (unifPMF (Fin (nSrc + 2) → R)) *
        (plainAdvRand R nSrc m χ (errorFreeIterRed 2 (twoCallRankOneRed D)) +
          4 * (nonUnitFrac R) ^ nSrc)) := by
  have h1 := other_law_renyi2_decision_pmf R (nSrc + 2) m σ χ χ' habs D
  have h2 := error_free_samples_general_pmf R nSrc m 2 χ (twoCallRankOneRed D)
  have hcoeffNn : 0 ≤ 2 * renyi2 χ' χ * renyi2 σ (unifPMF (Fin (nSrc + 2) → R)) :=
    mul_nonneg (mul_nonneg (by norm_num) (renyi2_nonneg _ _)) (renyi2_nonneg _ _)
  have h2' : plainAdvRand R (nSrc + 2) (m + 2) (extendZeroPMF m 2 χ) (twoCallRankOneRed D) ≤
      plainAdvRand R nSrc m χ (errorFreeIterRed 2 (twoCallRankOneRed D)) +
        4 * (nonUnitFrac R) ^ nSrc := by
    have h4 : 2 * ((2 : ℕ) : ℝ) * (nonUnitFrac R) ^ nSrc = 4 * (nonUnitFrac R) ^ nSrc := by
      push_cast; ring
    linarith
  exact le_trans h1 (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2' hcoeffNn))

/-- **Closed End-to-End `CheapSampler` Reduction (`000063` Thm 6.5 + Lemma 6.2(b))**:
ZERO `extendZeroPMF` hypothesis! Composes `cheap_sampler_signed_decomp_pmf` +
`error_free_samples_general_pmf` (`J`) directly from plain `Plain_R(nSrc, m, prodVecPMF m ψ)` to
`Plain_R(nSrc + J, m, prodVecPMF m ψ')` with explicit `nonUnitFrac R ≤ ν`:
  `plainAdv R (nSrc + J) m (prodVecPMF m ψ') D ≤ L^m · (plainAdvRand R nSrc m (prodVecPMF m ψ) (errorFreeIterRed J (cheapSamplerRed ψ ψ' μ D)) + 2 J ν^{nSrc}) + (L + β(θ - 1))^m / θ^{J + 1}`! -/
theorem cheap_sampler_closed_pmf (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (nSrc m J : ℕ) (ψ ψ' : PMF R) (μ : R → ℝ) (ν β L θ : ℝ)
    (hnu : nonUnitFrac R ≤ ν)
    (hβ : ∑ x : R, |(ψ' x).toReal - ∑ t : R, μ t * (ψ (x - t)).toReal| ≤ β)
    (hL : (∑ t : R, |μ t|) + β ≤ L)
    (hθ : 1 ≤ θ)
    (D : Matrix (Fin m) (Fin (nSrc + J)) R × (Fin m → R) → Bool) :
    plainAdv R (nSrc + J) m (prodVecPMF m ψ') D ≤
      L ^ m * (plainAdvRand R nSrc m (prodVecPMF m ψ)
          (errorFreeIterRed J (cheapSamplerRed ψ ψ' μ D)) +
        2 * (J : ℝ) * ν ^ nSrc) +
      (L + β * (θ - 1)) ^ m / θ ^ (J + 1) := by
  have h1 := cheap_sampler_signed_decomp_pmf R (nSrc + J) m J ψ ψ' μ β L θ hβ hL hθ D
  have h2 := error_free_samples_general_pmf R nSrc m J (prodVecPMF m ψ) (cheapSamplerRed ψ ψ' μ D)
  have hpowNu : (nonUnitFrac R) ^ nSrc ≤ ν ^ nSrc :=
    pow_le_pow_left₀ (nonUnitFrac_nonneg R) hnu nSrc
  have hLnn : 0 ≤ L := by
    have h1L := one_le_cheapL1Norm ψ ψ' μ
    have hsum : cheapL1Norm ψ ψ' μ = (∑ t : R, |μ t|) + ∑ x : R, |cheapTermWeight ψ ψ' μ (.inr x)| := by
      unfold cheapL1Norm; rw [Fintype.sum_sum_type]; rfl
    have hβ' : ∑ x : R, |cheapTermWeight ψ ψ' μ (.inr x)| ≤ β := hβ
    linarith [h1L, hsum, hβ', hL]
  have h2' :
      plainAdvRand R (nSrc + J) (m + J) (extendZeroPMF m J (prodVecPMF m ψ))
        (cheapSamplerRed ψ ψ' μ D) ≤
      plainAdvRand R nSrc m (prodVecPMF m ψ)
        (errorFreeIterRed J (cheapSamplerRed ψ ψ' μ D)) + 2 * (J : ℝ) * ν ^ nSrc := by
    have hmul : 2 * (J : ℝ) * (nonUnitFrac R) ^ nSrc ≤ 2 * (J : ℝ) * ν ^ nSrc :=
      mul_le_mul_of_nonneg_left hpowNu (by positivity)
    linarith
  exact le_trans h1 (add_le_add (mul_le_mul_of_nonneg_left h2' (pow_nonneg hLnn m)) le_rfl)

/-! ### 7c. Discrete Gaussian Tail Bound & Truncated Distribution Signed Decomposition -/

/-- Exact discrete Gaussian tail probability `Pr_{X ← D_{ℤ, σ}}[|X| > B]`:
`1 - (∑ k ∈ [-B, B], exp(-k² / (2σ²))) / (∑' k : ℤ, exp(-k² / (2σ²)))`. -/
def discreteGaussianTailProbReal (σ : ℝ) (B : ℕ) : ℝ :=
  1 - (∑ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2))) /
    (∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)))

/-- **Soundness of `LPNReductions.discreteGaussianTailUpper`**:
For EVERY `sigma : ℚ` with `0 < sigma`, EVERY tail-cut radius `B : ℕ`, and EVERY precision `prec : ℕ`:
  `discreteGaussianTailProbReal (sigma : ℝ) B ≤ (discreteGaussianTailUpper sigma B prec : ℝ)`!
Combines Poisson summation (`gaussian_integer_partition_ge_sqrt_two_pi_sigma`), exact geometric
decay `((B + 1 + n)² ≥ (B + 1)² + (2B + 3) n)`, and certified `Interval.expRat` / `sqrtTwoPi` bounds. -/
theorem discreteGaussianTailUpper_sound {sigma : ℚ} (hσ : 0 < sigma) (B prec : ℕ) :
    discreteGaussianTailProbReal (sigma : ℝ) B ≤ (discreteGaussianTailUpper sigma B prec : ℝ) := by
  have hσR : (0 : ℝ) < (sigma : ℝ) := by exact_mod_cast hσ
  obtain ⟨hSumZ, hPartZ, _⟩ := gaussian_integer_partition_ge_sqrt_two_pi_sigma hσR
  set w : ℤ → ℝ := fun k => Real.exp (-(k : ℝ) ^ 2 / (2 * (sigma : ℝ) ^ 2))
  set Z : ℝ := ∑' k : ℤ, w k
  have hZge1 : 1 ≤ Z := le_trans (le_max_left _ _) hPartZ
  have hZgeSqrt : Real.sqrt (2 * Real.pi) * (sigma : ℝ) ≤ Z := le_trans (le_max_right _ _) hPartZ
  have hZpos : 0 < Z := lt_of_lt_of_le zero_lt_one hZge1
  have htailLe1 : discreteGaussianTailProbReal (sigma : ℝ) B ≤ 1 := by
    unfold discreteGaussianTailProbReal
    have hnn : 0 ≤ (∑ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), w k) / Z :=
      div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hZpos.le
    linarith
  -- Step 1: Express `Z - ∑_{k ∈ [-B, B]} w k = 2 * ∑' n : ℕ, w (B + 1 + n)`!
  have hSumNat : Summable (fun n : ℕ => w (n : ℤ)) :=
    hSumZ.comp_injective Int.ofNat_injective
  have hSumTail : Summable (fun n : ℕ => w ((B + 1 + n : ℕ) : ℤ)) :=
    hSumNat.comp_injective (fun a b h => by omega)
  have hTailSplit : Z - ∑ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), w k =
      2 * ∑' n : ℕ, w ((B + 1 + n : ℕ) : ℤ) := by
    have hZint : Z = w 0 + 2 * ∑' n : ℕ, w ((n + 1 : ℕ) : ℤ) := by
      have hneg : Summable (fun n : ℕ => w (-((n + 1 : ℕ) : ℤ))) :=
        hSumZ.comp_injective (fun a b h => by omega)
      have heven : ∀ n : ℕ, w (-((n + 1 : ℕ) : ℤ)) = w ((n + 1 : ℕ) : ℤ) := by
        intro n; dsimp only [w]; congr 1; push_cast; ring
      have hneg' : Summable (fun n : ℕ => w (-(n + 1 : ℤ))) := by
        simpa [Nat.cast_add, Nat.cast_one] using hneg
      have hts := tsum_of_nat_of_neg_add_one (f := w) hSumNat hneg'
      rw [hSumNat.tsum_eq_zero_add] at hts
      have heven' : (∑' n : ℕ, w (-(n + 1 : ℤ))) = ∑' n : ℕ, w ((n + 1 : ℕ) : ℤ) := by
        refine tsum_congr fun n => ?_
        simpa [Nat.cast_add, Nat.cast_one] using heven n
      rw [heven'] at hts
      simp only [Nat.cast_zero] at hts
      dsimp only [Z]
      linarith
    have hIcc : ∑ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), w k =
        w 0 + 2 * ∑ j ∈ Finset.range B, w ((j + 1 : ℕ) : ℤ) := by
      have hcard : Finset.Icc (-(B : ℤ)) (B : ℤ) =
          ({0} ∪ (Finset.range B).image (fun j : ℕ => ((j + 1 : ℕ) : ℤ))) ∪
          (Finset.range B).image (fun j : ℕ => -((j + 1 : ℕ) : ℤ)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_range]
        constructor
        · intro ⟨hlo, hhi⟩
          rcases lt_trichotomy k 0 with hlt | rfl | hgt
          · right; refine ⟨(-k - 1).toNat, ?_, ?_⟩ <;> omega
          · left; left; rfl
          · left; right; refine ⟨(k - 1).toNat, ?_, ?_⟩ <;> omega
        · rintro ((rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) <;> omega
      have hd1 : Disjoint ({0} : Finset ℤ) ((Finset.range B).image (fun j : ℕ => ((j + 1 : ℕ) : ℤ))) := by
        rw [Finset.disjoint_singleton_left]; simp; omega
      have hd2 : Disjoint ({0} ∪ (Finset.range B).image (fun j : ℕ => ((j + 1 : ℕ) : ℤ)))
          ((Finset.range B).image (fun j : ℕ => -((j + 1 : ℕ) : ℤ))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_range] at hx1 hx2
        rcases hx2 with ⟨j₂, _, rfl⟩
        rcases hx1 with h0 | ⟨j₁, _, hEq⟩ <;> omega
      rw [hcard, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      rw [Finset.sum_image (fun a _ b _ h => by omega),
          Finset.sum_image (fun a _ b _ h => by omega)]
      have heven : ∑ j ∈ Finset.range B, w (-((j + 1 : ℕ) : ℤ)) =
          ∑ j ∈ Finset.range B, w ((j + 1 : ℕ) : ℤ) :=
        Finset.sum_congr rfl fun j _ => by dsimp only [w]; congr 1; push_cast; ring
      rw [heven]; ring
    have hshift :
        ∑' n : ℕ, w ((n + 1 : ℕ) : ℤ) =
        (∑ j ∈ Finset.range B, w ((j + 1 : ℕ) : ℤ)) +
        ∑' n : ℕ, w ((B + 1 + n : ℕ) : ℤ) := by
      have hpos : Summable (fun n : ℕ => w ((n + 1 : ℕ) : ℤ)) :=
        hSumNat.comp_injective (fun a b h => by omega)
      have h := (hpos.sum_add_tsum_nat_add B).symm
      simpa only [show ∀ n : ℕ, n + B + 1 = B + 1 + n from fun n => by omega] using h
    linarith
  -- Step 2: Geometric series bound `w (B + 1 + n) ≤ exp(-(B+1)²/(2σ²)) * r^n`!
  set twoSig2 : ℚ := 2 * sigma * sigma
  have h2sig2Qpos : (0 : ℚ) < twoSig2 := by dsimp only [twoSig2]; positivity
  have h2sig2R : (twoSig2 : ℝ) = 2 * (sigma : ℝ) ^ 2 := by
    dsimp only [twoSig2]; push_cast; ring
  set numExpRaw : ℚ := -(((B + 1) * (B + 1) : ℕ) : ℚ) / twoSig2
  set stepExpRaw : ℚ := -((2 * B + 3 : ℕ) : ℚ) / twoSig2
  set numExp : ℚ := max (-1000000) numExpRaw
  set stepExp : ℚ := max (-1000000) stepExpRaw
  have hnumRawLe : numExpRaw ≤ numExp := le_max_right _ _
  have hstepRawLe : stepExpRaw ≤ stepExp := le_max_right _ _
  have hnumAbs : |(numExp : ℝ)| ≤ 1000000 := by
    have hrawNonpos : numExpRaw ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) h2sig2Qpos.le
    have hlo : (-1000000 : ℚ) ≤ numExp := le_max_left _ _
    have hhi : numExp ≤ 1000000 := le_trans (max_le (by norm_num) hrawNonpos) (by norm_num)
    rw [abs_le]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hstepAbs : |(stepExp : ℝ)| ≤ 1000000 := by
    have hrawNonpos : stepExpRaw ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) h2sig2Qpos.le
    have hlo : (-1000000 : ℚ) ≤ stepExp := le_max_left _ _
    have hhi : stepExp ≤ 1000000 := le_trans (max_le (by norm_num) hrawNonpos) (by norm_num)
    rw [abs_le]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have htail0C : (Interval.expRat numExp prec).Contains (Real.exp (numExp : ℝ)) :=
    Interval.expRat_contains numExp hnumAbs prec
  have hrIC : (Interval.expRat stepExp prec).Contains (Real.exp (stepExp : ℝ)) :=
    Interval.expRat_contains stepExp hstepAbs prec
  unfold discreteGaussianTailUpper
  have hnotLe0 : ¬ sigma ≤ 0 := not_le.mpr hσ
  rw [ite_eq_right hnotLe0]
  dsimp only
  -- Handle early-exit guards returning `1`:
  by_cases hrGe1 : (Interval.expRat stepExp prec).hi ≥ 1
  · rw [ite_eq_left hrGe1]; simpa using htailLe1
  · rw [ite_eq_right hrGe1]
    set denom := Interval.mulRound
      (Interval.sub (Interval.point 1) (Interval.expRat stepExp prec))
      (Interval.mulRound Interval.sqrtTwoPi (Interval.point sigma) prec) prec
    by_cases hdenLe0 : denom.lo ≤ 0
    · rw [ite_eq_left hdenLe0]; simpa using htailLe1
    · rw [ite_eq_right hdenLe0]
      have hdenPos : (0 : ℚ) < denom.lo := lt_of_not_ge hdenLe0
      have hrExpLt1 : Real.exp (stepExp : ℝ) < 1 := by
        have hlt1 : ((Interval.expRat stepExp prec).hi : ℝ) < 1 := by
          exact_mod_cast (lt_of_not_ge hrGe1)
        exact lt_of_le_of_lt hrIC.2 hlt1
      have hgeomSum :
          ∑' n : ℕ, w ((B + 1 + n : ℕ) : ℤ) ≤
          Real.exp (numExp : ℝ) / (1 - Real.exp (stepExp : ℝ)) := by
        have hpt : ∀ n : ℕ, w ((B + 1 + n : ℕ) : ℤ) ≤
            Real.exp (numExp : ℝ) * (Real.exp (stepExp : ℝ)) ^ n := by
          intro n
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h1 : (numExpRaw : ℝ) ≤ (numExp : ℝ) := by exact_mod_cast hnumRawLe
          have h2 : (stepExpRaw : ℝ) ≤ (stepExp : ℝ) := by exact_mod_cast hstepRawLe
          have hquad : -(((B + 1 + n : ℕ) : ℝ) ^ 2) / (2 * (sigma : ℝ) ^ 2) ≤
              (numExpRaw : ℝ) + (n : ℝ) * (stepExpRaw : ℝ) := by
            dsimp only [numExpRaw, stepExpRaw]
            push_cast
            rw [h2sig2R]
            rw [mul_div_assoc', ← add_div]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have hnSq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
              cases n with
              | zero => simp
              | succ k =>
                have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
                nlinarith
            nlinarith
          have hmul2 : (n : ℝ) * (stepExpRaw : ℝ) ≤ (n : ℝ) * (stepExp : ℝ) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
          push_cast at hquad ⊢
          linarith
        have hsumGeom : Summable (fun n : ℕ => Real.exp (numExp : ℝ) * (Real.exp (stepExp : ℝ)) ^ n) :=
          (summable_geometric_of_lt_one (Real.exp_pos _).le hrExpLt1).mul_left _
        calc ∑' n : ℕ, w ((B + 1 + n : ℕ) : ℤ)
            ≤ ∑' n : ℕ, Real.exp (numExp : ℝ) * (Real.exp (stepExp : ℝ)) ^ n :=
              hSumTail.tsum_le_tsum hpt hsumGeom
          _ = Real.exp (numExp : ℝ) * (1 - Real.exp (stepExp : ℝ))⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hrExpLt1]
          _ = Real.exp (numExp : ℝ) / (1 - Real.exp (stepExp : ℝ)) := by rw [div_eq_mul_inv]
      have hprobBound :
          discreteGaussianTailProbReal (sigma : ℝ) B ≤
          (2 * Real.exp (numExp : ℝ)) /
            ((1 - Real.exp (stepExp : ℝ)) * (Real.sqrt (2 * Real.pi) * (sigma : ℝ))) := by
        unfold discreteGaussianTailProbReal
        have hrew : 1 - (∑ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), w k) / Z =
            (Z - ∑ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), w k) / Z := by
          field_simp [hZpos.ne']
        rw [hrew, hTailSplit]
        calc (2 * ∑' n : ℕ, w ((B + 1 + n : ℕ) : ℤ)) / Z
            ≤ (2 * (Real.exp (numExp : ℝ) / (1 - Real.exp (stepExp : ℝ)))) / Z :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgeomSum (by norm_num)) hZpos.le
          _ = (2 * Real.exp (numExp : ℝ)) / ((1 - Real.exp (stepExp : ℝ)) * Z) := by
              rw [mul_div_assoc', div_div]
          _ ≤ (2 * Real.exp (numExp : ℝ)) /
                ((1 - Real.exp (stepExp : ℝ)) * (Real.sqrt (2 * Real.pi) * (sigma : ℝ))) := by
              refine div_le_div_of_nonneg_left (by positivity)
                (mul_pos (by linarith) (by positivity))
                (mul_le_mul_of_nonneg_left hZgeSqrt (by linarith))
      have hnumC : (Interval.scaleNonneg 2 (Interval.expRat numExp prec)).Contains
          (2 * Real.exp (numExp : ℝ)) := by
        simpa using htail0C.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
      have hdenC : denom.Contains ((1 - Real.exp (stepExp : ℝ)) * (Real.sqrt (2 * Real.pi) * (sigma : ℝ))) := by
        simpa [denom] using ((point_contains 1).sub hrIC).mulRound
          (Interval.sqrtTwoPi_contains.mulRound (point_contains sigma) prec) prec
      have hdivC := hnumC.divPos hdenC hdenPos prec
      have hminCast : ((min 1 (Interval.divPos (Interval.scaleNonneg 2 (Interval.expRat numExp prec)) denom prec).hi : ℚ) : ℝ) =
          min (1 : ℝ) ((Interval.divPos (Interval.scaleNonneg 2 (Interval.expRat numExp prec)) denom prec).hi : ℝ) := by
        push_cast; rfl
      rw [hminCast]
      exact le_min htailLe1 (le_trans hprobBound hdivC.2)

/-- Tail mass `δ = ∑_{x ∉ S} ψ(x)` of a finite-ring distribution `ψ` outside `S : Finset R`. -/
def truncatedTailMass {R : Type*} [Fintype R] [DecidableEq R] (ψ : PMF R) (S : Finset R) : ℝ :=
  ∑ x : R, if x ∉ S then (ψ x).toReal else 0

theorem truncatedTailMass_nonneg {R : Type*} [Fintype R] [DecidableEq R] (ψ : PMF R) (S : Finset R) :
    0 ≤ truncatedTailMass ψ S :=
  Finset.sum_nonneg fun x _ => by
    by_cases hx : x ∉ S
    · simp only [hx]; exact pmf_toReal_nonneg _ _
    · simp only [hx]; exact le_rfl

/-- Conditioned / truncated `PMF` supported on `S : Finset R` whenever `truncatedTailMass ψ S < 1`:
`ψ'(x) = ψ(x) / (1 - δ)` for `x ∈ S` and `0` otherwise. -/
def truncatedPMF {R : Type*} [Fintype R] [DecidableEq R] (ψ : PMF R) (S : Finset R)
    (hδ : truncatedTailMass ψ S < 1) : PMF R :=
  let δ := truncatedTailMass ψ S
  PMF.ofFintype (fun x => if x ∈ S then ENNReal.ofReal ((ψ x).toReal / (1 - δ)) else 0) <| by
    have h1mPos : 0 < 1 - δ := by linarith
    have hsumIn : (∑ x : R, if x ∈ S then (ψ x).toReal else 0) = 1 - δ := by
      have htot := pmf_sum_toReal_eq_one ψ
      have hsplit : (∑ x : R, (ψ x).toReal) =
          (∑ x : R, if x ∈ S then (ψ x).toReal else 0) +
          (∑ x : R, if x ∉ S then (ψ x).toReal else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ S <;> simp [hx]
      dsimp only [δ, truncatedTailMass] at *; linarith
    have hcast :
        (∑ x : R, if x ∈ S then ENNReal.ofReal ((ψ x).toReal / (1 - δ)) else 0) =
        ∑ x : R, ENNReal.ofReal (if x ∈ S then (ψ x).toReal / (1 - δ) else 0) :=
      Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ S <;> simp [hx]
    rw [hcast, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => by
      split_ifs
      · exact div_nonneg (pmf_toReal_nonneg _ _) h1mPos.le
      · exact le_rfl)]
    have hdivSum :
        (∑ x : R, if x ∈ S then (ψ x).toReal / (1 - δ) else 0) =
        (∑ x : R, if x ∈ S then (ψ x).toReal else 0) / (1 - δ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ S <;> simp [hx]
    rw [hdivSum, hsumIn, div_self h1mPos.ne', ENNReal.ofReal_one]

/-- **Truncated-Distribution Signed-Shift Decomposition (`000063` §6.4)**:
For ANY finite commutative ring `R`, ANY distribution `ψ : PMF R`, ANY support `S : Finset R`
with tail mass `δ = truncatedTailMass ψ S ≤ δ_ub < 1`, setting `ψ' = truncatedPMF ψ S _` and
`μ = Pi.single 0 (1 / (1 - δ))` discharges BOTH signed-decomposition bounds for `CheapSampler`:
1. `∑ x, |(ψ' x).toReal - ∑ t, μ t * (ψ (x - t)).toReal| ≤ δ_ub / (1 - δ_ub)` (discharging `hβ`),
2. `(∑ t, |μ t|) + δ_ub / (1 - δ_ub) ≤ (1 + δ_ub) / (1 - δ_ub)` (discharging `hL`)! -/
theorem truncated_distribution_signed_decomp {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (ψ : PMF R) (S : Finset R) {δ_ub : ℝ}
    (hδ_le : truncatedTailMass ψ S ≤ δ_ub) (hδ_lt1 : δ_ub < 1) :
    let δ := truncatedTailMass ψ S
    let ψ' := truncatedPMF ψ S (lt_of_le_of_lt hδ_le hδ_lt1)
    let μ : R → ℝ := Pi.single 0 (1 / (1 - δ))
    (∑ x : R, |(ψ' x).toReal - ∑ t : R, μ t * (ψ (x - t)).toReal|) ≤ δ_ub / (1 - δ_ub) ∧
    (∑ t : R, |μ t|) + δ_ub / (1 - δ_ub) ≤ (1 + δ_ub) / (1 - δ_ub) := by
  intro δ ψ' μ
  have hδnn : 0 ≤ δ := truncatedTailMass_nonneg ψ S
  have hδlt1 : δ < 1 := lt_of_le_of_lt hδ_le hδ_lt1
  have h1mPos : 0 < 1 - δ := by linarith
  have h1mUbPos : 0 < 1 - δ_ub := by linarith
  have hconv : ∀ x : R, (∑ t : R, μ t * (ψ (x - t)).toReal) = (ψ x).toReal / (1 - δ) := by
    intro x
    rw [Finset.sum_eq_single (0 : R)]
    · simp [μ, div_eq_mul_inv, mul_comm]
    · intro t _ ht; simp [μ, Pi.single_eq_of_ne ht]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have hremEq :
      (∑ x : R, |(ψ' x).toReal - ∑ t : R, μ t * (ψ (x - t)).toReal|) = δ / (1 - δ) := by
    have hpt : ∀ x : R,
        |(ψ' x).toReal - ∑ t : R, μ t * (ψ (x - t)).toReal| =
        if x ∉ S then (ψ x).toReal / (1 - δ) else 0 := by
      intro x
      rw [hconv x]
      by_cases hx : x ∈ S
      · have hψ' : (ψ' x).toReal = (ψ x).toReal / (1 - δ) := by
          simp only [ψ', truncatedPMF, PMF.ofFintype_apply, ite_eq_left hx]
          exact ENNReal.toReal_ofReal (div_nonneg (pmf_toReal_nonneg _ _) h1mPos.le)
        simp [hx, hψ']
      · have hψ' : (ψ' x).toReal = 0 := by
          simp only [ψ', truncatedPMF, PMF.ofFintype_apply, ite_eq_right hx, ENNReal.toReal_zero]
        rw [hψ', ite_eq_left hx, zero_sub, abs_neg,
          abs_of_nonneg (div_nonneg (pmf_toReal_nonneg _ _) h1mPos.le)]
    simp_rw [hpt]
    have hsum : (∑ x : R, if x ∉ S then (ψ x).toReal / (1 - δ) else 0) =
        (∑ x : R, if x ∉ S then (ψ x).toReal else 0) / (1 - δ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by by_cases hx : x ∉ S <;> simp [hx]
    exact hsum
  have hmuL1 : (∑ t : R, |μ t|) = 1 / (1 - δ) := by
    rw [Finset.sum_eq_single (0 : R)]
    · simp only [μ, Pi.single_eq_same, abs_of_pos (div_pos zero_lt_one h1mPos)]
    · intro t _ ht; simp [μ, Pi.single_eq_of_ne ht]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have hmono1 : 1 / (1 - δ) ≤ 1 / (1 - δ_ub) :=
    one_div_le_one_div_of_le h1mUbPos (by linarith)
  have hmonoβ : δ / (1 - δ) ≤ δ_ub / (1 - δ_ub) := by
    rw [div_le_div_iff₀ h1mPos h1mUbPos]
    nlinarith
  constructor
  · rw [hremEq]; exact hmonoβ
  · rw [hmuL1]
    have heq : 1 / (1 - δ_ub) + δ_ub / (1 - δ_ub) = (1 + δ_ub) / (1 - δ_ub) := by ring
    linarith

/-! ### 8. Certified Interval-Soundness Theorems for `LPNReductions.lean` -/

private theorem two_rpow_log2_eq {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ (Real.log x / Real.log 2) = x := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [mul_div_cancel₀ _ hln2, Real.exp_log hx]

private theorem two_rpow_neg_log2_le {x : ℝ} {q : ℚ} (hx : 0 < x)
    (h : Real.log x / Real.log 2 ≤ (q : ℝ)) :
    x ≤ (2 : ℝ) ^ (q : ℝ) := by
  calc x = (2 : ℝ) ^ (Real.log x / Real.log 2) := (two_rpow_log2_eq hx).symm
    _ ≤ (2 : ℝ) ^ (q : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private theorem ofNat_lo_pos {k : ℕ} (hk : 0 < k) : (0 : ℚ) < (Interval.ofNat k).lo := by
  simp only [Interval.ofNat, Interval.point]
  exact_mod_cast hk

private theorem pow_eq_two_rpow_log2 {x : ℝ} (hx : 0 < x) (k : ℕ) :
    x ^ k = (2 : ℝ) ^ ((k : ℝ) * (Real.log x / Real.log 2)) := by
  conv_lhs => rw [← two_rpow_log2_eq hx]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

private theorem log2AddReal_two_rpow_sum (a b : ℝ) :
    (2 : ℝ) ^ a + (2 : ℝ) ^ b = (2 : ℝ) ^ (log2AddReal a b) := by
  unfold log2AddReal
  have hpos : 0 < (2 : ℝ) ^ a + (2 : ℝ) ^ b := by positivity
  exact (two_rpow_log2_eq hpos).symm

/-- Soundness of `LPNReductions.localRingOverheadLog2`: for any `rho ≥ 2`, encloses
`log₂(ρ^{-n} / (ρ - 1)) = -(n · log₂ ρ + log₂(ρ - 1))`. -/
theorem localRingOverheadLog2_contains {n rho prec : ℕ} (hrho : 2 ≤ rho) :
    (localRingOverheadLog2 n rho prec).Contains
      (Real.log ((rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1)) / Real.log 2) := by
  unfold localRingOverheadLog2
  rw [ite_eq_right (by omega : ¬ rho < 2)]
  have hrhoPos : (0 : ℝ) < (rho : ℝ) := by positivity
  have hrhoM1Pos : (0 : ℝ) < (rho : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hrho
    linarith
  have h1 : (Interval.log2 (Interval.ofNat rho) prec).Contains (Real.log (rho : ℝ) / Real.log 2) :=
    (ofNat_contains rho).log2 (ofNat_lo_pos (by omega)) prec
  have h2 : (Interval.log2 (Interval.ofNat (rho - 1)) prec).Contains
      (Real.log ((rho - 1 : ℕ) : ℝ) / Real.log 2) :=
    (ofNat_contains (rho - 1)).log2 (ofNat_lo_pos (by omega)) prec
  have hcastM1 : ((rho - 1 : ℕ) : ℝ) = (rho : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ rho), Nat.cast_one]
  rw [hcastM1] at h2
  have hcomb := ((h1.scaleNonneg (Nat.cast_nonneg n)).add h2).neg
  have hlogEq :
      Real.log ((rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1)) / Real.log 2 =
      -(((n : ℚ) : ℝ) * (Real.log (rho : ℝ) / Real.log 2) + Real.log ((rho : ℝ) - 1) / Real.log 2) := by
    rw [Real.log_div (zpow_ne_zero _ hrhoPos.ne') hrhoM1Pos.ne', Real.log_zpow]
    simp only [Int.cast_neg, Int.cast_natCast, Rat.cast_natCast]
    ring
  rw [hlogEq]
  exact hcomb

/-- Soundness of `LPNReductions.errorFreeSampleOverheadLog2` (local-ring case `rho ≥ 2`, on `nSrc`). -/
theorem errorFreeSampleOverheadLog2_sound {nSrc j rho prec : ℕ} (hrho : 2 ≤ rho) :
    (rho : ℝ) ^ (-(nSrc : ℤ)) / ((rho : ℝ) - 1) ≤
      (2 : ℝ) ^ ((errorFreeSampleOverheadLog2 nSrc j rho prec).hi : ℝ) := by
  unfold errorFreeSampleOverheadLog2
  rw [ite_eq_left hrho]
  have hcont := localRingOverheadLog2_contains (n := nSrc) (prec := prec) hrho
  have hpos : 0 < (rho : ℝ) ^ (-(nSrc : ℤ)) / ((rho : ℝ) - 1) := by
    have hrhoPos : (0 : ℝ) < (rho : ℝ) := by positivity
    have hrhoM1 : (0 : ℝ) < (rho : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hrho
      linarith
    exact div_pos (zpow_pos hrhoPos _) hrhoM1
  exact two_rpow_neg_log2_le hpos hcont.2

/-- Soundness of `LPNReductions.errorFreeSampleOverheadLog2` (general-ring fallback `rho < 2, j ≥ 1`,
at `ν = 1/2` on `nSrc`): `2 j · (1/2)^{nSrc} ≤ 2^{(errorFreeSampleOverheadLog2 nSrc j rho prec).hi}`! -/
theorem errorFreeSampleOverheadLog2_fallback_sound {nSrc j rho prec : ℕ}
    (hrho : rho < 2) (hj1 : 1 ≤ j) :
    2 * (j : ℝ) * (1 / 2 : ℝ) ^ nSrc ≤
      (2 : ℝ) ^ ((errorFreeSampleOverheadLog2 nSrc j rho prec).hi : ℝ) := by
  unfold errorFreeSampleOverheadLog2
  rw [ite_eq_right (by omega : ¬ rho ≥ 2), ite_eq_left hj1]
  have h1 : (Interval.log2 (Interval.ofNat (2 * j)) prec).Contains
      (Real.log ((2 * j : ℕ) : ℝ) / Real.log 2) :=
    (ofNat_contains (2 * j)).log2 (ofNat_lo_pos (by omega)) prec
  have hcomb := h1.sub (ofNat_contains nSrc)
  have hpos : 0 < 2 * (j : ℝ) * (1 / 2 : ℝ) ^ nSrc := by positivity
  have hlogEq :
      Real.log (2 * (j : ℝ) * (1 / 2 : ℝ) ^ nSrc) / Real.log 2 =
      Real.log ((2 * j : ℕ) : ℝ) / Real.log 2 - (nSrc : ℝ) := by
    have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have h2jPos : (0 : ℝ) < 2 * (j : ℝ) := by positivity
    rw [Real.log_mul h2jPos.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]
    push_cast
    field_simp [hln2]; ring
  rw [← hlogEq] at hcomb
  exact two_rpow_neg_log2_le hpos hcomb.2

/-- Soundness of `LPNReductions.errorFreeSampleGeneralOverheadLog2` (`000063` Lemma 6.2(b) on `nSrc`). -/
theorem errorFreeSampleGeneralOverheadLog2_contains {nSrc j prec : ℕ} {nu : ℚ}
    (hj1 : 1 ≤ j) (hnu : 0 < nu) :
    (errorFreeSampleGeneralOverheadLog2 nSrc j nu prec).Contains
      (Real.log (2 * (j : ℝ) * (nu : ℝ) ^ nSrc) / Real.log 2) := by
  unfold errorFreeSampleGeneralOverheadLog2
  have hcond : ¬ (j == 0 || nu ≤ 0) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]
    exact ⟨by omega, not_le.mpr hnu⟩
  rw [ite_eq_right hcond]
  have hnuR : (0 : ℝ) < (nu : ℝ) := by exact_mod_cast hnu
  have h1 : (Interval.log2 (Interval.ofNat (2 * j)) prec).Contains
      (Real.log ((2 * j : ℕ) : ℝ) / Real.log 2) :=
    (ofNat_contains (2 * j)).log2 (ofNat_lo_pos (by omega)) prec
  have h2 : (Interval.log2 (Interval.point nu) prec).Contains (Real.log (nu : ℝ) / Real.log 2) :=
    (point_contains nu).log2 hnu prec
  have hcomb := h1.add (h2.scaleNonneg (Nat.cast_nonneg nSrc))
  have hlogEq :
      Real.log (2 * (j : ℝ) * (nu : ℝ) ^ nSrc) / Real.log 2 =
      Real.log ((2 * j : ℕ) : ℝ) / Real.log 2 +
        ((nSrc : ℚ) : ℝ) * (Real.log (nu : ℝ) / Real.log 2) := by
    have h2jPos : (0 : ℝ) < 2 * (j : ℝ) := by positivity
    rw [Real.log_mul h2jPos.ne' (pow_ne_zero _ hnuR.ne'), Real.log_pow]
    push_cast
    ring
  rw [hlogEq]
  exact hcomb

/-- **Certified Soundness of `LPNReductions.certifyPrimalToDualSecurity` (`000063` Thm 4.4)**:
Whenever `certifyPrimalToDualSecurity srcBits targetBits n r rho prec = true`, any advantage
satisfying `Adv_dual ≤ 1.001 · ε + ρ^{-n} / (ρ - 1)` with `ε ≤ 2^{-srcBits}` satisfies
`Adv_dual ≤ 2^{-targetBits}`! -/
theorem certifyPrimalToDualSecurity_sound {srcBits targetBits : ℚ} {n r rho prec : ℕ}
    {ε advDual : ℝ}
    (hcert : certifyPrimalToDualSecurity srcBits targetBits n r rho prec = true)
    (hε : ε ≤ (2 : ℝ) ^ (-(srcBits : ℝ)))
    (hRed : advDual ≤ (1001 / 1000 : ℝ) * ε + (rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1)) :
    advDual ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  unfold certifyPrimalToDualSecurity at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨hr11, hrho2⟩, hle⟩
  unfold translatePrimalToDualBits at hle
  have hcond : ¬ (r < 11 || rho < 2) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
  rw [ite_eq_right hcond] at hle
  have hmult : (Interval.log2 (Interval.point (1001 / 1000)) prec).Contains
      (Real.log (1001 / 1000 : ℝ) / Real.log 2) := by
    have h := (point_contains (1001 / 1000 : ℚ)).log2 (by simp [Interval.point]) prec
    simpa using h
  have ht1 : (Interval.sub (Interval.log2 (Interval.point (1001 / 1000)) prec)
      (Interval.point srcBits)).Contains (Real.log (1001 / 1000 : ℝ) / Real.log 2 - (srcBits : ℝ)) :=
    hmult.sub (point_contains srcBits)
  have ht2 := localRingOverheadLog2_contains (n := n) (prec := prec) hrho2
  have hsum := log2Add_contains ht1 ht2 prec
  have hterm1 : (1001 / 1000 : ℝ) * ε ≤
      (2 : ℝ) ^ (Real.log (1001 / 1000 : ℝ) / Real.log 2 - (srcBits : ℝ)) := by
    calc (1001 / 1000 : ℝ) * ε
        ≤ (1001 / 1000 : ℝ) * (2 : ℝ) ^ (-(srcBits : ℝ)) :=
          mul_le_mul_of_nonneg_left hε (by norm_num)
      _ = (2 : ℝ) ^ (Real.log (1001 / 1000 : ℝ) / Real.log 2) * (2 : ℝ) ^ (-(srcBits : ℝ)) := by
          rw [two_rpow_log2_eq (by norm_num)]
      _ = (2 : ℝ) ^ (Real.log (1001 / 1000 : ℝ) / Real.log 2 - (srcBits : ℝ)) := by
          rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
  have hterm2 : (rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1) =
      (2 : ℝ) ^ (Real.log ((rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1)) / Real.log 2) := by
    have hpos : 0 < (rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hrho2
      exact div_pos (zpow_pos (by linarith) _) (by linarith)
    exact (two_rpow_log2_eq hpos).symm
  have hleR : (targetBits : ℝ) ≤ -((RedCostModel.log2Add
      (Interval.sub (Interval.log2 (Interval.point (1001 / 1000)) prec) (Interval.point srcBits))
      (localRingOverheadLog2 n rho prec) prec).hi : ℝ) := by exact_mod_cast hle
  calc advDual
      ≤ (2 : ℝ) ^ (Real.log (1001 / 1000 : ℝ) / Real.log 2 - (srcBits : ℝ)) +
        (2 : ℝ) ^ (Real.log ((rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1)) / Real.log 2) := by
        rw [← hterm2]; linarith
    _ = (2 : ℝ) ^ (log2AddReal (Real.log (1001 / 1000 : ℝ) / Real.log 2 - (srcBits : ℝ))
          (Real.log ((rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1)) / Real.log 2)) :=
        log2AddReal_two_rpow_sum _ _
    _ ≤ (2 : ℝ) ^ ((RedCostModel.log2Add
          (Interval.sub (Interval.log2 (Interval.point (1001 / 1000)) prec) (Interval.point srcBits))
          (localRingOverheadLog2 n rho prec) prec).hi : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hsum.2
    _ ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Single-Branch Soundness of `LPNReductions.certifyHybridFromLWE` (`000063` Thm 6.1(a))**:
Requires ONLY the LWE bound `hLWE` and `hRedLWE` — ZERO LPN hypothesis! -/
theorem certifyHybridFromLWE_sound {lweBits targetBits : ℚ} {ε_LWE advHybrid : ℝ}
    (hcert : certifyHybridFromLWE lweBits targetBits = true)
    (hLWE : ε_LWE ≤ (2 : ℝ) ^ (-(lweBits : ℝ)))
    (hRedLWE : advHybrid ≤ ε_LWE) :
    advHybrid ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  unfold certifyHybridFromLWE translateHybridFromLWEBits at hcert
  simp only [decide_eq_true_eq] at hcert
  have hleR : (targetBits : ℝ) ≤ (lweBits : ℝ) := by exact_mod_cast hcert
  calc advHybrid ≤ ε_LWE := hRedLWE
    _ ≤ (2 : ℝ) ^ (-(lweBits : ℝ)) := hLWE
    _ ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Single-Branch Soundness of `LPNReductions.certifyHybridFromLPN` (`000063` Thm 6.1(b) & `LWYY24` Thm 5)**:
Requires ONLY the binary-LPN bound `hLPN` and `hRedLPN` — ZERO LWE hypothesis! -/
theorem certifyHybridFromLPN_sound {lpnBits targetBits : ℚ} {kBits prec : ℕ}
    {ε_LPN advHybrid : ℝ}
    (hcert : certifyHybridFromLPN lpnBits targetBits kBits prec = true)
    (hLPN : ε_LPN ≤ (2 : ℝ) ^ (-(lpnBits : ℝ)))
    (hRedLPN : advHybrid ≤ (kBits : ℝ) * ε_LPN) :
    advHybrid ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  unfold certifyHybridFromLPN translateHybridFromLPNBits at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨hk1, hle⟩
  have hkNe0 : (kBits == 0) = false := beq_false_of_ne (by omega)
  simp only [hkNe0, Bool.false_eq_true, ↓reduceIte] at hle
  have hlogK := (ofNat_contains kBits).log2 (ofNat_lo_pos (by omega)) prec
  have hkPos : (0 : ℝ) < (kBits : ℝ) := by positivity
  have hkLe : (kBits : ℝ) ≤ (2 : ℝ) ^ ((Interval.log2 (Interval.ofNat kBits) prec).hi : ℝ) :=
    two_rpow_neg_log2_le hkPos hlogK.2
  have hleR : (targetBits : ℝ) ≤ (lpnBits : ℝ) - ((Interval.log2 (Interval.ofNat kBits) prec).hi : ℝ) := by
    exact_mod_cast hle
  calc advHybrid ≤ (kBits : ℝ) * ε_LPN := hRedLPN
    _ ≤ (kBits : ℝ) * (2 : ℝ) ^ (-(lpnBits : ℝ)) :=
        mul_le_mul_of_nonneg_left hLPN hkPos.le
    _ ≤ (2 : ℝ) ^ ((Interval.log2 (Interval.ofNat kBits) prec).hi : ℝ) * (2 : ℝ) ^ (-(lpnBits : ℝ)) :=
        mul_le_mul_of_nonneg_right hkLe (by positivity)
    _ = (2 : ℝ) ^ (((Interval.log2 (Interval.ofNat kBits) prec).hi : ℝ) - (lpnBits : ℝ)) := by
        rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
    _ ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **True Hedged Disjunction Soundness of `LPNReductions.certifyHybridLWELPNHedged` (`000063` Thm 6.1)**:
Whenever `certifyHybridLWELPNHedged lweBits lpnBits targetBits kBits prec = true`, if **EITHER**
LWE is secure (`advHyb ≤ ε_LWE ∧ ε_LWE ≤ 2^{-lweBits}`) **OR** binary LPN is secure
(`advHyb ≤ kBits · ε_LPN ∧ ε_LPN ≤ 2^{-lpnBits}`), then `advHyb ≤ 2^{-targetBits}`! -/
theorem certifyHybridLWELPNHedged_sound {lweBits lpnBits targetBits : ℚ} {kBits prec : ℕ}
    {ε_LWE ε_LPN advHyb : ℝ}
    (hcert : certifyHybridLWELPNHedged lweBits lpnBits targetBits kBits prec = true)
    (hDisj : (advHyb ≤ ε_LWE ∧ ε_LWE ≤ (2 : ℝ) ^ (-(lweBits : ℝ))) ∨
             (advHyb ≤ (kBits : ℝ) * ε_LPN ∧ ε_LPN ≤ (2 : ℝ) ^ (-(lpnBits : ℝ)))) :
    advHyb ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  unfold certifyHybridLWELPNHedged at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hDisj with ⟨hRedLWE, hLWE⟩ | ⟨hRedLPN, hLPN⟩
  · exact certifyHybridFromLWE_sound hcert.1 hLWE hRedLWE
  · exact certifyHybridFromLPN_sound hcert.2 hLPN hRedLPN

/-- **End-to-End Finite-PMF True-Hedged Hybrid LWE+LPN Security Theorem (`000063` Thm 6.1)**:
Composes `hybrid_lwe_lpn_from_lwe_pmf`, `hybrid_lwe_lpn_from_lpn_pmf`, and
`certifyHybridLWELPNHedged_sound`: if **EITHER** the LWE reduction has advantage `≤ 2^{-lweBits}`
**OR** every binary-LPN bit-plane reduction has advantage `≤ 2^{-lpnBits}`, then the Hybrid
LWE+LPN instance over `ZMod (w * 2 ^ kBits)` has advantage `≤ 2^{-targetBits}`! -/
theorem hybrid_lwe_lpn_hedged_pmf_security {w kBits n m prec : ℕ} [NeZero w] [NeZero (w * 2 ^ kBits)]
    {lweBits lpnBits targetBits : ℚ}
    (hw : 0 < w) (a : ℤ)
    (χ₂ : PMF (Fin m → ZMod 2))
    (D : Matrix (Fin m) (Fin n) (ZMod (w * 2 ^ kBits)) × (Fin m → ZMod (w * 2 ^ kBits)) → Bool)
    (hcert : certifyHybridLWELPNHedged lweBits lpnBits targetBits kBits prec = true)
    (hDisj :
      plainAdvRand (ZMod (w * 2 ^ kBits)) n m
        (prodVecPMF m (uniformIntervalPMF w (w * 2 ^ kBits) a))
        (hybridFromLWERed (sparseLayerErrPMF w kBits χ₂ kBits) D) ≤ (2 : ℝ) ^ (-(lweBits : ℝ)) ∨
      ∀ j : Fin kBits,
        plainAdvRand (ZMod 2) n m χ₂ (hybridFromLPNStepRed w kBits a χ₂ j D) ≤
          (2 : ℝ) ^ (-(lpnBits : ℝ))) :
    plainAdv (ZMod (w * 2 ^ kBits)) n m
      (addPMF (prodVecPMF m (uniformIntervalPMF w (w * 2 ^ kBits) a))
        (sparseLayerErrPMF w kBits χ₂ kBits)) D ≤
      (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  have hkPos : 0 < kBits := by
    unfold certifyHybridLWELPNHedged certifyHybridFromLPN at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    omega
  refine certifyHybridLWELPNHedged_sound
    (ε_LWE := (2 : ℝ) ^ (-(lweBits : ℝ)))
    (ε_LPN := (2 : ℝ) ^ (-(lpnBits : ℝ))) hcert ?_
  rcases hDisj with hLWE | hLPN
  · left
    refine ⟨?_, le_rfl⟩
    rw [hybrid_lwe_lpn_from_lwe_pmf]
    exact hLWE
  · right
    refine ⟨?_, le_rfl⟩
    calc plainAdv (ZMod (w * 2 ^ kBits)) n m
          (addPMF (prodVecPMF m (uniformIntervalPMF w (w * 2 ^ kBits) a))
            (sparseLayerErrPMF w kBits χ₂ kBits)) D
        ≤ ∑ j : Fin kBits,
            plainAdvRand (ZMod 2) n m χ₂ (hybridFromLPNStepRed w kBits a χ₂ j D) :=
          hybrid_lwe_lpn_from_lpn_pmf hw hkPos a χ₂ D
      _ ≤ ∑ _j : Fin kBits, (2 : ℝ) ^ (-(lpnBits : ℝ)) :=
          Finset.sum_le_sum fun j _ => hLPN j
      _ = (kBits : ℝ) * (2 : ℝ) ^ (-(lpnBits : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]

/-- **Certified Soundness of `LPNReductions.certifyHybridLWELPNSecurity` (`000063` Thm 6.1 & `LWYY24` Thm 5)**:
Whenever `certifyHybridLWELPNSecurity lweBits lpnBits targetBits kBits prec = true`, if an
adversary satisfies BOTH the LWE reduction bound `advHybrid ≤ ε_LWE ≤ 2^{-lweBits}` AND the
binary-LPN reduction bound `advHybrid ≤ kBits · ε_LPN ≤ kBits · 2^{-lpnBits}`, then
`advHybrid ≤ 2^{-targetBits}`! -/
theorem certifyHybridLWELPNSecurity_sound {lweBits lpnBits targetBits : ℚ} {kBits prec : ℕ}
    {ε_LWE ε_LPN advHybrid : ℝ}
    (hcert : certifyHybridLWELPNSecurity lweBits lpnBits targetBits kBits prec = true)
    (hLWE : ε_LWE ≤ (2 : ℝ) ^ (-(lweBits : ℝ)))
    (hLPN : ε_LPN ≤ (2 : ℝ) ^ (-(lpnBits : ℝ)))
    (hRedLWE : advHybrid ≤ ε_LWE)
    (hRedLPN : advHybrid ≤ (kBits : ℝ) * ε_LPN) :
    advHybrid ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  unfold certifyHybridLWELPNSecurity translateHybridFromLWEBits translateHybridFromLPNBits at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨hk1, hmax⟩
  have hkNe0 : (kBits == 0) = false := beq_false_of_ne (by omega)
  simp only [hkNe0, Bool.false_eq_true, ↓reduceIte] at hmax
  rcases le_max_iff.mp hmax with hFromLWE | hFromLPN
  · have hleR : (targetBits : ℝ) ≤ (lweBits : ℝ) := by exact_mod_cast hFromLWE
    calc advHybrid ≤ ε_LWE := hRedLWE
      _ ≤ (2 : ℝ) ^ (-(lweBits : ℝ)) := hLWE
      _ ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have hlogK := (ofNat_contains kBits).log2 (ofNat_lo_pos (by omega)) prec
    have hkPos : (0 : ℝ) < (kBits : ℝ) := by positivity
    have hkLe : (kBits : ℝ) ≤ (2 : ℝ) ^ ((Interval.log2 (Interval.ofNat kBits) prec).hi : ℝ) :=
      two_rpow_neg_log2_le hkPos hlogK.2
    have hleR : (targetBits : ℝ) ≤ (lpnBits : ℝ) - ((Interval.log2 (Interval.ofNat kBits) prec).hi : ℝ) := by
      exact_mod_cast hFromLPN
    calc advHybrid ≤ (kBits : ℝ) * ε_LPN := hRedLPN
      _ ≤ (kBits : ℝ) * (2 : ℝ) ^ (-(lpnBits : ℝ)) :=
          mul_le_mul_of_nonneg_left hLPN hkPos.le
      _ ≤ (2 : ℝ) ^ ((Interval.log2 (Interval.ofNat kBits) prec).hi : ℝ) * (2 : ℝ) ^ (-(lpnBits : ℝ)) :=
          mul_le_mul_of_nonneg_right hkLe (by positivity)
      _ = (2 : ℝ) ^ (((Interval.log2 (Interval.ofNat kBits) prec).hi : ℝ) - (lpnBits : ℝ)) := by
          rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
      _ ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Certified Soundness of `LPNReductions.certifyLeakySecurity` (`000063` Thm 5.2)**:
Whenever `certifyLeakySecurity srcBits targetBits q kErrorLeaks prec = true`, if
`ε ≤ 2^{-srcBits}` and `advLeaky ≤ q^{kErrorLeaks} · ε`, then `advLeaky ≤ 2^{-targetBits}`! -/
theorem certifyLeakySecurity_sound {srcBits targetBits : ℚ} {q kErrorLeaks prec : ℕ}
    {ε advLeaky : ℝ}
    (hcert : certifyLeakySecurity srcBits targetBits q kErrorLeaks prec = true)
    (hε : ε ≤ (2 : ℝ) ^ (-(srcBits : ℝ)))
    (hRed : advLeaky ≤ (q : ℝ) ^ kErrorLeaks * ε) :
    advLeaky ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  unfold certifyLeakySecurity translateErrorLeakBits at hcert
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcert
  rcases hcert with ⟨hguard, hle⟩
  by_cases hk0 : kErrorLeaks = 0
  · subst hk0
    simp only [↓reduceIte, pow_zero, one_mul] at hle hRed
    have hleR : (targetBits : ℝ) ≤ (srcBits : ℝ) := by exact_mod_cast hle
    calc advLeaky ≤ ε := hRed
      _ ≤ (2 : ℝ) ^ (-(srcBits : ℝ)) := hε
      _ ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have hq2 : 2 ≤ q := hguard.resolve_left hk0
    have hcond : ¬ (q < 2) := by omega
    simp only [hk0, ↓reduceIte, hcond] at hle
    have hlogQ := (ofNat_contains q).log2 (ofNat_lo_pos (by omega)) prec
    have hqPos : (0 : ℝ) < (q : ℝ) := by positivity
    have hqLe : (q : ℝ) ≤ (2 : ℝ) ^ ((Interval.log2 (Interval.ofNat q) prec).hi : ℝ) :=
      two_rpow_neg_log2_le hqPos hlogQ.2
    have hqkLe : (q : ℝ) ^ kErrorLeaks ≤
        (2 : ℝ) ^ ((kErrorLeaks : ℝ) * ((Interval.log2 (Interval.ofNat q) prec).hi : ℝ)) := by
      calc (q : ℝ) ^ kErrorLeaks
          ≤ ((2 : ℝ) ^ ((Interval.log2 (Interval.ofNat q) prec).hi : ℝ)) ^ kErrorLeaks :=
            pow_le_pow_left₀ hqPos.le hqLe kErrorLeaks
        _ = (2 : ℝ) ^ ((kErrorLeaks : ℝ) * ((Interval.log2 (Interval.ofNat q) prec).hi : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
    have hleR : (targetBits : ℝ) ≤
        (srcBits : ℝ) - (kErrorLeaks : ℝ) * ((Interval.log2 (Interval.ofNat q) prec).hi : ℝ) := by
      exact_mod_cast hle
    calc advLeaky ≤ (q : ℝ) ^ kErrorLeaks * ε := hRed
      _ ≤ (q : ℝ) ^ kErrorLeaks * (2 : ℝ) ^ (-(srcBits : ℝ)) :=
          mul_le_mul_of_nonneg_left hε (pow_nonneg hqPos.le _)
      _ ≤ (2 : ℝ) ^ ((kErrorLeaks : ℝ) * ((Interval.log2 (Interval.ofNat q) prec).hi : ℝ)) *
            (2 : ℝ) ^ (-(srcBits : ℝ)) :=
          mul_le_mul_of_nonneg_right hqkLe (by positivity)
      _ = (2 : ℝ) ^ ((kErrorLeaks : ℝ) * ((Interval.log2 (Interval.ofNat q) prec).hi : ℝ) - (srcBits : ℝ)) := by
          rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
      _ ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Certified Soundness of `LPNReductions.certifyLeakySecurityFull` (`000063` Thm 5.2 with rank term)**:
Whenever `certifyLeakySecurityFull srcBits targetBits n q k prec = true`, if `ε ≤ 2^{-srcBits}`
and `advLeaky ≤ q^k · (ε + (q^k - 1) / q^n)` (note that for `k = 0`, `(q^0 - 1) / q^n = 0`,
matching the exact rank-deficiency bound `(q^k - 1) / q^n ≤ q^k / q^n`), then
`advLeaky ≤ 2^{-targetBits}`! -/
theorem certifyLeakySecurityFull_sound {srcBits targetBits : ℚ} {n q k prec : ℕ}
    {ε advLeaky : ℝ}
    (hcert : certifyLeakySecurityFull srcBits targetBits n q k prec = true)
    (hε : ε ≤ (2 : ℝ) ^ (-(srcBits : ℝ)))
    (hRed : advLeaky ≤ (q : ℝ) ^ k * (ε + ((q : ℝ) ^ k - 1) / (q : ℝ) ^ n)) :
    advLeaky ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  unfold certifyLeakySecurityFull translateErrorLeakFullBits at hcert
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcert
  rcases hcert with ⟨hguard, hle⟩
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, pow_zero, sub_self, zero_div, add_zero, one_mul] at hle hRed
    have hleR : (targetBits : ℝ) ≤ (srcBits : ℝ) := by exact_mod_cast hle
    calc advLeaky ≤ ε := hRed
      _ ≤ (2 : ℝ) ^ (-(srcBits : ℝ)) := hε
      _ ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · rcases hguard.resolve_left hk0 with ⟨hq2, hkn⟩
    have hcond : ¬ (q < 2 ∨ n < k) := by omega
    simp only [hk0, ↓reduceIte, hcond] at hle
    have hqPos : (0 : ℝ) < (q : ℝ) := by positivity
    have hlogQ := (ofNat_contains q).log2 (ofNat_lo_pos (by omega)) prec
    have hmult := hlogQ.scaleNonneg (Nat.cast_nonneg k)
    have hrank := (hlogQ.scaleNonneg (Nat.cast_nonneg (n - k))).neg
    have hinner := log2Add_contains (point_contains (-srcBits)) hrank prec
    have htot := hmult.add hinner
    have hratio : (q : ℝ) ^ k / (q : ℝ) ^ n =
        (2 : ℝ) ^ (-(((n - k : ℕ) : ℝ) * (Real.log (q : ℝ) / Real.log 2))) := by
      have hdiv : (q : ℝ) ^ k / (q : ℝ) ^ n = ((q : ℝ) ^ (n - k))⁻¹ := by
        have hnk : n = k + (n - k) := (Nat.add_sub_of_le hkn).symm
        conv_lhs => rw [hnk, pow_add]
        field_simp [pow_ne_zero _ hqPos.ne']
      rw [hdiv, pow_eq_two_rpow_log2 hqPos (n - k), ← Real.rpow_neg (by norm_num)]
    have hqk : (q : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) * (Real.log (q : ℝ) / Real.log 2)) :=
      pow_eq_two_rpow_log2 hqPos k
    have hleR : (targetBits : ℝ) ≤ -((Interval.add
        (Interval.scaleNonneg (k : ℚ) (Interval.log2 (Interval.ofNat q) prec))
        (RedCostModel.log2Add (Interval.point (-srcBits))
          (Interval.neg (Interval.scaleNonneg ((n - k : ℕ) : ℚ) (Interval.log2 (Interval.ofNat q) prec)))
          prec)).hi : ℝ) := by exact_mod_cast hle
    have hfracLe : ((q : ℝ) ^ k - 1) / (q : ℝ) ^ n ≤ (q : ℝ) ^ k / (q : ℝ) ^ n :=
      div_le_div_of_nonneg_right (by linarith) (pow_nonneg hqPos.le n)
    calc advLeaky
        ≤ (q : ℝ) ^ k * ((2 : ℝ) ^ (-(srcBits : ℝ)) +
            (2 : ℝ) ^ (-(((n - k : ℕ) : ℝ) * (Real.log (q : ℝ) / Real.log 2)))) := by
          rw [← hratio]
          exact le_trans hRed (mul_le_mul_of_nonneg_left (add_le_add hε hfracLe) (pow_nonneg hqPos.le _))
      _ = (2 : ℝ) ^ ((k : ℝ) * (Real.log (q : ℝ) / Real.log 2) +
            log2AddReal (-(srcBits : ℝ)) (-(((n - k : ℕ) : ℝ) * (Real.log (q : ℝ) / Real.log 2)))) := by
          rw [hqk, log2AddReal_two_rpow_sum, ← Real.rpow_add (by norm_num)]
      _ ≤ (2 : ℝ) ^ ((Interval.add
            (Interval.scaleNonneg (k : ℚ) (Interval.log2 (Interval.ofNat q) prec))
            (RedCostModel.log2Add (Interval.point (-srcBits))
              (Interval.neg (Interval.scaleNonneg ((n - k : ℕ) : ℚ) (Interval.log2 (Interval.ofNat q) prec)))
              prec)).hi : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          simpa using htot.2
      _ ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Certified Soundness of `LPNReductions.certifyExactToRegularLPNSecurity` (`LWYY24` Thm 2)**. -/
theorem certifyExactToRegularLPNSecurity_sound {srcBits targetBits : ℚ} {t alpha : ℕ}
    {ε advReg : ℝ}
    (hcert : certifyExactToRegularLPNSecurity srcBits targetBits t alpha = true)
    (hε : ε ≤ (2 : ℝ) ^ (-(srcBits : ℝ)))
    (hRed : advReg ≤ (2 : ℝ) ^ ((t : ℝ) / (alpha : ℝ)) * ε) :
    advReg ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  unfold certifyExactToRegularLPNSecurity translateExactToRegularLPNBits at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨hα2, hle⟩
  rw [ite_eq_right (by omega : ¬ alpha < 2)] at hle
  have hleR : (targetBits : ℝ) ≤ (srcBits : ℝ) - (t : ℝ) / (alpha : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hle
    push_cast at h
    exact h
  calc advReg
      ≤ (2 : ℝ) ^ ((t : ℝ) / (alpha : ℝ)) * (2 : ℝ) ^ (-(srcBits : ℝ)) :=
        le_trans hRed (mul_le_mul_of_nonneg_left hε (by positivity))
    _ = (2 : ℝ) ^ ((t : ℝ) / (alpha : ℝ) - (srcBits : ℝ)) := by
        rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
    _ ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Certified Soundness of `LPNReductions.certifyOtherLawSecurity` (`000063` Thm 6.4 `OtherLaw`)**:
Whenever `certifyOtherLawSecurity srcBits log2KL targetBits n rho prec = true`, if
`ε ≤ 2^{-srcBits}`, `0 < KL ≤ 2^{log2KL}`, and
`advTarget ≤ √(2 · KL · (ε + ρ^{-n} / (ρ - 1)))`, then `advTarget ≤ 2^{-targetBits}`! -/
theorem certifyOtherLawSecurity_sound {srcBits log2KL targetBits : ℚ} {n rho prec : ℕ}
    {ε KL advTarget : ℝ}
    (hcert : certifyOtherLawSecurity srcBits log2KL targetBits n rho prec = true)
    (hε0 : 0 ≤ ε)
    (hε : ε ≤ (2 : ℝ) ^ (-(srcBits : ℝ)))
    (hKL : KL ≤ (2 : ℝ) ^ (log2KL : ℝ))
    (hRed : advTarget ≤ Real.sqrt (2 * KL * (ε + (rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1)))) :
    advTarget ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  unfold certifyOtherLawSecurity translateOtherLawBits at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨hrho2, hle⟩
  rw [ite_eq_right (by omega : ¬ rho < 2)] at hle
  have hrhoPos : (0 : ℝ) < (rho : ℝ) := by positivity
  have hrhoM1Pos : (0 : ℝ) < (rho : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hrho2
    linarith
  have hoverPos : 0 < (rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1) :=
    div_pos (zpow_pos hrhoPos _) hrhoM1Pos
  have hover := localRingOverheadLog2_contains (n := n) (prec := prec) hrho2
  have hsum := log2Add_contains (point_contains (-srcBits)) hover prec
  have htot := ((point_contains (1 + log2KL)).add hsum).scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
  have hleR : (targetBits : ℝ) ≤ -((Interval.scaleNonneg (1 / 2)
      (Interval.add (Interval.point (1 + log2KL))
        (RedCostModel.log2Add (Interval.point (-srcBits)) (localRingOverheadLog2 n rho prec) prec))).hi : ℝ) := by
    exact_mod_cast hle
  have hinner :
      2 * KL * (ε + (rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1)) ≤
      (2 : ℝ) ^ ((1 + (log2KL : ℝ)) +
        log2AddReal (-(srcBits : ℝ)) (Real.log ((rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1)) / Real.log 2)) := by
    have hsumLe :
        ε + (rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1) ≤
        (2 : ℝ) ^ (log2AddReal (-(srcBits : ℝ))
          (Real.log ((rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1)) / Real.log 2)) := by
      rw [← log2AddReal_two_rpow_sum, two_rpow_log2_eq hoverPos]
      linarith
    have h2KL : 2 * KL ≤ (2 : ℝ) ^ (1 + (log2KL : ℝ)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
      linarith
    calc 2 * KL * (ε + (rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1))
        ≤ (2 : ℝ) ^ (1 + (log2KL : ℝ)) *
            (2 : ℝ) ^ (log2AddReal (-(srcBits : ℝ))
              (Real.log ((rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1)) / Real.log 2)) := by
          have hsumNn : 0 ≤ (2 : ℝ) ^ (log2AddReal (-(srcBits : ℝ))
              (Real.log ((rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1)) / Real.log 2)) := by positivity
          exact mul_le_mul h2KL hsumLe (by linarith [hε0, hoverPos]) (by positivity)
      _ = (2 : ℝ) ^ ((1 + (log2KL : ℝ)) +
            log2AddReal (-(srcBits : ℝ)) (Real.log ((rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1)) / Real.log 2)) := by
          rw [← Real.rpow_add (by norm_num)]
  calc advTarget
      ≤ Real.sqrt ((2 : ℝ) ^ ((1 + (log2KL : ℝ)) +
          log2AddReal (-(srcBits : ℝ)) (Real.log ((rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1)) / Real.log 2))) :=
        le_trans hRed (Real.sqrt_le_sqrt hinner)
    _ = (2 : ℝ) ^ ((1 / 2 : ℝ) * ((1 + (log2KL : ℝ)) +
          log2AddReal (-(srcBits : ℝ)) (Real.log ((rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1)) / Real.log 2))) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), mul_comm]
    _ ≤ (2 : ℝ) ^ ((Interval.scaleNonneg (1 / 2)
          (Interval.add (Interval.point (1 + log2KL))
            (RedCostModel.log2Add (Interval.point (-srcBits)) (localRingOverheadLog2 n rho prec) prec))).hi : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        simpa using htot.2
    _ ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Certified Soundness of `LPNReductions.certifyCheapSamplerSecurity` (`000063` Thm 6.5 on `nSrc`)**:
Whenever `certifyCheapSamplerSecurity srcBits targetBits nSrc m J nu L beta theta prec = true`,
if `ε ≤ 2^{-srcBits}` and
`advTarget ≤ L^m · (ε + 2 J ν^{nSrc}) + (L + β (θ - 1))^m / θ^{J + 1}`, then
`advTarget ≤ 2^{-targetBits}`! -/
theorem certifyCheapSamplerSecurity_sound {srcBits targetBits : ℚ} {nSrc m J prec : ℕ}
    {nu L beta theta : ℚ} {ε advTarget : ℝ}
    (hcert : certifyCheapSamplerSecurity srcBits targetBits nSrc m J nu L beta theta prec = true)
    (hε : ε ≤ (2 : ℝ) ^ (-(srcBits : ℝ)))
    (hRed : advTarget ≤
      (L : ℝ) ^ m * (ε + 2 * (J : ℝ) * (nu : ℝ) ^ nSrc) +
      ((L : ℝ) + (beta : ℝ) * ((theta : ℝ) - 1)) ^ m / (theta : ℝ) ^ (J + 1)) :
    advTarget ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  unfold certifyCheapSamplerSecurity translateCheapSamplerBits cheapSamplerBounds at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨hnu0, hLpos⟩, hβ0⟩, hθ1⟩, hle⟩
  have hnotBad : ¬ (L ≤ 0 || beta < 0 || theta < 1 || nu < 0) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    exact ⟨⟨⟨not_le.mpr hLpos, not_lt.mpr hβ0⟩, not_lt.mpr hθ1⟩, not_lt.mpr hnu0⟩
  simp only [hnotBad, Bool.false_eq_true, ↓reduceIte] at hle
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hβR : (0 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hβ0
  have hθR : (1 : ℝ) ≤ (theta : ℝ) := by exact_mod_cast hθ1
  have hθPos : (0 : ℝ) < (theta : ℝ) := lt_of_lt_of_le zero_lt_one hθR
  have hbaseQ : (0 : ℚ) < L + beta * (theta - 1) := by
    have : 0 ≤ beta * (theta - 1) := mul_nonneg hβ0 (sub_nonneg.mpr hθ1)
    linarith
  have hbaseR : (0 : ℝ) < (L : ℝ) + (beta : ℝ) * ((theta : ℝ) - 1) := by exact_mod_cast hbaseQ
  have hlogL := (point_contains L).log2 hLpos prec
  have hlogLm := hlogL.scaleNonneg (Nat.cast_nonneg m)
  have hLmEq : (L : ℝ) ^ m = (2 : ℝ) ^ ((m : ℝ) * (Real.log (L : ℝ) / Real.log 2)) :=
    pow_eq_two_rpow_log2 hLR m
  have hsrcScaled := hlogLm.sub (point_contains srcBits)
  have hlogBase : (Interval.log2 (Interval.point (L + beta * (theta - 1))) prec).Contains
      (Real.log ((L : ℝ) + (beta : ℝ) * ((theta : ℝ) - 1)) / Real.log 2) := by
    simpa using (point_contains (L + beta * (theta - 1))).log2 hbaseQ prec
  have hlogTheta := (point_contains theta).log2 (lt_of_lt_of_le zero_lt_one hθ1) prec
  have hlogChern := (hlogBase.scaleNonneg (Nat.cast_nonneg m)).sub
    (hlogTheta.scaleNonneg (Nat.cast_nonneg (J + 1)))
  have hT2Eq :
      ((L : ℝ) + (beta : ℝ) * ((theta : ℝ) - 1)) ^ m / (theta : ℝ) ^ (J + 1) =
      (2 : ℝ) ^ (((m : ℚ) : ℝ) * (Real.log ((L : ℝ) + (beta : ℝ) * ((theta : ℝ) - 1)) / Real.log 2) -
        (((J + 1 : ℕ) : ℚ) : ℝ) * (Real.log (theta : ℝ) / Real.log 2)) := by
    have hnum : ((L : ℝ) + (beta : ℝ) * ((theta : ℝ) - 1)) ^ m =
        (2 : ℝ) ^ (((m : ℚ) : ℝ) * (Real.log ((L : ℝ) + (beta : ℝ) * ((theta : ℝ) - 1)) / Real.log 2)) := by
      simpa using pow_eq_two_rpow_log2 hbaseR m
    have hden : (theta : ℝ) ^ (J + 1) =
        (2 : ℝ) ^ ((((J + 1 : ℕ) : ℚ) : ℝ) * (Real.log (theta : ℝ) / Real.log 2)) := by
      simpa using pow_eq_two_rpow_log2 hθPos (J + 1)
    rw [hnum, hden, ← Real.rpow_sub (by norm_num)]
  by_cases htriv : (J == 0 || (nu == 0 && nSrc > 0)) = true
  · simp only [htriv, ↓reduceIte] at hle
    have hT1zero : (L : ℝ) ^ m * (2 * (J : ℝ) * (nu : ℝ) ^ nSrc) = 0 := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htriv
      rcases htriv with rfl | ⟨rfl, hnPos⟩
      · simp
      · simp [zero_pow (by omega : nSrc ≠ 0)]
    have hnegNeg : Interval.neg (Interval.neg
        (Interval.sub (Interval.scaleNonneg (m : ℚ) (Interval.log2 (Interval.point (L + beta * (theta - 1))) prec))
          (Interval.scaleNonneg ((J + 1 : ℕ) : ℚ) (Interval.log2 (Interval.point theta) prec)))) =
        Interval.sub (Interval.scaleNonneg (m : ℚ) (Interval.log2 (Interval.point (L + beta * (theta - 1))) prec))
          (Interval.scaleNonneg ((J + 1 : ℕ) : ℚ) (Interval.log2 (Interval.point theta) prec)) := by
      simp [Interval.neg]
    rw [hnegNeg] at hle
    have htot := log2Add_contains hsrcScaled hlogChern prec
    have hleR : (targetBits : ℝ) ≤ -((RedCostModel.log2Add
        (Interval.sub (Interval.scaleNonneg (m : ℚ) (Interval.log2 (Interval.point L) prec)) (Interval.point srcBits))
        (Interval.sub (Interval.scaleNonneg (m : ℚ) (Interval.log2 (Interval.point (L + beta * (theta - 1))) prec))
          (Interval.scaleNonneg ((J + 1 : ℕ) : ℚ) (Interval.log2 (Interval.point theta) prec))) prec).hi : ℝ) := by
      exact_mod_cast hle
    calc advTarget
        ≤ (L : ℝ) ^ m * ε + ((L : ℝ) + (beta : ℝ) * ((theta : ℝ) - 1)) ^ m / (theta : ℝ) ^ (J + 1) := by
          linarith [hRed, hT1zero]
      _ ≤ (2 : ℝ) ^ (((m : ℚ) : ℝ) * (Real.log (L : ℝ) / Real.log 2) - (srcBits : ℝ)) +
          (2 : ℝ) ^ (((m : ℚ) : ℝ) * (Real.log ((L : ℝ) + (beta : ℝ) * ((theta : ℝ) - 1)) / Real.log 2) -
            (((J + 1 : ℕ) : ℚ) : ℝ) * (Real.log (theta : ℝ) / Real.log 2)) := by
          rw [← hT2Eq]
          refine add_le_add ?_ le_rfl
          calc (L : ℝ) ^ m * ε
              ≤ (L : ℝ) ^ m * (2 : ℝ) ^ (-(srcBits : ℝ)) :=
                mul_le_mul_of_nonneg_left hε (pow_nonneg hLR.le m)
            _ = (2 : ℝ) ^ (((m : ℚ) : ℝ) * (Real.log (L : ℝ) / Real.log 2) - (srcBits : ℝ)) := by
                rw [hLmEq, ← Real.rpow_add (by norm_num)]
                push_cast; rw [sub_eq_add_neg]
      _ = (2 : ℝ) ^ (log2AddReal _ _) := log2AddReal_two_rpow_sum _ _
      _ ≤ (2 : ℝ) ^ ((RedCostModel.log2Add _ _ prec).hi : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) htot.2
      _ ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · simp only [htriv, Bool.false_eq_true, ↓reduceIte] at hle
    have hJ1 : 1 ≤ J := by
      by_contra h0
      have hJ0 : J = 0 := by omega
      exact htriv (by simp [hJ0])
    have hnegNeg : ∀ I : Interval, Interval.neg (Interval.neg I) = I := fun ⟨a, b⟩ => by
      simp [Interval.neg]
    by_cases hnuZero : (nu == 0) = true
    · simp only [hnuZero, ↓reduceIte] at hle
      have hnuEq0 : nu = 0 := beq_iff_eq.mp hnuZero
      have hnSrc0 : nSrc = 0 := by
        by_contra hne0
        have hnPos : nSrc > 0 := by omega
        exact htriv (by simp [hnuEq0, hnPos])
      subst hnSrc0
      rw [hnegNeg] at hle
      have hlog2J : (Interval.log2 (Interval.ofNat (2 * J)) prec).Contains
          (Real.log ((2 * J : ℕ) : ℝ) / Real.log 2) :=
        (ofNat_contains (2 * J)).log2 (ofNat_lo_pos (by omega)) prec
      have ht1Log := hlogLm.add hlog2J
      have haddTail := log2Add_contains ht1Log hlogChern prec
      have htot := log2Add_contains hsrcScaled haddTail prec
      have hT1Eq :
          (L : ℝ) ^ m * (2 * (J : ℝ) * (nu : ℝ) ^ 0) =
          (2 : ℝ) ^ (((m : ℚ) : ℝ) * (Real.log (L : ℝ) / Real.log 2) +
            Real.log ((2 * J : ℕ) : ℝ) / Real.log 2) := by
        have hpos : (0 : ℝ) < ((2 * J : ℕ) : ℝ) := by positivity
        conv_lhs =>
          rw [pow_zero, mul_one, show (2 : ℝ) * (J : ℝ) = ((2 * J : ℕ) : ℝ) by push_cast; ring,
            hLmEq, ← two_rpow_log2_eq hpos]
        rw [← Real.rpow_add (by norm_num)]
        push_cast; rfl
      have hleR : (targetBits : ℝ) ≤ -((RedCostModel.log2Add
          (Interval.sub (Interval.scaleNonneg (m : ℚ) (Interval.log2 (Interval.point L) prec)) (Interval.point srcBits))
          (RedCostModel.log2Add
            (Interval.add (Interval.scaleNonneg (m : ℚ) (Interval.log2 (Interval.point L) prec))
              (Interval.log2 (Interval.ofNat (2 * J)) prec))
            (Interval.sub (Interval.scaleNonneg (m : ℚ) (Interval.log2 (Interval.point (L + beta * (theta - 1))) prec))
              (Interval.scaleNonneg ((J + 1 : ℕ) : ℚ) (Interval.log2 (Interval.point theta) prec))) prec)
          prec).hi : ℝ) := by exact_mod_cast hle
      calc advTarget
          ≤ (L : ℝ) ^ m * ε +
            ((L : ℝ) ^ m * (2 * (J : ℝ) * (nu : ℝ) ^ 0) +
             ((L : ℝ) + (beta : ℝ) * ((theta : ℝ) - 1)) ^ m / (theta : ℝ) ^ (J + 1)) := by
            linarith [hRed]
        _ ≤ (2 : ℝ) ^ (((m : ℚ) : ℝ) * (Real.log (L : ℝ) / Real.log 2) - (srcBits : ℝ)) +
            (2 : ℝ) ^ (log2AddReal
              (((m : ℚ) : ℝ) * (Real.log (L : ℝ) / Real.log 2) +
                Real.log ((2 * J : ℕ) : ℝ) / Real.log 2)
              (((m : ℚ) : ℝ) * (Real.log ((L : ℝ) + (beta : ℝ) * ((theta : ℝ) - 1)) / Real.log 2) -
                (((J + 1 : ℕ) : ℚ) : ℝ) * (Real.log (theta : ℝ) / Real.log 2))) := by
            rw [← log2AddReal_two_rpow_sum, ← hT1Eq, ← hT2Eq]
            refine add_le_add ?_ le_rfl
            calc (L : ℝ) ^ m * ε
                ≤ (L : ℝ) ^ m * (2 : ℝ) ^ (-(srcBits : ℝ)) :=
                  mul_le_mul_of_nonneg_left hε (pow_nonneg hLR.le m)
              _ = (2 : ℝ) ^ (((m : ℚ) : ℝ) * (Real.log (L : ℝ) / Real.log 2) - (srcBits : ℝ)) := by
                  rw [hLmEq, ← Real.rpow_add (by norm_num)]
                  push_cast; rw [sub_eq_add_neg]
        _ = (2 : ℝ) ^ (log2AddReal _ _) := log2AddReal_two_rpow_sum _ _
        _ ≤ (2 : ℝ) ^ ((RedCostModel.log2Add _ _ prec).hi : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) htot.2
        _ ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    · simp only [hnuZero, Bool.false_eq_true, ↓reduceIte] at hle
      have hnuPos : 0 < nu := by
        by_contra hle0
        have hnuEq0 : nu = 0 := le_antisymm (not_lt.mp hle0) hnu0
        exact hnuZero (by simp [hnuEq0])
      have hnonInv := errorFreeSampleGeneralOverheadLog2_contains (nSrc := nSrc) hJ1 hnuPos (prec := prec)
      have ht1Log := hlogLm.add hnonInv
      have haddTail := log2Add_contains ht1Log hlogChern prec
      rw [hnegNeg] at hle
      have htot := log2Add_contains hsrcScaled haddTail prec
      have hnuR : (0 : ℝ) < (nu : ℝ) := by exact_mod_cast hnuPos
      have hT1Eq :
          (L : ℝ) ^ m * (2 * (J : ℝ) * (nu : ℝ) ^ nSrc) =
          (2 : ℝ) ^ (((m : ℚ) : ℝ) * (Real.log (L : ℝ) / Real.log 2) +
            Real.log (2 * (J : ℝ) * (nu : ℝ) ^ nSrc) / Real.log 2) := by
        have hpos : 0 < 2 * (J : ℝ) * (nu : ℝ) ^ nSrc := by positivity
        conv_lhs => rw [hLmEq, ← two_rpow_log2_eq hpos]
        rw [← Real.rpow_add (by norm_num)]
        push_cast; rfl
      have hleR : (targetBits : ℝ) ≤ -((RedCostModel.log2Add
          (Interval.sub (Interval.scaleNonneg (m : ℚ) (Interval.log2 (Interval.point L) prec)) (Interval.point srcBits))
          (RedCostModel.log2Add
            (Interval.add (Interval.scaleNonneg (m : ℚ) (Interval.log2 (Interval.point L) prec))
              (errorFreeSampleGeneralOverheadLog2 nSrc J nu prec))
            (Interval.sub (Interval.scaleNonneg (m : ℚ) (Interval.log2 (Interval.point (L + beta * (theta - 1))) prec))
              (Interval.scaleNonneg ((J + 1 : ℕ) : ℚ) (Interval.log2 (Interval.point theta) prec))) prec)
          prec).hi : ℝ) := by exact_mod_cast hle
      calc advTarget
          ≤ (L : ℝ) ^ m * ε +
            ((L : ℝ) ^ m * (2 * (J : ℝ) * (nu : ℝ) ^ nSrc) +
             ((L : ℝ) + (beta : ℝ) * ((theta : ℝ) - 1)) ^ m / (theta : ℝ) ^ (J + 1)) := by
            linarith [hRed]
        _ ≤ (2 : ℝ) ^ (((m : ℚ) : ℝ) * (Real.log (L : ℝ) / Real.log 2) - (srcBits : ℝ)) +
            (2 : ℝ) ^ (log2AddReal
              (((m : ℚ) : ℝ) * (Real.log (L : ℝ) / Real.log 2) +
                Real.log (2 * (J : ℝ) * (nu : ℝ) ^ nSrc) / Real.log 2)
              (((m : ℚ) : ℝ) * (Real.log ((L : ℝ) + (beta : ℝ) * ((theta : ℝ) - 1)) / Real.log 2) -
                (((J + 1 : ℕ) : ℚ) : ℝ) * (Real.log (theta : ℝ) / Real.log 2))) := by
            rw [← log2AddReal_two_rpow_sum, ← hT1Eq, ← hT2Eq]
            refine add_le_add ?_ le_rfl
            calc (L : ℝ) ^ m * ε
                ≤ (L : ℝ) ^ m * (2 : ℝ) ^ (-(srcBits : ℝ)) :=
                  mul_le_mul_of_nonneg_left hε (pow_nonneg hLR.le m)
              _ = (2 : ℝ) ^ (((m : ℚ) : ℝ) * (Real.log (L : ℝ) / Real.log 2) - (srcBits : ℝ)) := by
                  rw [hLmEq, ← Real.rpow_add (by norm_num)]
                  push_cast; rw [sub_eq_add_neg]
        _ = (2 : ℝ) ^ (log2AddReal _ _) := log2AddReal_two_rpow_sum _ _
        _ ≤ (2 : ℝ) ^ ((RedCostModel.log2Add _ _ prec).hi : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) htot.2
        _ ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-! ### 9. Closed End-to-End Finite-PMF + Kernel-Certificate Compositions -/

/-- **Closed End-to-End Error-Leakage Certificate Theorem (`000063` Thm 5.2)**:
Directly composes `error_leak_field_pmf` + `certifyLeakySecurityFull_sound` over any finite
field `F`: if `certifyLeakySecurityFull srcBits targetBits n (Fintype.card F) k prec = true`
and every sign-flipped single-call reduction on `Plain_F(n, m, χ)` has advantage `≤ 2^{-srcBits}`,
then `leakyErrorAdv F n m k Z χ D ≤ 2^{-targetBits}`! -/
theorem error_leak_field_cert_pmf (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {srcBits targetBits : ℚ} {n m k prec : ℕ}
    (Z : Matrix (Fin k) (Fin m) F) (hZ : Function.Surjective (Matrix.mulVec Z))
    (χ : PMF (Fin m → F))
    (D : Matrix (Fin m) (Fin n) F × (Fin m → F) × (Fin k → F) → Bool)
    (hcert : certifyLeakySecurityFull srcBits targetBits n (Fintype.card F) k prec = true)
    (hSrc : ∀ σ : (Fin k → F) → Bool,
      plainAdvRand F n m χ (errorLeakRandRed Z σ D) ≤ (2 : ℝ) ^ (-(srcBits : ℝ))) :
    leakyErrorAdv F n m k Z χ D ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  rcases error_leak_field_pmf F n m k Z hZ χ D with ⟨σ, hred⟩
  exact certifyLeakySecurityFull_sound hcert (hSrc σ) hred

/-- **Closed End-to-End Random-Matrix Primal↔Dual Certificate Theorem (`000063` Thm 4.4)**:
Directly composes `primal_dual_random_field_pmf` + `certifyPrimalToDualSecurity_sound` over any
finite field `F`: whenever `certifyPrimalToDualSecurity srcBits targetBits n r (Fintype.card F) prec = true`
and `plainAdvRand F n (n + r) χ (primalToDualFieldRed D) ≤ 2^{-srcBits}`, then
`syndromeAdv (unifPMF (Matrix (Fin r) (Fin (n + r)) F)) χ D ≤ 2^{-targetBits}`! -/
theorem primal_dual_random_field_cert_pmf (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {srcBits targetBits : ℚ} {n r prec : ℕ}
    (χ : PMF (Fin (n + r) → F))
    (D : Matrix (Fin r) (Fin (n + r)) F × (Fin r → F) → Bool)
    (hcert : certifyPrimalToDualSecurity srcBits targetBits n r (Fintype.card F) prec = true)
    (hSrc : plainAdvRand F n (n + r) χ (primalToDualFieldRed D) ≤ (2 : ℝ) ^ (-(srcBits : ℝ))) :
    syndromeAdv (unifPMF (Matrix (Fin r) (Fin (n + r)) F)) χ D ≤
      (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  have hr11 : 11 ≤ r := by
    unfold certifyPrimalToDualSecurity at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    exact hcert.1.1
  have hred := primal_dual_random_field_pmf F n r (by omega) χ D
  have hqR2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hfactorLe :
      1 / (1 - (Fintype.card F : ℝ) ^ (-(r : ℤ)) / ((Fintype.card F : ℝ) - 1)) ≤
      (1001 / 1000 : ℝ) := by
    have hpow : (2048 : ℝ) ≤ (Fintype.card F : ℝ) ^ r := by
      calc (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) := by norm_num
        _ ≤ (Fintype.card F : ℝ) ^ (11 : ℕ) := pow_le_pow_left₀ (by norm_num) hqR2 11
        _ ≤ (Fintype.card F : ℝ) ^ r := pow_le_pow_right₀ (by linarith) hr11
    have hfrac : (Fintype.card F : ℝ) ^ (-(r : ℤ)) / ((Fintype.card F : ℝ) - 1) ≤ 1 / 2048 := by
      have hdenP : (0 : ℝ) < (Fintype.card F : ℝ) ^ r * ((Fintype.card F : ℝ) - 1) :=
        mul_pos (by positivity) (by linarith)
      rw [_root_.zpow_neg, zpow_natCast, inv_eq_one_div, div_div,
        div_le_div_iff₀ hdenP (by norm_num)]
      have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by linarith
      nlinarith
    have hdenPos : 0 < 1 - (Fintype.card F : ℝ) ^ (-(r : ℤ)) / ((Fintype.card F : ℝ) - 1) := by
      linarith
    rw [div_le_iff₀ hdenPos]
    linarith
  have hRed1001 :
      syndromeAdv (unifPMF (Matrix (Fin r) (Fin (n + r)) F)) χ D ≤
      (1001 / 1000 : ℝ) * plainAdvRand F n (n + r) χ (primalToDualFieldRed D) +
      (Fintype.card F : ℝ) ^ (-(n : ℤ)) / ((Fintype.card F : ℝ) - 1) :=
    le_trans hred (add_le_add (mul_le_mul_of_nonneg_right hfactorLe (abs_nonneg _)) le_rfl)
  exact certifyPrimalToDualSecurity_sound hcert hSrc hRed1001

/-- **Closed End-to-End `OtherLaw` Certificate Theorem (`000063` Thm 6.4 + Lemma 6.2(a))**:
Composes `other_law_renyi2_closed_pmf` + `certifyOtherLawSecurity_sound` directly from plain
`Plain_R(nSrc, m, χ)` with ZERO `extendZeroPMF` hypothesis! -/
theorem other_law_renyi2_cert_pmf (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    {srcBits log2KL targetBits : ℚ} {nSrc m rho prec : ℕ}
    (hnu : nonUnitFrac R ≤ 1 / (rho : ℝ))
    (σ : PMF (Fin (nSrc + 2) → R)) (χ χ' : PMF (Fin m → R))
    (habs : ∀ e : Fin m → R, χ' e ≠ 0 → χ e ≠ 0)
    (D : Matrix (Fin m) (Fin (nSrc + 2)) R × (Fin m → R) → Bool)
    (hcert : certifyOtherLawSecurity srcBits log2KL targetBits nSrc rho prec = true)
    (hKL : renyi2 χ' χ * renyi2 σ (unifPMF (Fin (nSrc + 2) → R)) ≤ (2 : ℝ) ^ (log2KL : ℝ))
    (hSrc : plainAdvRand R nSrc m χ (errorFreeIterRed 2 (twoCallRankOneRed D)) ≤
      (2 : ℝ) ^ (-(srcBits : ℝ))) :
    noisyAdvRand (unifPMF (Matrix (Fin m) (Fin (nSrc + 2)) R)) σ χ' (fun x => PMF.pure (D x)) ≤
      (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  have hrho2 : 2 ≤ rho := by
    unfold certifyOtherLawSecurity at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    exact hcert.1
  have hclosed := other_law_renyi2_closed_pmf R nSrc m rho hrho2 hnu σ χ χ' habs D
  have hrew :
      2 * renyi2 χ' χ * renyi2 σ (unifPMF (Fin (nSrc + 2) → R)) *
        (plainAdvRand R nSrc m χ (errorFreeIterRed 2 (twoCallRankOneRed D)) +
          (rho : ℝ) ^ (-(nSrc : ℤ)) / ((rho : ℝ) - 1)) =
      2 * (renyi2 χ' χ * renyi2 σ (unifPMF (Fin (nSrc + 2) → R))) *
        (plainAdvRand R nSrc m χ (errorFreeIterRed 2 (twoCallRankOneRed D)) +
          (rho : ℝ) ^ (-(nSrc : ℤ)) / ((rho : ℝ) - 1)) := by ring
  rw [hrew] at hclosed
  exact certifyOtherLawSecurity_sound hcert (abs_nonneg _) hSrc hKL hclosed

/-- **Closed End-to-End `CheapSampler` Certificate Theorem (`000063` Thm 6.5 + Lemma 6.2(b))**:
Composes `cheap_sampler_closed_pmf` + `certifyCheapSamplerSecurity_sound` directly from plain
`Plain_R(nSrc, m, prodVecPMF m ψ)` to `Plain_R(nSrc + J, m, prodVecPMF m ψ')` with ZERO
`extendZeroPMF` hypothesis! -/
theorem certifyCheapSamplerSecurity_closed_pmf (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    {srcBits targetBits nu L beta theta : ℚ} {nSrc m J prec : ℕ}
    (ψ ψ' : PMF R) (μ : R → ℝ)
    (hcert : certifyCheapSamplerSecurity srcBits targetBits nSrc m J nu L beta theta prec = true)
    (hnu : nonUnitFrac R ≤ (nu : ℝ))
    (hβ : ∑ x : R, |(ψ' x).toReal - ∑ t : R, μ t * (ψ (x - t)).toReal| ≤ (beta : ℝ))
    (hL : (∑ t : R, |μ t|) + (beta : ℝ) ≤ (L : ℝ))
    (D : Matrix (Fin m) (Fin (nSrc + J)) R × (Fin m → R) → Bool)
    (hSrc : plainAdvRand R nSrc m (prodVecPMF m ψ)
        (errorFreeIterRed J (cheapSamplerRed ψ ψ' μ D)) ≤ (2 : ℝ) ^ (-(srcBits : ℝ))) :
    plainAdv R (nSrc + J) m (prodVecPMF m ψ') D ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  have hθ1 : (1 : ℝ) ≤ (theta : ℝ) := by
    unfold certifyCheapSamplerSecurity at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    exact_mod_cast hcert.1.2
  have hclosed := cheap_sampler_closed_pmf R nSrc m J ψ ψ' μ
    (nu : ℝ) (beta : ℝ) (L : ℝ) (theta : ℝ) hnu hβ hL hθ1 D
  exact certifyCheapSamplerSecurity_sound hcert hSrc hclosed

/-- **Closed End-to-End Truncated-Gaussian Tail-Cut Certificate Soundness (`000063` Thm 6.5)**:
Composes `cheap_sampler_closed_pmf` + `truncated_distribution_signed_decomp` +
`certifyCheapSamplerSecurity_sound` directly! Automatically discharges `hβ`, `hL`, and Lemma 6.2(b)
for ANY finite-ring distribution `ψ` truncated to `S : Finset R` with tail mass
`truncatedTailMass ψ S ≤ (discreteGaussianTailUpper sigma B prec : ℝ)`! -/
theorem certifyTruncatedGaussianTailCut_sound (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    {srcBits targetBits nu sigma : ℚ} {nSrc m J B prec : ℕ}
    (ψ : PMF R) (S : Finset R)
    (hcert : certifyTruncatedGaussianTailCut srcBits targetBits nSrc m J nu sigma B prec = true)
    (hnu : nonUnitFrac R ≤ (nu : ℝ))
    (hδ : truncatedTailMass ψ S ≤ (discreteGaussianTailUpper sigma B prec : ℝ))
    (D : Matrix (Fin m) (Fin (nSrc + J)) R × (Fin m → R) → Bool)
    (hSrc :
      let δ := truncatedTailMass ψ S
      let δLt1 : δ < 1 := by
        unfold certifyTruncatedGaussianTailCut at hcert
        have hlt : discreteGaussianTailUpper sigma B prec < 1 := by
          by_contra hge
          simp [not_lt.mp hge] at hcert
        exact lt_of_le_of_lt hδ (by exact_mod_cast hlt)
      plainAdvRand R nSrc m (prodVecPMF m ψ)
        (errorFreeIterRed J
          (cheapSamplerRed ψ (truncatedPMF ψ S δLt1) (Pi.single 0 (1 / (1 - δ))) D)) ≤
        (2 : ℝ) ^ (-(srcBits : ℝ))) :
    let δLt1 : truncatedTailMass ψ S < 1 := by
      unfold certifyTruncatedGaussianTailCut at hcert
      have hlt : discreteGaussianTailUpper sigma B prec < 1 := by
        by_contra hge
        simp [not_lt.mp hge] at hcert
      exact lt_of_le_of_lt hδ (by exact_mod_cast hlt)
    plainAdv R (nSrc + J) m (prodVecPMF m (truncatedPMF ψ S δLt1)) D ≤
      (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  intro δLt1
  set delta : ℚ := discreteGaussianTailUpper sigma B prec
  have hdeltaLt1Q : delta < 1 := by
    unfold certifyTruncatedGaussianTailCut at hcert
    by_contra hge
    simp [delta, not_lt.mp hge] at hcert
  have hdeltaLt1R : (delta : ℝ) < 1 := by exact_mod_cast hdeltaLt1Q
  have hcertCS :
      let p := truncatedGaussianTailCutParams delta m J
      certifyCheapSamplerSecurity srcBits targetBits nSrc m J nu p.1 p.2.1 p.2.2 prec = true := by
    unfold certifyTruncatedGaussianTailCut at hcert
    have hnotGe : ¬ delta ≥ 1 := not_le.mpr hdeltaLt1Q
    simpa [delta, hnotGe] using hcert
  have hdecomp := truncated_distribution_signed_decomp ψ S hδ hdeltaLt1R
  set δ := truncatedTailMass ψ S
  set ψ' := truncatedPMF ψ S δLt1
  set μ : R → ℝ := Pi.single 0 (1 / (1 - δ))
  have hδnn : 0 ≤ δ := truncatedTailMass_nonneg ψ S
  have hdeltaNnQ : 0 ≤ delta := by
    have : (0 : ℝ) ≤ (delta : ℝ) := le_trans hδnn hδ
    exact_mod_cast this
  by_cases hdelta0 : delta = 0
  · have hδeq0 : δ = 0 := le_antisymm (by simpa [hdelta0] using hδ) hδnn
    have hparams : truncatedGaussianTailCutParams delta m J = (1, 0, 1) := by
      unfold truncatedGaussianTailCutParams; simp [hdelta0]
    rw [hparams] at hcertCS
    have hβ0 : (∑ x : R, |(ψ' x).toReal - ∑ t : R, μ t * (ψ (x - t)).toReal|) ≤ ((0 : ℚ) : ℝ) := by
      have h1 := hdecomp.1
      have h0 : (delta : ℝ) / (1 - (delta : ℝ)) = ((0 : ℚ) : ℝ) := by simp [hdelta0]
      exact h0 ▸ h1
    have hL1 : (∑ t : R, |μ t|) + ((0 : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by
      have h2 := hdecomp.2
      have h0 : (delta : ℝ) / (1 - (delta : ℝ)) = ((0 : ℚ) : ℝ) := by simp [hdelta0]
      have h1 : (1 + (delta : ℝ)) / (1 - (delta : ℝ)) = ((1 : ℚ) : ℝ) := by simp [hdelta0]
      exact h0 ▸ h1 ▸ h2
    exact certifyCheapSamplerSecurity_closed_pmf R ψ ψ' μ hcertCS hnu hβ0 hL1 D hSrc
  · have hdeltaPosQ : 0 < delta := lt_of_le_of_ne hdeltaNnQ (Ne.symm hdelta0)
    have hnotBad : ¬ (delta ≤ 0 || delta ≥ 1) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
      exact ⟨not_le.mpr hdeltaPosQ, not_le.mpr hdeltaLt1Q⟩
    set p := truncatedGaussianTailCutParams delta m J
    have hpL : (p.1 : ℝ) = (1 + (delta : ℝ)) / (1 - (delta : ℝ)) := by
      dsimp only [p, truncatedGaussianTailCutParams]
      rw [ite_eq_right hnotBad]; push_cast; rfl
    have hpβ : (p.2.1 : ℝ) = (delta : ℝ) / (1 - (delta : ℝ)) := by
      dsimp only [p, truncatedGaussianTailCutParams]
      rw [ite_eq_right hnotBad]; push_cast; rfl
    have hβ' : (∑ x : R, |(ψ' x).toReal - ∑ t : R, μ t * (ψ (x - t)).toReal|) ≤ (p.2.1 : ℝ) := by
      rw [hpβ]; exact hdecomp.1
    have hL' : (∑ t : R, |μ t|) + (p.2.1 : ℝ) ≤ (p.1 : ℝ) := by
      rw [hpL, hpβ]; exact hdecomp.2
    exact certifyCheapSamplerSecurity_closed_pmf R ψ ψ' μ hcertCS hnu hβ' hL' D hSrc

/-- **Direct Discrete-Gaussian Tail-Cut Corollary (`000063` Thm 6.5 + Poisson Summation)**:
Discharges `hδ` directly from `truncatedTailMass ψ S ≤ discreteGaussianTailProbReal (sigma : ℝ) B`
using `discreteGaussianTailUpper_sound`! -/
theorem certifyTruncatedGaussianTailCut_gaussian_sound
    (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    {srcBits targetBits nu sigma : ℚ} {nSrc m J B prec : ℕ}
    (hσ : 0 < sigma) (ψ : PMF R) (S : Finset R)
    (hcert : certifyTruncatedGaussianTailCut srcBits targetBits nSrc m J nu sigma B prec = true)
    (hnu : nonUnitFrac R ≤ (nu : ℝ))
    (hδ_gauss : truncatedTailMass ψ S ≤ discreteGaussianTailProbReal (sigma : ℝ) B)
    (D : Matrix (Fin m) (Fin (nSrc + J)) R × (Fin m → R) → Bool)
    (hSrc :
      let δ := truncatedTailMass ψ S
      let δLt1 : δ < 1 := by
        unfold certifyTruncatedGaussianTailCut at hcert
        have hlt : discreteGaussianTailUpper sigma B prec < 1 := by
          by_contra hge
          simp [not_lt.mp hge] at hcert
        exact lt_of_le_of_lt (le_trans hδ_gauss (discreteGaussianTailUpper_sound hσ B prec))
          (by exact_mod_cast hlt)
      plainAdvRand R nSrc m (prodVecPMF m ψ)
        (errorFreeIterRed J
          (cheapSamplerRed ψ (truncatedPMF ψ S δLt1) (Pi.single 0 (1 / (1 - δ))) D)) ≤
        (2 : ℝ) ^ (-(srcBits : ℝ))) :
    let δLt1 : truncatedTailMass ψ S < 1 := by
      unfold certifyTruncatedGaussianTailCut at hcert
      have hlt : discreteGaussianTailUpper sigma B prec < 1 := by
        by_contra hge
        simp [not_lt.mp hge] at hcert
      exact lt_of_le_of_lt (le_trans hδ_gauss (discreteGaussianTailUpper_sound hσ B prec))
        (by exact_mod_cast hlt)
    plainAdv R (nSrc + J) m (prodVecPMF m (truncatedPMF ψ S δLt1)) D ≤
      (2 : ℝ) ^ (-(targetBits : ℝ)) :=
  certifyTruncatedGaussianTailCut_sound R ψ S hcert hnu
    (le_trans hδ_gauss (discreteGaussianTailUpper_sound hσ B prec)) D hSrc

/-! ### 10. Random-Matrix Primal ↔ Dual Equivalence over Prime-Power Local Rings `ZMod (p ^ e)` (`000063` Thm 4.4) -/

/-- Canonical ring projection `π : ZMod (p ^ e) →+* ZMod p` for `e ≥ 1`. -/
def zmodPowProj {p e : ℕ} (he : 1 ≤ e) : ZMod (p ^ e) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)

private theorem zmodPowProj_eq_zero_iff {p e : ℕ} (he : 1 ≤ e)
    [NeZero (p ^ e)] (z : ZMod (p ^ e)) :
    zmodPowProj he z = 0 ↔ ∃ w : ZMod (p ^ e), z = (p : ZMod (p ^ e)) * w := by
  constructor
  · intro hz
    have hcast : ((z.val : ℕ) : ZMod p) = 0 := by
      rw [← map_natCast (zmodPowProj he), ZMod.natCast_zmod_val]
      exact hz
    have hdvd : p ∣ z.val := (ZMod.natCast_eq_zero_iff z.val p).mp hcast
    refine ⟨((z.val / p : ℕ) : ZMod (p ^ e)), ?_⟩
    have hmul : p * (z.val / p) = z.val := Nat.mul_div_cancel' hdvd
    rw [← Nat.cast_mul, hmul, ZMod.natCast_zmod_val]
  · rintro ⟨w, rfl⟩
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

private theorem zmodPow_pow_mul_eq_zero_imp_proj_zero {p e k : ℕ} (hp : Nat.Prime p)
    (he : 1 ≤ e) [NeZero (p ^ e)] (hk : k < e) (z : ZMod (p ^ e))
    (hz : ((p : ZMod (p ^ e)) ^ k) * z = 0) :
    zmodPowProj he z = 0 := by
  have hnat : ((p ^ k * z.val : ℕ) : ZMod (p ^ e)) = 0 := by
    push_cast
    simpa [ZMod.natCast_zmod_val] using hz
  have hdvd : p ^ e ∣ p ^ k * z.val := (ZMod.natCast_eq_zero_iff _ _).mp hnat
  have hsplit : p ^ e = p ^ k * p ^ (e - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk.le]
  have hdvd' : p ^ k * p ^ (e - k) ∣ p ^ k * z.val := hsplit ▸ hdvd
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  have hdvd2 : p ^ (e - k) ∣ z.val := (Nat.mul_dvd_mul_iff_left hpos).mp hdvd'
  have hdvdP : p ∣ z.val := dvd_trans (dvd_pow_self p (by omega : e - k ≠ 0)) hdvd2
  have hcast : ((z.val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff z.val p).mpr hdvdP
  rw [← ZMod.natCast_zmod_val z, map_natCast, hcast]

private theorem zmodPowProj_map_mulVec {p e r m : ℕ} (he : 1 ≤ e)
    (H : Matrix (Fin r) (Fin m) (ZMod (p ^ e))) (x : Fin m → ZMod (p ^ e)) :
    (H.map (zmodPowProj he)) *ᵥ (fun j => zmodPowProj he (x j)) =
      fun i => zmodPowProj he ((H *ᵥ x) i) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]

/-- **Hensel Lifting Surjectivity Criterion over `ZMod (p ^ e)`**:
For any prime `p`, exponent `e ≥ 1`, and matrix `H : Matrix (Fin r) (Fin m) (ZMod (p ^ e))`,
`Matrix.mulVec H` is surjective onto `(ZMod (p ^ e))^r` if and only if its mod-`p` reduction
`(H.map (zmodPowProj he)).mulVec` is surjective onto `(ZMod p)^r`. -/
theorem zmod_pow_mulVec_surjective_iff {p e r m : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    [NeZero (p ^ e)] (H : Matrix (Fin r) (Fin m) (ZMod (p ^ e))) :
    Function.Surjective (Matrix.mulVec H) ↔
      Function.Surjective (Matrix.mulVec (H.map (zmodPowProj he))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro hsurj y
    let yLift : Fin r → ZMod (p ^ e) := fun i => ((y i).val : ZMod (p ^ e))
    rcases hsurj yLift with ⟨x, hx⟩
    refine ⟨fun j => zmodPowProj he (x j), ?_⟩
    rw [zmodPowProj_map_mulVec, hx]
    funext i
    simp [yLift]
  · intro hsurjMod y
    have hstep : ∀ k : ℕ, ∃ (x : Fin m → ZMod (p ^ e)) (w : Fin r → ZMod (p ^ e)),
        y - H *ᵥ x = ((p : ZMod (p ^ e)) ^ k) • w := by
      intro k
      induction k with
      | zero =>
        exact ⟨0, y, by simp [Matrix.mulVec_zero]⟩
      | succ k ih =>
        rcases ih with ⟨x, w, hxw⟩
        rcases hsurjMod (fun i => zmodPowProj he (w i)) with ⟨δ₀, hδ₀⟩
        let δ : Fin m → ZMod (p ^ e) := fun j => ((δ₀ j).val : ZMod (p ^ e))
        have hprojδ : ∀ i : Fin r, zmodPowProj he ((w - H *ᵥ δ) i) = 0 := by
          intro i
          simp only [Pi.sub_apply, map_sub]
          have h1 : zmodPowProj he ((H *ᵥ δ) i) =
              ((H.map (zmodPowProj he)) *ᵥ (fun j => zmodPowProj he (δ j))) i := by
            rw [zmodPowProj_map_mulVec]
          have h2 : (fun j => zmodPowProj he (δ j)) = δ₀ := by
            funext j; simp [δ]
          rw [h1, h2, hδ₀, sub_self]
        have hexW' : ∀ i : Fin r, ∃ wi : ZMod (p ^ e),
            (w - H *ᵥ δ) i = (p : ZMod (p ^ e)) * wi :=
          fun i => (zmodPowProj_eq_zero_iff he _).mp (hprojδ i)
        choose w' hw' using hexW'
        refine ⟨x + ((p : ZMod (p ^ e)) ^ k) • δ, w', ?_⟩
        funext i
        have h1 := congrFun hxw i
        have h2 := hw' i
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
        calc y i - ((H *ᵥ x) i + (p : ZMod (p ^ e)) ^ k * (H *ᵥ δ) i)
            = (y i - (H *ᵥ x) i) - (p : ZMod (p ^ e)) ^ k * (H *ᵥ δ) i := by ring
          _ = (p : ZMod (p ^ e)) ^ k * (w i - (H *ᵥ δ) i) := by rw [h1]; ring
          _ = (p : ZMod (p ^ e)) ^ k * ((p : ZMod (p ^ e)) * w' i) := by rw [h2]
          _ = (p : ZMod (p ^ e)) ^ (k + 1) * w' i := by rw [pow_succ]; ring
    rcases hstep e with ⟨x, w, hxw⟩
    have hpe0 : ((p : ZMod (p ^ e)) ^ e) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hpe0, zero_smul] at hxw
    exact ⟨x, (sub_eq_zero.mp hxw).symm⟩

/-- **Injectivity Lifting Criterion over `ZMod (p ^ e)`**:
`Matrix.mulVec A` is injective on `(ZMod (p ^ e))^n` if and only if its mod-`p` reduction
`(A.map (zmodPowProj he)).mulVec` is injective on `(ZMod p)^n`. -/
theorem zmod_pow_mulVec_injective_iff {p e m n : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    [NeZero (p ^ e)] (A : Matrix (Fin m) (Fin n) (ZMod (p ^ e))) :
    Function.Injective (Matrix.mulVec A) ↔
      Function.Injective (Matrix.mulVec (A.map (zmodPowProj he))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro hinj v₁ v₂ hEq
    have hdiff0 : (A.map (zmodPowProj he)) *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hEq, sub_self]
    let vLift : Fin n → ZMod (p ^ e) := fun j => (((v₁ - v₂) j).val : ZMod (p ^ e))
    have hprojAv : ∀ i : Fin m, zmodPowProj he ((A *ᵥ vLift) i) = 0 := by
      intro i
      have h1 : zmodPowProj he ((A *ᵥ vLift) i) =
          ((A.map (zmodPowProj he)) *ᵥ (fun j => zmodPowProj he (vLift j))) i := by
        rw [zmodPowProj_map_mulVec]
      have h2 : (fun j => zmodPowProj he (vLift j)) = v₁ - v₂ := by
        funext j; simp [vLift]
      rw [h1, h2, hdiff0]; rfl
    have hexW : ∀ i : Fin m, ∃ wi : ZMod (p ^ e), (A *ᵥ vLift) i = (p : ZMod (p ^ e)) * wi :=
      fun i => (zmodPowProj_eq_zero_iff he _).mp (hprojAv i)
    choose w hw using hexW
    have hkill : A *ᵥ (((p : ZMod (p ^ e)) ^ (e - 1)) • vLift) = A *ᵥ 0 := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_zero]
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hw i]
      calc (p : ZMod (p ^ e)) ^ (e - 1) * ((p : ZMod (p ^ e)) * w i)
          = ((p : ZMod (p ^ e)) ^ (e - 1) * (p : ZMod (p ^ e))) * w i := by ring
        _ = (p : ZMod (p ^ e)) ^ e * w i := by
            rw [← pow_succ, Nat.sub_add_cancel he]
        _ = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul]
    have hv0 : ((p : ZMod (p ^ e)) ^ (e - 1)) • vLift = 0 := hinj hkill
    apply sub_eq_zero.mp
    funext j
    have hj := congrFun hv0 j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    have hproj0 := zmodPow_pow_mul_eq_zero_imp_proj_zero hp he (by omega : e - 1 < e) (vLift j) hj
    simpa [vLift] using hproj0
  · intro hinjMod s₁ s₂ hEq
    have hdiff0 : A *ᵥ (s₁ - s₂) = 0 := by rw [Matrix.mulVec_sub, hEq, sub_self]
    have hstep : ∀ k : ℕ, k ≤ e → ∃ u : Fin n → ZMod (p ^ e),
        s₁ - s₂ = ((p : ZMod (p ^ e)) ^ k) • u := by
      intro k
      induction k with
      | zero =>
        intro _; exact ⟨s₁ - s₂, by simp⟩
      | succ k ih =>
        intro hke
        rcases ih (by omega) with ⟨u, hu⟩
        have hAu0 : ((p : ZMod (p ^ e)) ^ k) • (A *ᵥ u) = 0 := by
          rw [← Matrix.mulVec_smul, ← hu, hdiff0]
        have hprojAu : (A.map (zmodPowProj he)) *ᵥ (fun j => zmodPowProj he (u j)) =
            (A.map (zmodPowProj he)) *ᵥ 0 := by
          rw [zmodPowProj_map_mulVec, Matrix.mulVec_zero]
          funext i
          have hi := congrFun hAu0 i
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          exact zmodPow_pow_mul_eq_zero_imp_proj_zero hp he (by omega : k < e) ((A *ᵥ u) i) hi
        have hprojU0 : (fun j => zmodPowProj he (u j)) = 0 := hinjMod hprojAu
        have hexU' : ∀ j : Fin n, ∃ uj : ZMod (p ^ e), u j = (p : ZMod (p ^ e)) * uj :=
          fun j => (zmodPowProj_eq_zero_iff he _).mp (congrFun hprojU0 j)
        choose u' hu' using hexU'
        refine ⟨u', ?_⟩
        funext j
        have hj := congrFun hu j
        simp only [Pi.smul_apply, smul_eq_mul] at hj ⊢
        rw [hj, hu' j, pow_succ]; ring
    rcases hstep e le_rfl with ⟨u, hu⟩
    have hpe0 : ((p : ZMod (p ^ e)) ^ e) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hpe0, zero_smul] at hu
    exact sub_eq_zero.mp hu

/-- Over `ZMod (p ^ e)`, `Matrix.mulVec A` is injective iff `Matrix.mulVec Aᵀ` is surjective. -/
theorem zmod_pow_mulVec_injective_iff_transpose_surjective {p e m n : ℕ} (hp : Nat.Prime p)
    (he : 1 ≤ e) [NeZero (p ^ e)] (A : Matrix (Fin m) (Fin n) (ZMod (p ^ e))) :
    Function.Injective (Matrix.mulVec A) ↔ Function.Surjective (Matrix.mulVec Aᵀ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [zmod_pow_mulVec_injective_iff hp he, mulVec_injective_iff_transpose_surjective,
      zmod_pow_mulVec_surjective_iff hp he]
  rfl

/-- Tight prime-power local-ring full-row-rank failure bound (`000063` Eq. (4.2)):
a uniform `r × m` matrix over `ZMod (p ^ e)` fails to have surjective `mulVec` with probability
at most `(p^r - 1) / ((p - 1) · p^m)` — identically matching the residue field `ZMod p`! -/
theorem prob_not_surj_matrix_zmod_pow_le {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    [NeZero (p ^ e)] (r m : ℕ) :
    ∑ M : Matrix (Fin r) (Fin m) (ZMod (p ^ e)),
        (unifPMF (Matrix (Fin r) (Fin m) (ZMod (p ^ e))) M).toReal *
          @ite ℝ (¬ Function.Surjective (Matrix.mulVec M)) (Classical.propDecidable _) 1 0 ≤
      ((p : ℝ) ^ r - 1) / (((p : ℝ) - 1) * (p : ℝ) ^ m) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let φ : Matrix (Fin r) (Fin m) (ZMod (p ^ e)) →+ Matrix (Fin r) (Fin m) (ZMod p) :=
    { toFun := fun M => M.map (zmodPowProj he)
      map_zero' := by ext i j; simp
      map_add' := fun M₁ M₂ => by ext i j; simp }
  have hφ_surj : Function.Surjective φ := by
    intro M₀
    refine ⟨Matrix.of fun i j => ((M₀ i j).val : ZMod (p ^ e)), ?_⟩
    ext i j
    simp [φ]
  have hpush : (unifPMF (Matrix (Fin r) (Fin m) (ZMod (p ^ e)))).map φ =
      unifPMF (Matrix (Fin r) (Fin m) (ZMod p)) :=
    unifPMF_map_surjective_addMonoidHom φ hφ_surj
  have hsumEq :
      (∑ M : Matrix (Fin r) (Fin m) (ZMod (p ^ e)),
        (unifPMF (Matrix (Fin r) (Fin m) (ZMod (p ^ e))) M).toReal *
          @ite ℝ (¬ Function.Surjective (Matrix.mulVec M)) (Classical.propDecidable _) 1 0) =
      ∑ M₀ : Matrix (Fin r) (Fin m) (ZMod p),
        (unifPMF (Matrix (Fin r) (Fin m) (ZMod p)) M₀).toReal *
          @ite ℝ (¬ Function.Surjective (Matrix.mulVec M₀)) (Classical.propDecidable _) 1 0 := by
    have h1 := pmf_map_pure_bool_toReal (unifPMF (Matrix (Fin r) (Fin m) (ZMod (p ^ e))))
      (fun M => decide (¬ Function.Surjective (Matrix.mulVec (φ M))))
    have h2 := pmf_map_pure_bool_toReal (unifPMF (Matrix (Fin r) (Fin m) (ZMod p)))
      (fun M₀ => decide (¬ Function.Surjective (Matrix.mulVec M₀)))
    have hmapEq :
        ((unifPMF (Matrix (Fin r) (Fin m) (ZMod (p ^ e)))).map
          (fun M => decide (¬ Function.Surjective (Matrix.mulVec (φ M))))) =
        ((unifPMF (Matrix (Fin r) (Fin m) (ZMod p))).map
          (fun M₀ => decide (¬ Function.Surjective (Matrix.mulVec M₀)))) := by
      rw [← hpush, PMF.map_comp]; rfl
    have heq := congrArg (fun q : PMF Bool => (q true).toReal) hmapEq
    rw [h1, h2] at heq
    have hlhs :
        (∑ M : Matrix (Fin r) (Fin m) (ZMod (p ^ e)),
          (unifPMF (Matrix (Fin r) (Fin m) (ZMod (p ^ e))) M).toReal *
            @ite ℝ (¬ Function.Surjective (Matrix.mulVec M)) (Classical.propDecidable _) 1 0) =
        ∑ M : Matrix (Fin r) (Fin m) (ZMod (p ^ e)),
          (unifPMF (Matrix (Fin r) (Fin m) (ZMod (p ^ e))) M).toReal *
            (if decide (¬ Function.Surjective (Matrix.mulVec (φ M))) then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun M _ => ?_
      have hiff := not_congr (zmod_pow_mulVec_surjective_iff hp he M)
      by_cases h : ¬ Function.Surjective (Matrix.mulVec M)
      · have h' : ¬ Function.Surjective (Matrix.mulVec (φ M)) := hiff.mp h
        simp [h, h']
      · have h' : ¬ ¬ Function.Surjective (Matrix.mulVec (φ M)) := fun hc => h (hiff.mpr hc)
        simp [h, h']
    have hrhs :
        (∑ M₀ : Matrix (Fin r) (Fin m) (ZMod p),
          (unifPMF (Matrix (Fin r) (Fin m) (ZMod p)) M₀).toReal *
            @ite ℝ (¬ Function.Surjective (Matrix.mulVec M₀)) (Classical.propDecidable _) 1 0) =
        ∑ M₀ : Matrix (Fin r) (Fin m) (ZMod p),
          (unifPMF (Matrix (Fin r) (Fin m) (ZMod p)) M₀).toReal *
            (if decide (¬ Function.Surjective (Matrix.mulVec M₀)) then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun M₀ _ => ?_
      by_cases h : ¬ Function.Surjective (Matrix.mulVec M₀) <;> simp [h]
    rw [hlhs, hrhs, heq]
  rw [hsumEq]
  have hfield := prob_not_surj_matrix_le (ZMod p) r m
  simpa [ZMod.card p] using hfield

/-- Fiber cardinality lemma over prime-power local rings `ZMod (p ^ e)` (`000063` Thm 4.4):
for EVERY full-column-rank matrix `A : Matrix (Fin (n + r)) (Fin n) (ZMod (p ^ e))`,
the set of surjective parity-check matrices `H : Matrix (Fin r) (Fin (n + r)) (ZMod (p ^ e))`
satisfying `H * A = 0` is in explicit bijection with the invertible `r × r` matrices
`{ P : Matrix (Fin r) (Fin r) (ZMod (p ^ e)) // Function.Surjective (Matrix.mulVec P) }`! -/
private theorem exists_equiv_fullRow_orth_zmod_pow {p e n r : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    [NeZero (p ^ e)] (A : Matrix (Fin (n + r)) (Fin n) (ZMod (p ^ e)))
    (hA : Function.Injective (Matrix.mulVec A)) :
    Nonempty ({ H : Matrix (Fin r) (Fin (n + r)) (ZMod (p ^ e)) //
        H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) } ≃
      { P : Matrix (Fin r) (Fin r) (ZMod (p ^ e)) // Function.Surjective (Matrix.mulVec P) }) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  -- Step 1: Complete `Aᵀ mod p` to an invertible `(n + r) × (n + r)` matrix over `ZMod p`.
  let AT_mod : Matrix (Fin n) (Fin (n + r)) (ZMod p) := Aᵀ.map (zmodPowProj he)
  have hAT_mod_surj : Function.Surjective (Matrix.mulVec AT_mod) :=
    (zmod_pow_mulVec_surjective_iff hp he Aᵀ).mp
      ((zmod_pow_mulVec_injective_iff_transpose_surjective hp he A).mp hA)
  let W := LinearMap.ker (Matrix.mulVecLin AT_mod)
  have hrange : LinearMap.range (Matrix.mulVecLin AT_mod) = ⊤ :=
    LinearMap.range_eq_top.mpr hAT_mod_surj
  have hrank : Module.finrank (ZMod p) W = r := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin AT_mod)
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    change n + Module.finrank (ZMod p) W = n + r at hrn
    omega
  rcases Submodule.exists_isCompl W with ⟨W', hcompl⟩
  let eW : W ≃ₗ[ZMod p] (Fin r → ZMod p) :=
    LinearEquiv.ofFinrankEq W (Fin r → ZMod p) (by rw [hrank, Module.finrank_fin_fun])
  let φ : (Fin (n + r) → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p) :=
    eW.toLinearMap.comp (Submodule.projectionOnto W W' hcompl)
  let B_mod : Matrix (Fin r) (Fin (n + r)) (ZMod p) := fun i j => φ (Pi.single j 1) i
  have hB_mod_mulVec : ∀ v : Fin (n + r) → ZMod p, B_mod *ᵥ v = φ v := by
    intro v
    have hv : v = ∑ j : Fin (n + r), v j • Pi.single j (1 : ZMod p) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    funext i
    simp only [Matrix.mulVec, dotProduct, B_mod, Finset.sum_apply, map_smul, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- Step 2: Lift `B_mod` entrywise to `ZMod (p ^ e)` and stack `M = [Aᵀ ; B]`.
  let B : Matrix (Fin r) (Fin (n + r)) (ZMod (p ^ e)) := fun i j => ((B_mod i j).val : ZMod (p ^ e))
  let M : Matrix (Fin (n + r)) (Fin (n + r)) (ZMod (p ^ e)) :=
    Matrix.of (Fin.append (fun i : Fin n => Aᵀ i) (fun i : Fin r => B i))
  have hM_mod_inj : Function.Injective (Matrix.mulVec (M.map (zmodPowProj he))) := by
    intro v₁ v₂ hEq
    have hdiff0 : (M.map (zmodPowProj he)) *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hEq, sub_self]
    have hvW : v₁ - v₂ ∈ W := by
      rw [LinearMap.mem_ker]
      funext i
      have hi := congrFun hdiff0 (Fin.castAdd r i)
      simpa [M, AT_mod, Matrix.mulVec, dotProduct, Fin.append_left] using hi
    have hBv0 : B_mod *ᵥ (v₁ - v₂) = 0 := by
      funext i
      have hi := congrFun hdiff0 (Fin.natAdd n i)
      have hrow : ∀ j : Fin (n + r), zmodPowProj he (M (Fin.natAdd n i) j) = B_mod i j := by
        intro j
        simp [M, B, Fin.append_right]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi ⊢
      simpa [hrow] using hi
    rw [hB_mod_mulVec] at hBv0
    have hproj : Submodule.projectionOnto W W' hcompl (v₁ - v₂) = ⟨v₁ - v₂, hvW⟩ :=
      Submodule.projectionOnto_apply_left hcompl ⟨v₁ - v₂, hvW⟩
    have heW0 : eW ⟨v₁ - v₂, hvW⟩ = 0 := by
      simpa [φ, hproj] using hBv0
    have hsub0 : (⟨v₁ - v₂, hvW⟩ : W) = 0 := eW.injective (by simpa using heW0)
    exact sub_eq_zero.mp (congrArg Subtype.val hsub0)
  have hM_mod_surj : Function.Surjective (Matrix.mulVec (M.map (zmodPowProj he))) :=
    Finite.injective_iff_surjective.mp hM_mod_inj
  -- Step 3: Lift surjectivity of `M.mulVec` to `ZMod (p ^ e)` and invert `M`!
  have hM_surj : Function.Surjective (Matrix.mulVec M) :=
    (zmod_pow_mulVec_surjective_iff hp he M).mpr hM_mod_surj
  have hM_bij : Function.Bijective (Matrix.mulVec M) :=
    ⟨Finite.injective_iff_surjective.mpr hM_surj, hM_surj⟩
  let eM : (Fin (n + r) → ZMod (p ^ e)) ≃ (Fin (n + r) → ZMod (p ^ e)) :=
    Equiv.ofBijective (Matrix.mulVec M) hM_bij
  let M_inv : Matrix (Fin (n + r)) (Fin (n + r)) (ZMod (p ^ e)) :=
    fun i j => eM.symm (Pi.single j 1) i
  have hM_mul_inv : M * M_inv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hcol : M *ᵥ (eM.symm (Pi.single j 1)) = Pi.single j 1 := eM.apply_symm_apply _
    have hi := congrFun hcol i
    simpa [Matrix.mulVec, dotProduct, M_inv, Pi.single_apply, eq_comm] using hi
  have hMinv_mulVec : ∀ y : Fin (n + r) → ZMod (p ^ e), M_inv *ᵥ y = eM.symm y := by
    intro y
    apply hM_bij.1
    rw [Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
    exact (eM.apply_symm_apply y).symm
  have hinv_mul_M : M_inv * M = 1 := by
    ext i j
    have hcol : M_inv *ᵥ (M *ᵥ Pi.single j 1) = Pi.single j 1 := by
      rw [hMinv_mulVec]
      exact eM.symm_apply_apply (Pi.single j 1)
    have hi := congrFun hcol i
    rw [Matrix.mulVec_mulVec] at hi
    simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using hi
  -- Step 4: Extract `H₀` (transpose of last `r` columns of `M_inv`) and establish `H₀ * A = 0`, `H₀ * Bᵀ = 1`!
  let H₀ : Matrix (Fin r) (Fin (n + r)) (ZMod (p ^ e)) :=
    fun i j => M_inv j (Fin.natAdd n i)
  have hH₀A : H₀ * A = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hij := congrFun (congrFun hM_mul_inv (Fin.castAdd r j)) (Fin.natAdd n i)
    have hne : (Fin.castAdd r j : Fin (n + r)) ≠ Fin.natAdd n i := by
      intro hEq
      have hv := congrArg Fin.val hEq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_right hne] at hij
    have hMrow : ∀ k : Fin (n + r), M (Fin.castAdd r j) k = A k j := by
      intro k; simp [M, Fin.append_left]
    simp_rw [hMrow] at hij
    simpa [H₀, mul_comm] using hij
  have hH₀BT : H₀ * Bᵀ = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hik := congrFun (congrFun hM_mul_inv (Fin.natAdd n k)) (Fin.natAdd n i)
    have hiff : (Fin.natAdd n k : Fin (n + r)) = Fin.natAdd n i ↔ k = i := by
      simp [Fin.ext_iff]
    rw [Matrix.mul_apply, Matrix.one_apply] at hik
    simp only [hiff] at hik
    have hMrow : ∀ l : Fin (n + r), M (Fin.natAdd n k) l = B k l := by
      intro l; simp [M, Fin.append_right]
    simp_rw [hMrow] at hik
    simpa [H₀, Matrix.transpose_apply, mul_comm, eq_comm] using hik
  have hH₀surj : Function.Surjective (Matrix.mulVec H₀) := by
    intro y
    refine ⟨Bᵀ *ᵥ y, ?_⟩
    rw [Matrix.mulVec_mulVec, hH₀BT, Matrix.one_mulVec]
  have hrecon : ∀ H : Matrix (Fin r) (Fin (n + r)) (ZMod (p ^ e)),
      H * A = 0 → (H * Bᵀ) * H₀ = H := by
    intro H hHA
    -- Transpose `M_inv * M = 1`: `Mᵀ * M_invᵀ = 1`, split across `Fin (n + r)` = `Fin n ⊕ Fin r`.
    have hdecomp : ∀ (a b : Fin (n + r)),
        (∑ k : Fin n, A a k * M_inv b (Fin.castAdd r k)) +
        (∑ l : Fin r, Bᵀ a l * H₀ l b) = if b = a then 1 else 0 := by
      intro a b
      have hba := congrFun (congrFun hinv_mul_M b) a
      simp only [Matrix.mul_apply, Matrix.one_apply] at hba
      rw [Fin.sum_univ_add] at hba
      have h1 : (∑ k : Fin n, M_inv b (Fin.castAdd r k) * M (Fin.castAdd r k) a) =
          ∑ k : Fin n, A a k * M_inv b (Fin.castAdd r k) :=
        Finset.sum_congr rfl fun k _ => by simp [M, Fin.append_left, Matrix.transpose_apply, mul_comm]
      have h2 : (∑ l : Fin r, M_inv b (Fin.natAdd n l) * M (Fin.natAdd n l) a) =
          ∑ l : Fin r, Bᵀ a l * H₀ l b :=
        Finset.sum_congr rfl fun l _ => by simp [M, Fin.append_right, Matrix.transpose_apply, H₀, mul_comm]
      rw [h1, h2] at hba
      exact hba
    ext i b
    simp only [Matrix.mul_apply]
    have hrearr :
        (∑ l : Fin r, (∑ a : Fin (n + r), H i a * Bᵀ a l) * H₀ l b) =
        ∑ a : Fin (n + r), H i a * ∑ l : Fin r, Bᵀ a l * H₀ l b := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hrearr]
    have hzeroA : (∑ a : Fin (n + r), H i a * ∑ k : Fin n, A a k * M_inv b (Fin.castAdd r k)) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hik := congrFun (congrFun hHA i) k
      simp only [Matrix.mul_apply, Matrix.zero_apply] at hik
      calc ∑ a : Fin (n + r), H i a * (A a k * M_inv b (Fin.castAdd r k))
          = (∑ a : Fin (n + r), H i a * A a k) * M_inv b (Fin.castAdd r k) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [hik, zero_mul]
    have hsum1 :
        (∑ a : Fin (n + r), H i a * ∑ l : Fin r, Bᵀ a l * H₀ l b) =
        ∑ a : Fin (n + r), H i a * (if b = a then 1 else 0) := by
      have hadd :
          (∑ a : Fin (n + r), H i a * ∑ k : Fin n, A a k * M_inv b (Fin.castAdd r k)) +
          (∑ a : Fin (n + r), H i a * ∑ l : Fin r, Bᵀ a l * H₀ l b) =
          ∑ a : Fin (n + r), H i a * (if b = a then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_add, hdecomp a b]
      rw [hzeroA, zero_add] at hadd
      exact hadd
    rw [hsum1, Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [hab.symm]
    · intro hn; exact absurd (Finset.mem_univ b) hn
  -- Step 5: Assemble the explicit equivalence `H ↦ H * Bᵀ`, `P ↦ P * H₀`!
  refine ⟨Equiv.symm ?_⟩
  refine Equiv.ofBijective
    (fun P : { P : Matrix (Fin r) (Fin r) (ZMod (p ^ e)) // Function.Surjective (Matrix.mulVec P) } =>
      ⟨P.1 * H₀,
        by rw [Matrix.mul_assoc, hH₀A, Matrix.mul_zero],
        by
          intro y
          rcases P.2 y with ⟨z, hz⟩
          rcases hH₀surj z with ⟨x, hx⟩
          exact ⟨x, by rw [← Matrix.mulVec_mulVec, hx, hz]⟩⟩)
    ⟨?_, ?_⟩
  · intro P₁ P₂ hEq
    have hM : P₁.1 * H₀ = P₂.1 * H₀ := congrArg Subtype.val hEq
    apply Subtype.ext
    calc P₁.1 = P₁.1 * (H₀ * Bᵀ) := by rw [hH₀BT, Matrix.mul_one]
      _ = (P₁.1 * H₀) * Bᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (P₂.1 * H₀) * Bᵀ := by rw [hM]
      _ = P₂.1 * (H₀ * Bᵀ) := Matrix.mul_assoc _ _ _
      _ = P₂.1 := by rw [hH₀BT, Matrix.mul_one]
  · rintro ⟨H, hHA, hHsurj⟩
    have hPH₀ : (H * Bᵀ) * H₀ = H := hrecon H hHA
    have hPsurj : Function.Surjective (Matrix.mulVec (H * Bᵀ)) := by
      intro y
      rcases hHsurj y with ⟨x, hx⟩
      refine ⟨H₀ *ᵥ x, ?_⟩
      rw [Matrix.mulVec_mulVec, hPH₀, hx]
    exact ⟨⟨H * Bᵀ, hPsurj⟩, Subtype.ext hPH₀⟩

/-- Concrete randomized Primal→Dual reduction over any prime-power local ring `ZMod (p ^ e)`
(`000063` Theorem 4.4): given `(A, b) ∈ (ZMod (p^e))^{(n+r) × n} × (ZMod (p^e))^{n+r}`,
if `A` has injective `mulVec`, samples a uniform surjective parity-check matrix `H` with
`H * A = 0` and outputs `D(H, H *ᵥ b)`; otherwise outputs `false`. -/
def primalToDualLocalRingRed {p e n r : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) [NeZero (p ^ e)]
    (D : Matrix (Fin r) (Fin (n + r)) (ZMod (p ^ e)) × (Fin r → ZMod (p ^ e)) → Bool) :
    Matrix (Fin (n + r)) (Fin n) (ZMod (p ^ e)) × (Fin (n + r) → ZMod (p ^ e)) → PMF Bool :=
  fun (A, b) =>
    if hA : Function.Injective (Matrix.mulVec A) then
      haveI : Nonempty { H : Matrix (Fin r) (Fin (n + r)) (ZMod (p ^ e)) //
          H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) } := by
        rcases exists_equiv_fullRow_orth_zmod_pow hp he A hA with ⟨eH⟩
        exact ⟨eH.symm ⟨1, fun y => ⟨y, Matrix.one_mulVec y⟩⟩⟩
      (unifPMF { H : Matrix (Fin r) (Fin (n + r)) (ZMod (p ^ e)) //
          H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) }).map fun H =>
        D (H.1, H.1 *ᵥ b)
    else
      PMF.pure false

/-- **Random-Matrix Primal-LPN ↔ Dual-LPN Equivalence over Prime-Power Local Rings `ZMod (p ^ e)`
(`000063` Theorem 4.4 `SyndromeForm`)**:
For any prime `p`, exponent `e ≥ 1`, dimensions `n, r` with `r ≥ 1` (`m = n + r`), error
distribution `χ`, and Dual-LPN distinguisher `D`:
  `syndromeAdv (unifPMF (Matrix (Fin r) (Fin (n + r)) (ZMod (p ^ e)))) χ D ≤`
  `(1 / (1 - p^{-r} / (p - 1))) · plainAdvRand (ZMod (p ^ e)) n (n + r) χ (primalToDualLocalRingRed hp he D) + p^{-n} / (p - 1)`.
In particular, whenever `11 ≤ r`, the factor is `≤ 1001 / 1000 = 1.001`! -/
theorem primal_dual_random_local_ring_pmf (p e n r : ℕ) (hp : Nat.Prime p) (he : 1 ≤ e)
    (hr : 1 ≤ r) [NeZero (p ^ e)]
    (χ : PMF (Fin (n + r) → ZMod (p ^ e)))
    (D : Matrix (Fin r) (Fin (n + r)) (ZMod (p ^ e)) × (Fin r → ZMod (p ^ e)) → Bool) :
    syndromeAdv (unifPMF (Matrix (Fin r) (Fin (n + r)) (ZMod (p ^ e)))) χ D ≤
      (1 / (1 - (p : ℝ) ^ (-(r : ℤ)) / ((p : ℝ) - 1))) *
        plainAdvRand (ZMod (p ^ e)) n (n + r) χ (primalToDualLocalRingRed hp he D) +
      (p : ℝ) ^ (-(n : ℤ)) / ((p : ℝ) - 1) := by
  classical
  let R := ZMod (p ^ e)
  let pR : ℝ := (p : ℝ)
  have hp2 : 2 ≤ p := hp.two_le
  have hpR2 : (2 : ℝ) ≤ pR := by dsimp only [pR]; exact_mod_cast hp2
  have hpRpos : 0 < pR := by linarith
  have hpRm1 : 0 < pR - 1 := by linarith
  let FullCol : Finset (Matrix (Fin (n + r)) (Fin n) R) :=
    Finset.univ.filter (fun A => Function.Injective (Matrix.mulVec A))
  let FullRow : Finset (Matrix (Fin r) (Fin (n + r)) R) :=
    Finset.univ.filter (fun H => Function.Surjective (Matrix.mulVec H))
  let synGap (H : Matrix (Fin r) (Fin (n + r)) R) : ℝ :=
    ((χ.map fun e => D (H, H *ᵥ e)) true).toReal -
    (((unifPMF (Fin r → R)).map fun y => D (H, y)) true).toReal
  let cH : ℕ := Fintype.card { P : Matrix (Fin r) (Fin r) R // Function.Surjective (Matrix.mulVec P) }
  let cA : ℕ := Fintype.card { P : Matrix (Fin n) (Fin n) R // Function.Surjective (Matrix.mulVec P) }
  have hcHpos : 0 < cH := Fintype.card_pos_iff.mpr ⟨⟨1, fun y => ⟨y, Matrix.one_mulVec y⟩⟩⟩
  have hcApos : 0 < cA := Fintype.card_pos_iff.mpr ⟨⟨1, fun y => ⟨y, Matrix.one_mulVec y⟩⟩⟩
  -- Fiber cardinality of `H` given `A ∈ FullCol` is `cH`.
  have hfibH : ∀ A ∈ FullCol,
      (FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) R))).card = cH := by
    intro A hA
    have hAinj : Function.Injective (Matrix.mulVec A) := (Finset.mem_filter.mp hA).2
    rcases exists_equiv_fullRow_orth_zmod_pow hp he A hAinj with ⟨eH⟩
    have h1 : (FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) R))).card =
        Fintype.card { H : Matrix (Fin r) (Fin (n + r)) R //
          H * A = (0 : Matrix (Fin r) (Fin n) R) ∧ Function.Surjective (Matrix.mulVec H) } := by
      rw [Fintype.card_subtype]
      congr 1; ext H; simp only [FullRow, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    rw [h1, Fintype.card_congr eH]
  -- Fiber cardinality of `A` given `H ∈ FullRow` is `cA` (by transpose symmetry!).
  have hfibA : ∀ H ∈ FullRow,
      (FullCol.filter (fun A => H * A = (0 : Matrix (Fin r) (Fin n) R))).card = cA := by
    intro H hH
    have hHsurj : Function.Surjective (Matrix.mulVec H) := (Finset.mem_filter.mp hH).2
    have hHTinj : Function.Injective (Matrix.mulVec Hᵀ) := by
      rw [zmod_pow_mulVec_injective_iff_transpose_surjective hp he, Matrix.transpose_transpose]
      exact hHsurj
    let eCast : Fin (n + r) ≃ Fin (r + n) := finCongr (Nat.add_comm n r)
    let HT' : Matrix (Fin (r + n)) (Fin r) R := Matrix.of (fun i j => Hᵀ (eCast.symm i) j)
    have hHT'inj : Function.Injective (Matrix.mulVec HT') := by
      intro x₁ x₂ hEq
      apply hHTinj
      funext i
      have hi := congrFun hEq (eCast i)
      simpa [HT', Matrix.mulVec, dotProduct] using hi
    rcases exists_equiv_fullRow_orth_zmod_pow hp he HT' hHT'inj with ⟨eB⟩
    have hbij :
        { A : Matrix (Fin (n + r)) (Fin n) R // H * A = 0 ∧ Function.Injective (Matrix.mulVec A) } ≃
        { B : Matrix (Fin n) (Fin (r + n)) R // B * HT' = 0 ∧ Function.Surjective (Matrix.mulVec B) } :=
      { toFun := fun A =>
          ⟨Matrix.of (fun i j => A.1 (eCast.symm j) i),
            by
              ext i k
              have hik := congrFun (congrFun A.2.1 k) i
              simp only [Matrix.mul_apply, Matrix.zero_apply] at hik ⊢
              change (∑ j : Fin (r + n), A.1 (eCast.symm j) i * HT' j k) = 0
              have hsum : ∑ j : Fin (r + n), A.1 (eCast.symm j) i * HT' j k =
                  ∑ j : Fin (n + r), H k j * A.1 j i := by
                refine Fintype.sum_bijective eCast.symm eCast.symm.bijective _ _ fun j => ?_
                simp [HT', Matrix.transpose_apply, mul_comm]
              rw [hsum, hik],
            by
              have hATs := (zmod_pow_mulVec_injective_iff_transpose_surjective hp he A.1).mp A.2.2
              intro y
              rcases hATs y with ⟨x, hx⟩
              refine ⟨fun j => x (eCast.symm j), ?_⟩
              funext i
              have hi := congrFun hx i
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hi ⊢
              change (∑ j : Fin (r + n), A.1 (eCast.symm j) i * x (eCast.symm j)) = y i
              have hsum : ∑ j : Fin (r + n), A.1 (eCast.symm j) i * x (eCast.symm j) =
                  ∑ j : Fin (n + r), A.1 j i * x j :=
                Fintype.sum_bijective eCast.symm eCast.symm.bijective _ _ fun _ => rfl
              rw [hsum, hi]⟩
        invFun := fun B =>
          ⟨Matrix.of (fun i j => B.1 j (eCast i)),
            by
              ext k i
              have hik := congrFun (congrFun B.2.1 i) k
              simp only [Matrix.mul_apply, Matrix.zero_apply] at hik ⊢
              change (∑ j : Fin (n + r), H k j * B.1 i (eCast j)) = 0
              have hsum : ∑ j : Fin (n + r), H k j * B.1 i (eCast j) =
                  ∑ j : Fin (r + n), B.1 i j * HT' j k := by
                refine Fintype.sum_bijective eCast eCast.bijective _ _ fun j => ?_
                simp [HT', Matrix.transpose_apply, mul_comm]
              rw [hsum, hik],
            by
              have hsurjT : Function.Surjective (Matrix.mulVec (Matrix.of (fun i j => B.1 j (eCast i)))ᵀ) := by
                intro y
                rcases B.2.2 y with ⟨x, hx⟩
                refine ⟨fun j => x (eCast j), ?_⟩
                funext i
                have hi := congrFun hx i
                simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hi ⊢
                change (∑ j : Fin (n + r), B.1 i (eCast j) * x (eCast j)) = y i
                have hsum : ∑ j : Fin (n + r), B.1 i (eCast j) * x (eCast j) =
                    ∑ j : Fin (r + n), B.1 i j * x j :=
                  Fintype.sum_bijective eCast eCast.bijective _ _ fun _ => rfl
                rw [hsum, hi]
              exact (zmod_pow_mulVec_injective_iff_transpose_surjective hp he _).mpr hsurjT⟩
        left_inv := fun A => by apply Subtype.ext; ext i j; simp
        right_inv := fun B => by apply Subtype.ext; ext i j; simp }
    have h1 : (FullCol.filter (fun A => H * A = (0 : Matrix (Fin r) (Fin n) R))).card =
        Fintype.card { A : Matrix (Fin (n + r)) (Fin n) R //
          H * A = (0 : Matrix (Fin r) (Fin n) R) ∧ Function.Injective (Matrix.mulVec A) } := by
      rw [Fintype.card_subtype]
      congr 1; ext A; simp only [FullCol, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    rw [h1, Fintype.card_congr hbij, Fintype.card_congr eB]
  -- Double counting identity.
  have hdouble : ∀ f : Matrix (Fin r) (Fin (n + r)) R → ℝ,
      (∑ A ∈ FullCol, ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) R)), f H) =
      (cA : ℝ) * ∑ H ∈ FullRow, f H := by
    intro f
    have hswap :
        (∑ A ∈ FullCol, ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) R)), f H) =
        ∑ H ∈ FullRow, ∑ A ∈ FullCol.filter (fun A => H * A = (0 : Matrix (Fin r) (Fin n) R)), f H := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun H hH => ?_
    rw [Finset.sum_const, hfibA H hH, nsmul_eq_mul]
  have hcardRel : (FullCol.card : ℝ) * (cH : ℝ) = (FullRow.card : ℝ) * (cA : ℝ) := by
    have h1 := hdouble (fun _ => (1 : ℝ))
    have hlhs : (∑ A ∈ FullCol, ∑ _H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) R)), (1 : ℝ)) =
        (FullCol.card : ℝ) * (cH : ℝ) := by
      have hper : ∀ A ∈ FullCol,
          (∑ _H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) R)), (1 : ℝ)) = (cH : ℝ) := by
        intro A hA; rw [Finset.sum_const, hfibH A hA, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hper, Finset.sum_const, nsmul_eq_mul]
    rw [hlhs, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    linarith
  let N_A : ℝ := (Fintype.card (Matrix (Fin (n + r)) (Fin n) R) : ℝ)
  let N_H : ℝ := (Fintype.card (Matrix (Fin r) (Fin (n + r)) R) : ℝ)
  have hNApos : 0 < N_A := by dsimp only [N_A]; exact_mod_cast Fintype.card_pos (α := Matrix (Fin (n + r)) (Fin n) R)
  have hNHpos : 0 < N_H := by dsimp only [N_H]; exact_mod_cast Fintype.card_pos (α := Matrix (Fin r) (Fin (n + r)) R)
  let pCol : ℝ := (FullCol.card : ℝ) / N_A
  let pRow : ℝ := (FullRow.card : ℝ) / N_H
  have h1subRow : 1 - pRow ≤ pR ^ (-(n : ℤ)) / (pR - 1) := by
    have hfail := prob_not_surj_matrix_zmod_pow_le hp he r (n + r)
    have hcompl :
        ∑ H : Matrix (Fin r) (Fin (n + r)) R,
          (unifPMF (Matrix (Fin r) (Fin (n + r)) R) H).toReal *
            @ite ℝ (¬ Function.Surjective (Matrix.mulVec H)) (Classical.propDecidable _) 1 0 =
        1 - pRow := by
      have hcardC : (Finset.univ.filter (fun H : Matrix (Fin r) (Fin (n + r)) R =>
          ¬ Function.Surjective (Matrix.mulVec H))).card =
          Fintype.card (Matrix (Fin r) (Fin (n + r)) R) - FullRow.card := by
        have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun H : Matrix (Fin r) (Fin (n + r)) R => Function.Surjective (Matrix.mulVec H))
        rw [Finset.card_univ] at hsum; dsimp only [FullRow]; omega
      have hle : FullRow.card ≤ Fintype.card (Matrix (Fin r) (Fin (n + r)) R) := Finset.card_le_univ _
      have hfilt :
          (∑ H : Matrix (Fin r) (Fin (n + r)) R,
            (unifPMF (Matrix (Fin r) (Fin (n + r)) R) H).toReal *
              @ite ℝ (¬ Function.Surjective (Matrix.mulVec H)) (Classical.propDecidable _) 1 0) =
          ((Finset.univ.filter (fun H : Matrix (Fin r) (Fin (n + r)) R =>
            ¬ Function.Surjective (Matrix.mulVec H))).card : ℝ) / N_H := by
        dsimp only [N_H]
        simp_rw [unifPMF_toReal, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [hfilt, hcardC, Nat.cast_sub hle]
      dsimp only [pRow, N_H]; field_simp [hNHpos.ne']
    rw [← hcompl]
    have hpowEq : pR ^ r / ((pR - 1) * pR ^ (n + r)) = pR ^ (-(n : ℤ)) / (pR - 1) := by
      rw [_root_.zpow_neg, zpow_natCast, pow_add]
      field_simp [hpRpos.ne', hpRm1.ne']
    calc _ ≤ (pR ^ r - 1) / ((pR - 1) * pR ^ (n + r)) := hfail
      _ ≤ pR ^ r / ((pR - 1) * pR ^ (n + r)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = pR ^ (-(n : ℤ)) / (pR - 1) := hpowEq
  have h1subCol : 1 - pCol ≤ pR ^ (-(r : ℤ)) / (pR - 1) := by
    have hfail := prob_not_surj_matrix_zmod_pow_le hp he n (n + r)
    have hcompl :
        ∑ M : Matrix (Fin n) (Fin (n + r)) R,
          (unifPMF (Matrix (Fin n) (Fin (n + r)) R) M).toReal *
            @ite ℝ (¬ Function.Surjective (Matrix.mulVec M)) (Classical.propDecidable _) 1 0 =
        1 - pCol := by
      have hcardT : (Finset.univ.filter (fun M : Matrix (Fin n) (Fin (n + r)) R =>
          Function.Surjective (Matrix.mulVec M))).card = FullCol.card := by
        refine Finset.card_bij (fun M _ => Mᵀ) ?_ ?_ ?_
        · intro M hM
          simp only [FullCol, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
          rw [zmod_pow_mulVec_injective_iff_transpose_surjective hp he, Matrix.transpose_transpose]
          exact hM
        · intro M₁ _ M₂ _ hEq
          simpa using congrArg Matrix.transpose hEq
        · intro A hA
          simp only [FullCol, Finset.mem_filter, Finset.mem_univ, true_and] at hA
          refine ⟨Aᵀ, ?_, Matrix.transpose_transpose A⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (zmod_pow_mulVec_injective_iff_transpose_surjective hp he A).mp hA
      have hcardMatEq : Fintype.card (Matrix (Fin n) (Fin (n + r)) R) =
          Fintype.card (Matrix (Fin (n + r)) (Fin n) R) :=
        Fintype.card_congr ⟨Matrix.transpose, Matrix.transpose, Matrix.transpose_transpose,
          Matrix.transpose_transpose⟩
      have hcardC : (Finset.univ.filter (fun M : Matrix (Fin n) (Fin (n + r)) R =>
          ¬ Function.Surjective (Matrix.mulVec M))).card =
          Fintype.card (Matrix (Fin (n + r)) (Fin n) R) - FullCol.card := by
        have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun M : Matrix (Fin n) (Fin (n + r)) R => Function.Surjective (Matrix.mulVec M))
        rw [Finset.card_univ, hcardT, hcardMatEq] at hsum; omega
      have hle : FullCol.card ≤ Fintype.card (Matrix (Fin (n + r)) (Fin n) R) := Finset.card_le_univ _
      have hfilt :
          (∑ M : Matrix (Fin n) (Fin (n + r)) R,
            (unifPMF (Matrix (Fin n) (Fin (n + r)) R) M).toReal *
              @ite ℝ (¬ Function.Surjective (Matrix.mulVec M)) (Classical.propDecidable _) 1 0) =
          ((Finset.univ.filter (fun M : Matrix (Fin n) (Fin (n + r)) R =>
            ¬ Function.Surjective (Matrix.mulVec M))).card : ℝ) / N_A := by
        dsimp only [N_A]
        simp_rw [unifPMF_toReal, hcardMatEq, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [hfilt, hcardC, Nat.cast_sub hle]
      dsimp only [pCol, N_A]; field_simp [hNApos.ne']
    rw [← hcompl]
    have hpowEq : pR ^ n / ((pR - 1) * pR ^ (n + r)) = pR ^ (-(r : ℤ)) / (pR - 1) := by
      rw [_root_.zpow_neg, zpow_natCast, pow_add]
      field_simp [hpRpos.ne', hpRm1.ne']
    calc _ ≤ (pR ^ n - 1) / ((pR - 1) * pR ^ (n + r)) := hfail
      _ ≤ pR ^ n / ((pR - 1) * pR ^ (n + r)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = pR ^ (-(r : ℤ)) / (pR - 1) := hpowEq
  have hdenomPos : 0 < 1 - pR ^ (-(r : ℤ)) / (pR - 1) := by
    have hr1 : (2 : ℝ) ≤ pR ^ r := by
      calc (2 : ℝ) ≤ pR := hpR2
        _ = pR ^ 1 := (pow_one _).symm
        _ ≤ pR ^ r := pow_le_pow_right₀ (by linarith) hr
    have hlt1 : pR ^ (-(r : ℤ)) / (pR - 1) ≤ 1 / 2 := by
      rw [_root_.zpow_neg, zpow_natCast, inv_eq_one_div, div_div,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : (1 : ℝ) ≤ pR - 1 := by linarith
      nlinarith
    linarith
  have hpColPos : 0 < pCol := by linarith
  have hpRowLe1 : pRow ≤ 1 := by
    dsimp only [pRow]; rw [div_le_one hNHpos]; dsimp only [N_H]
    exact_mod_cast Finset.card_le_univ FullRow
  have hpRowNn : 0 ≤ pRow := div_nonneg (Nat.cast_nonneg _) hNHpos.le
  have hFullRowPos : (0 : ℝ) < (FullRow.card : ℝ) := by
    have hColCardPos : (0 : ℝ) < (FullCol.card : ℝ) := by
      dsimp only [pCol] at hpColPos
      exact (div_pos_iff_of_pos_right hNApos).mp hpColPos
    have : (0 : ℝ) < (FullCol.card : ℝ) * (cH : ℝ) := mul_pos hColCardPos (by exact_mod_cast hcHpos)
    rw [hcardRel] at this
    exact (mul_pos_iff_of_pos_right (by exact_mod_cast hcApos)).mp this
  -- Exact advantage of `primalToDualLocalRingRed hp he D`.
  have hredDiff :
      ((noisyDist (unifPMF (Matrix (Fin (n + r)) (Fin n) R)) (unifPMF (Fin n → R)) χ).bind
        (primalToDualLocalRingRed hp he D) true).toReal -
      ((unifInstanceDist (unifPMF (Matrix (Fin (n + r)) (Fin n) R))).bind
        (primalToDualLocalRingRed hp he D) true).toReal =
      (pCol / pRow) * ((1 / N_H) * ∑ H ∈ FullRow, synGap H) := by
    have hreal :
        ((noisyDist (unifPMF (Matrix (Fin (n + r)) (Fin n) R)) (unifPMF (Fin n → R)) χ).bind
          (primalToDualLocalRingRed hp he D) true).toReal =
        (1 / N_A) * ∑ A ∈ FullCol, ((cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) R)),
          ((χ.map fun e => D (H, H *ᵥ e)) true).toReal) := by
      unfold noisyDist
      rw [PMF.bind_bind, pmf_bind_toReal]
      have hperA : ∀ A : Matrix (Fin (n + r)) (Fin n) R,
          (((unifPMF (Fin n → R)).bind fun s => χ.bind fun e =>
            primalToDualLocalRingRed hp he D (A, A *ᵥ s + e)) true).toReal =
          if A ∈ FullCol then
            (cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) R)),
              ((χ.map fun e => D (H, H *ᵥ e)) true).toReal
          else 0 := by
        intro A
        by_cases hA : Function.Injective (Matrix.mulVec A)
        · have hmem : A ∈ FullCol := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
          rw [ite_eq_left hmem]
          have : Nonempty { H : Matrix (Fin r) (Fin (n + r)) R //
              H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) } := by
            rcases exists_equiv_fullRow_orth_zmod_pow hp he A hA with ⟨eH⟩
            exact ⟨eH.symm ⟨1, fun y => ⟨y, Matrix.one_mulVec y⟩⟩⟩
          have hstep :
              ((unifPMF (Fin n → R)).bind fun s => χ.bind fun e =>
                primalToDualLocalRingRed hp he D (A, A *ᵥ s + e)) =
              (unifPMF { H : Matrix (Fin r) (Fin (n + r)) R //
                  H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) }).bind fun H =>
                χ.map fun e => D (H.1, H.1 *ᵥ e) := by
            unfold primalToDualLocalRingRed
            dsimp only [R] at hA ⊢
            simp only [dite_eq_left hA]
            have h1 : ∀ s : Fin n → ZMod (p ^ e),
                (χ.bind fun err => (unifPMF { H : Matrix (Fin r) (Fin (n + r)) (ZMod (p ^ e)) //
                    H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) }).map fun H =>
                    D (H.1, H.1 *ᵥ (A *ᵥ s + err))) =
                (unifPMF { H : Matrix (Fin r) (Fin (n + r)) (ZMod (p ^ e)) //
                    H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) }).bind fun H =>
                  χ.map fun err => D (H.1, H.1 *ᵥ err) := by
              intro s
              rw [pmf_bind_map_comm]
              refine congrArg _ (funext fun H => ?_)
              congr 1; funext err
              rw [parity_check_cancels_secret H.1 A H.2.1 s err]
            simp_rw [h1, PMF.bind_const]
          rw [hstep, pmf_bind_toReal]
          have hcardSub : Fintype.card { H : Matrix (Fin r) (Fin (n + r)) R //
              H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) } = cH := by
            rcases exists_equiv_fullRow_orth_zmod_pow hp he A hA with ⟨eH⟩
            exact Fintype.card_congr eH
          simp_rw [unifPMF_toReal, hcardSub, ← Finset.mul_sum]
          congr 1
          refine Finset.sum_bij (fun H _ => H.1) ?_ ?_ ?_ ?_
          · intro H _
            simp only [FullRow, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨H.2.2, H.2.1⟩
          · intro H₁ _ H₂ _ hEq; exact Subtype.ext hEq
          · intro H hH
            simp only [FullRow, Finset.mem_filter, Finset.mem_univ, true_and] at hH
            exact ⟨⟨H, hH.2, hH.1⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        · have hmem : A ∉ FullCol := by simp [FullCol, hA]
          rw [ite_eq_right hmem]
          unfold primalToDualLocalRingRed
          simp only [dite_eq_right hA, PMF.bind_const, PMF.pure_apply]
          simp
      simp_rw [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      dsimp only [N_A]
      change (∑ A : Matrix (Fin (n + r)) (Fin n) R,
        (unifPMF (Matrix (Fin (n + r)) (Fin n) R) A).toReal *
          (((unifPMF (Fin n → R)).bind fun s => χ.bind fun e =>
            primalToDualLocalRingRed hp he D (A, A *ᵥ s + e)) true).toReal) = _
      simp_rw [hperA, unifPMF_toReal, mul_ite, mul_zero, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum, one_div]
    have hunif :
        ((unifInstanceDist (unifPMF (Matrix (Fin (n + r)) (Fin n) R))).bind
          (primalToDualLocalRingRed hp he D) true).toReal =
        (1 / N_A) * ∑ A ∈ FullCol, ((cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) R)),
          (((unifPMF (Fin r → R)).map fun y => D (H, y)) true).toReal) := by
      unfold unifInstanceDist
      rw [PMF.bind_bind, pmf_bind_toReal]
      have hperA : ∀ A : Matrix (Fin (n + r)) (Fin n) R,
          (((unifPMF (Fin (n + r) → R)).bind fun b =>
            primalToDualLocalRingRed hp he D (A, b)) true).toReal =
          if A ∈ FullCol then
            (cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) R)),
              (((unifPMF (Fin r → R)).map fun y => D (H, y)) true).toReal
          else 0 := by
        intro A
        by_cases hA : Function.Injective (Matrix.mulVec A)
        · have hmem : A ∈ FullCol := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
          rw [ite_eq_left hmem]
          have : Nonempty { H : Matrix (Fin r) (Fin (n + r)) R //
              H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) } := by
            rcases exists_equiv_fullRow_orth_zmod_pow hp he A hA with ⟨eH⟩
            exact ⟨eH.symm ⟨1, fun y => ⟨y, Matrix.one_mulVec y⟩⟩⟩
          have hstep :
              ((unifPMF (Fin (n + r) → R)).bind fun b =>
                primalToDualLocalRingRed hp he D (A, b)) =
              (unifPMF { H : Matrix (Fin r) (Fin (n + r)) R //
                  H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) }).bind fun H =>
                (unifPMF (Fin r → R)).map fun y => D (H.1, y) := by
            unfold primalToDualLocalRingRed
            simp only [dite_eq_left hA]
            rw [pmf_bind_map_comm]
            refine congrArg _ (funext fun H => ?_)
            let φ : (Fin (n + r) → R) →+ (Fin r → R) :=
              { toFun := Matrix.mulVec H.1
                map_zero' := Matrix.mulVec_zero H.1
                map_add' := Matrix.mulVec_add H.1 }
            have hHhom := unifPMF_map_surjective_addMonoidHom φ H.2.2
            have hcomp : ((unifPMF (Fin (n + r) → R)).map fun b => D (H.1, H.1 *ᵥ b)) =
                ((unifPMF (Fin (n + r) → R)).map φ).map fun y => D (H.1, y) := by
              rw [PMF.map_comp]; rfl
            rw [hcomp, hHhom]
          rw [hstep, pmf_bind_toReal]
          have hcardSub : Fintype.card { H : Matrix (Fin r) (Fin (n + r)) R //
              H * A = 0 ∧ Function.Surjective (Matrix.mulVec H) } = cH := by
            rcases exists_equiv_fullRow_orth_zmod_pow hp he A hA with ⟨eH⟩
            exact Fintype.card_congr eH
          simp_rw [unifPMF_toReal, hcardSub, ← Finset.mul_sum]
          congr 1
          refine Finset.sum_bij (fun H _ => H.1) ?_ ?_ ?_ ?_
          · intro H _
            simp only [FullRow, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨H.2.2, H.2.1⟩
          · intro H₁ _ H₂ _ hEq; exact Subtype.ext hEq
          · intro H hH
            simp only [FullRow, Finset.mem_filter, Finset.mem_univ, true_and] at hH
            exact ⟨⟨H, hH.2, hH.1⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        · have hmem : A ∉ FullCol := by simp [FullCol, hA]
          rw [ite_eq_right hmem]
          unfold primalToDualLocalRingRed
          simp only [dite_eq_right hA, PMF.bind_const, PMF.pure_apply]
          simp
      simp_rw [PMF.bind_map, Function.comp_def]
      dsimp only [N_A]
      simp_rw [hperA, unifPMF_toReal, mul_ite, mul_zero, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum, one_div]
    rw [hreal, hunif, ← mul_sub, ← Finset.sum_sub_distrib]
    have hsubA :
        (∑ A ∈ FullCol,
          ((cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) R)),
              ((χ.map fun e => D (H, H *ᵥ e)) true).toReal -
           (cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) R)),
              (((unifPMF (Fin r → R)).map fun y => D (H, y)) true).toReal)) =
        (cH : ℝ)⁻¹ * ((cA : ℝ) * ∑ H ∈ FullRow, synGap H) := by
      have h1 : ∀ A ∈ FullCol,
          ((cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) R)),
              ((χ.map fun e => D (H, H *ᵥ e)) true).toReal -
           (cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) R)),
              (((unifPMF (Fin r → R)).map fun y => D (H, y)) true).toReal) =
          (cH : ℝ)⁻¹ * ∑ H ∈ FullRow.filter (fun H => H * A = (0 : Matrix (Fin r) (Fin n) R)), synGap H := by
        intro A _
        rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hdouble synGap]
    rw [hsubA]
    have hcoeff : (1 / N_A) * ((cH : ℝ)⁻¹ * (cA : ℝ)) = (pCol / pRow) * (1 / N_H) := by
      have hcHne : (cH : ℝ) ≠ 0 := by exact_mod_cast hcHpos.ne'
      have hpRowPos : 0 < pRow := div_pos hFullRowPos hNHpos
      dsimp only [pCol, pRow]
      field_simp [hNApos.ne', hNHpos.ne', hcHne, hFullRowPos.ne']
      linarith [hcardRel]
    calc (1 / N_A) * ((cH : ℝ)⁻¹ * ((cA : ℝ) * ∑ H ∈ FullRow, synGap H))
        = ((1 / N_A) * ((cH : ℝ)⁻¹ * (cA : ℝ))) * ∑ H ∈ FullRow, synGap H := by ring
      _ = ((pCol / pRow) * (1 / N_H)) * ∑ H ∈ FullRow, synGap H := by rw [hcoeff]
      _ = (pCol / pRow) * ((1 / N_H) * ∑ H ∈ FullRow, synGap H) := by ring
  have hsynEq :
      syndromeAdv (unifPMF (Matrix (Fin r) (Fin (n + r)) R)) χ D =
      |(1 / N_H) * ∑ H ∈ FullRow, synGap H +
       (1 / N_H) * ∑ H ∈ Finset.univ.filter (fun H => ¬ Function.Surjective (Matrix.mulVec H)),
         synGap H| := by
    unfold syndromeAdv syndromeDist unifSyndromeDist
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [pmf_bind_toReal, pmf_bind_toReal, ← Finset.sum_sub_distrib]
    have h1 :
        (∑ H : Matrix (Fin r) (Fin (n + r)) R,
          ((unifPMF (Matrix (Fin r) (Fin (n + r)) R) H).toReal *
              ((χ.map fun e => D (H, H *ᵥ e)) true).toReal -
           (unifPMF (Matrix (Fin r) (Fin (n + r)) R) H).toReal *
              (((unifPMF (Fin r → R)).map fun y => D (H, y)) true).toReal)) =
        (1 / N_H) * ∑ H : Matrix (Fin r) (Fin (n + r)) R, synGap H := by
      dsimp only [N_H, synGap]
      simp_rw [unifPMF_toReal, ← mul_sub, ← Finset.mul_sum, one_div]
    rw [h1, ← mul_add]
    congr 2
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun H : Matrix (Fin r) (Fin (n + r)) R => Function.Surjective (Matrix.mulVec H)) synGap).symm
  have hgapLe1 : ∀ H : Matrix (Fin r) (Fin (n + r)) R, |synGap H| ≤ 1 := by
    intro H
    dsimp only [synGap]
    have ha0 := pmf_toReal_nonneg (χ.map fun e => D (H, H *ᵥ e)) true
    have ha1 := pmf_toReal_le_one (χ.map fun e => D (H, H *ᵥ e)) true
    have hb0 := pmf_toReal_nonneg ((unifPMF (Fin r → R)).map fun y => D (H, y)) true
    have hb1 := pmf_toReal_le_one ((unifPMF (Fin r → R)).map fun y => D (H, y)) true
    rw [abs_le]; constructor <;> linarith
  have hbadTerm :
      |(1 / N_H) * ∑ H ∈ Finset.univ.filter (fun H => ¬ Function.Surjective (Matrix.mulVec H)),
        synGap H| ≤ 1 - pRow := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hcardC : (Finset.univ.filter (fun H : Matrix (Fin r) (Fin (n + r)) R =>
        ¬ Function.Surjective (Matrix.mulVec H))).card =
        Fintype.card (Matrix (Fin r) (Fin (n + r)) R) - FullRow.card := by
      have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun H : Matrix (Fin r) (Fin (n + r)) R => Function.Surjective (Matrix.mulVec H))
      rw [Finset.card_univ] at hsum; dsimp only [FullRow]; omega
    have hle : FullRow.card ≤ Fintype.card (Matrix (Fin r) (Fin (n + r)) R) := Finset.card_le_univ _
    calc (1 / N_H) * |∑ H ∈ Finset.univ.filter (fun H => ¬ Function.Surjective (Matrix.mulVec H)), synGap H|
        ≤ (1 / N_H) * ∑ H ∈ Finset.univ.filter (fun H => ¬ Function.Surjective (Matrix.mulVec H)), |synGap H| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / N_H) * ∑ _H ∈ Finset.univ.filter (fun H => ¬ Function.Surjective (Matrix.mulVec H)), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ => hgapLe1 H) (by positivity)
      _ = 1 - pRow := by
          rw [Finset.sum_const, hcardC, nsmul_eq_mul, mul_one, Nat.cast_sub hle]
          dsimp only [pRow, N_H]; field_simp [hNHpos.ne']
  have hgoodTerm :
      |(1 / N_H) * ∑ H ∈ FullRow, synGap H| ≤
      (1 / (1 - pR ^ (-(r : ℤ)) / (pR - 1))) *
        plainAdvRand R n (n + r) χ (primalToDualLocalRingRed hp he D) := by
    have hpRowPos : 0 < pRow := div_pos hFullRowPos hNHpos
    have hEq : (1 / N_H) * ∑ H ∈ FullRow, synGap H =
        (pRow / pCol) *
          (((noisyDist (unifPMF (Matrix (Fin (n + r)) (Fin n) R)) (unifPMF (Fin n → R)) χ).bind
              (primalToDualLocalRingRed hp he D) true).toReal -
           ((unifInstanceDist (unifPMF (Matrix (Fin (n + r)) (Fin n) R))).bind
              (primalToDualLocalRingRed hp he D) true).toReal) := by
      rw [hredDiff]
      field_simp [hpColPos.ne', hpRowPos.ne']
    rw [hEq, abs_mul, abs_of_nonneg (div_nonneg hpRowNn hpColPos.le)]
    change (pRow / pCol) * plainAdvRand R n (n + r) χ (primalToDualLocalRingRed hp he D) ≤ _
    have hratio : pRow / pCol ≤ 1 / (1 - pR ^ (-(r : ℤ)) / (pR - 1)) := by
      calc pRow / pCol ≤ 1 / pCol := div_le_div_of_nonneg_right hpRowLe1 hpColPos.le
        _ ≤ 1 / (1 - pR ^ (-(r : ℤ)) / (pR - 1)) :=
            one_div_le_one_div_of_le hdenomPos (by linarith)
    exact mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
  rw [hsynEq]
  exact le_trans (abs_add_le _ _) (add_le_add hgoodTerm (le_trans hbadTerm h1subRow))

/-- **Closed End-to-End Random-Matrix Primal↔Dual Certificate Theorem over `ZMod (p ^ e)` (`000063` Thm 4.4)**:
Directly composes `primal_dual_random_local_ring_pmf` + `certifyPrimalToDualSecurity_sound`:
whenever `certifyPrimalToDualSecurity srcBits targetBits n r p prec = true` (with residue field
size `rho = p`) and `plainAdvRand (ZMod (p ^ e)) n (n + r) χ (primalToDualLocalRingRed hp he D) ≤ 2^{-srcBits}`,
then `syndromeAdv (unifPMF (Matrix (Fin r) (Fin (n + r)) (ZMod (p ^ e)))) χ D ≤ 2^{-targetBits}`! -/
theorem primal_dual_random_local_ring_cert_pmf {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    [NeZero (p ^ e)]
    {srcBits targetBits : ℚ} {n r prec : ℕ}
    (χ : PMF (Fin (n + r) → ZMod (p ^ e)))
    (D : Matrix (Fin r) (Fin (n + r)) (ZMod (p ^ e)) × (Fin r → ZMod (p ^ e)) → Bool)
    (hcert : certifyPrimalToDualSecurity srcBits targetBits n r p prec = true)
    (hSrc : plainAdvRand (ZMod (p ^ e)) n (n + r) χ (primalToDualLocalRingRed hp he D) ≤
      (2 : ℝ) ^ (-(srcBits : ℝ))) :
    syndromeAdv (unifPMF (Matrix (Fin r) (Fin (n + r)) (ZMod (p ^ e)))) χ D ≤
      (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  have hr11 : 11 ≤ r := by
    unfold certifyPrimalToDualSecurity at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    exact hcert.1.1
  have hred := primal_dual_random_local_ring_pmf p e n r hp he (by omega) χ D
  have hpR2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hfactorLe :
      1 / (1 - (p : ℝ) ^ (-(r : ℤ)) / ((p : ℝ) - 1)) ≤ (1001 / 1000 : ℝ) := by
    have hpow : (2048 : ℝ) ≤ (p : ℝ) ^ r := by
      calc (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) := by norm_num
        _ ≤ (p : ℝ) ^ (11 : ℕ) := pow_le_pow_left₀ (by norm_num) hpR2 11
        _ ≤ (p : ℝ) ^ r := pow_le_pow_right₀ (by linarith) hr11
    have hfrac : (p : ℝ) ^ (-(r : ℤ)) / ((p : ℝ) - 1) ≤ 1 / 2048 := by
      have hdenP : (0 : ℝ) < (p : ℝ) ^ r * ((p : ℝ) - 1) :=
        mul_pos (by positivity) (by linarith)
      rw [_root_.zpow_neg, zpow_natCast, inv_eq_one_div, div_div,
        div_le_div_iff₀ hdenP (by norm_num)]
      have h1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
      nlinarith
    have hdenPos : 0 < 1 - (p : ℝ) ^ (-(r : ℤ)) / ((p : ℝ) - 1) := by linarith
    rw [div_le_iff₀ hdenPos]
    linarith
  have hRed1001 :
      syndromeAdv (unifPMF (Matrix (Fin r) (Fin (n + r)) (ZMod (p ^ e)))) χ D ≤
      (1001 / 1000 : ℝ) * plainAdvRand (ZMod (p ^ e)) n (n + r) χ (primalToDualLocalRingRed hp he D) +
      (p : ℝ) ^ (-(n : ℤ)) / ((p : ℝ) - 1) :=
    le_trans hred (add_le_add (mul_le_mul_of_nonneg_right hfactorLe (abs_nonneg _)) le_rfl)
  exact certifyPrimalToDualSecurity_sound hcert hSrc hRed1001

/-! ### 11. Exact-Noise LPN → Regular-Noise LPN (`LWYY24` Thm 2 & `FJR22` Thm 1) -/

/-- Uniform `PMF` supported on a nonempty `Finset S`. -/
def unifFinsetPMF {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (hS : S.Nonempty) :
    PMF α :=
  PMF.ofFintype (fun a => if a ∈ S then (S.card : ENNReal)⁻¹ else 0) <| by
    have hpos : (S.card : ENNReal) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
    have htop : (S.card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel hpos htop]

theorem unifFinsetPMF_apply {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (a : α) :
    unifFinsetPMF S hS a = if a ∈ S then (S.card : ENNReal)⁻¹ else 0 := rfl

theorem unifFinsetPMF_toReal {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (a : α) :
    (unifFinsetPMF S hS a).toReal = if a ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  by_cases ha : a ∈ S
  · simp [unifFinsetPMF_apply, ha]
  · simp [unifFinsetPMF_apply, ha]

/-- Exact Rényi-2 divergence between uniform distributions on nested finite sets `T ⊆ S`:
`R₂(U(T) ‖ U(S)) = |S| / |T|`. -/
theorem renyi2_unifFinsetPMF {α : Type*} [Fintype α] [DecidableEq α]
    {T S : Finset α} (hTS : T ⊆ S) (hT : T.Nonempty) (hS : S.Nonempty) :
    renyi2 (unifFinsetPMF T hT) (unifFinsetPMF S hS) = (S.card : ℝ) / (T.card : ℝ) := by
  unfold renyi2
  have hterm : ∀ a : α,
      ((unifFinsetPMF T hT a).toReal) ^ 2 / (unifFinsetPMF S hS a).toReal =
      if a ∈ T then (S.card : ℝ) / ((T.card : ℝ) ^ 2) else 0 := by
    intro a
    by_cases ha : a ∈ T
    · have haS : a ∈ S := hTS ha
      rw [unifFinsetPMF_toReal, unifFinsetPMF_toReal, ite_eq_left ha, ite_eq_left haS,
        ite_eq_left ha]
      have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
      have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
      field_simp [hTpos.ne', hSpos.ne']
    · rw [unifFinsetPMF_toReal, ite_eq_right ha, ite_eq_right ha]
      simp
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  field_simp [hTpos.ne']

/-- Hamming weight of a vector `v : Fin m → F`. -/
def hammingWeight {F : Type*} [Zero F] [DecidableEq F] {m : ℕ} (v : Fin m → F) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => v i ≠ 0)).card

/-- All vectors in `Fin m → F` of exact Hamming weight `t`. -/
def exactWeightSet (F : Type*) [Zero F] [Fintype F] [DecidableEq F] (m t : ℕ) :
    Finset (Fin m → F) :=
  Finset.univ.filter (fun v : Fin m → F => hammingWeight v = t)

/-- Exact cardinality of `exactWeightSet F m t`: `Nat.choose m t * (|F| - 1)^t`. -/
theorem exactWeightSet_card (F : Type*) [Zero F] [Fintype F] [DecidableEq F] (m t : ℕ) :
    (exactWeightSet F m t).card = Nat.choose m t * (Fintype.card F - 1) ^ t := by
  let supp : (Fin m → F) → Finset (Fin m) := fun v => Finset.univ.filter (fun i : Fin m => v i ≠ 0)
  have hmaps : ∀ v ∈ exactWeightSet F m t, supp v ∈ Finset.powersetCard t (Finset.univ : Finset (Fin m)) := by
    intro v hv
    simp only [exactWeightSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin m)),
      ((exactWeightSet F m t).filter (fun v => supp v = S)).card = (Fintype.card F - 1) ^ t := by
    intro S hS
    have hScard : S.card = t := (Finset.mem_powersetCard.mp hS).2
    have hbij : ((exactWeightSet F m t).filter (fun v => supp v = S)).card =
        Fintype.card (S → { x : F // x ≠ 0 }) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun v hv => fun i : S =>
          ⟨v i.1, by
            have hmem := (Finset.mem_filter.mp hv).2
            have hi : i.1 ∈ supp v := hmem.symm ▸ i.2
            exact (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ hEq
        have hs₁ := (Finset.mem_filter.mp hv₁).2
        have hs₂ := (Finset.mem_filter.mp hv₂).2
        funext i
        by_cases hi : i ∈ S
        · exact congrArg Subtype.val (congrFun hEq ⟨i, hi⟩)
        · have h1 : v₁ i = 0 := by
            by_contra hne
            have : i ∈ supp v₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
            exact hi (hs₁ ▸ this)
          have h2 : v₂ i = 0 := by
            by_contra hne
            have : i ∈ supp v₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
            exact hi (hs₂ ▸ this)
          exact h1.trans h2.symm
      · intro f _
        let v : Fin m → F := fun i => if h : i ∈ S then (f ⟨i, h⟩).1 else 0
        have hsuppV : supp v = S := by
          ext i
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, v]
          by_cases hi : i ∈ S
          · simp [hi, (f ⟨i, hi⟩).2]
          · simp [hi]
        refine ⟨v, ?_, ?_⟩
        · simp only [Finset.mem_filter, exactWeightSet, Finset.mem_univ, true_and]
          exact ⟨by show (supp v).card = t; rw [hsuppV, hScard], hsuppV⟩
        · funext ⟨i, hi⟩
          apply Subtype.ext
          simp [v, hi]
    rw [hbij, Fintype.card_fun, Fintype.card_coe, hScard]
    congr 1
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun x : F => x ≠ 0) = Finset.univ.erase (0 : F) := by
      ext x; simp
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem exactWeightSet_nonempty (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m t : ℕ} (ht : t ≤ m) :
    (exactWeightSet F m t).Nonempty := by
  rw [← Finset.card_pos, exactWeightSet_card]
  have h1 : 0 < Nat.choose m t := Nat.choose_pos ht
  have h2 : 0 < Fintype.card F - 1 := by
    have := Fintype.one_lt_card (α := F); omega
  exact Nat.mul_pos h1 (pow_pos h2 t)

/-- Uniform `PMF` over all exact-Hamming-weight-`t` vectors in `Fin m → F`. -/
def exactWeightPMF (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m t : ℕ) (ht : t ≤ m) :
    PMF (Fin m → F) :=
  unifFinsetPMF (exactWeightSet F m t) (exactWeightSet_nonempty F ht)

/-- Extract the `b`-th contiguous block of length `B` from `v : Fin (t * B) → F`. -/
def blockSlice {F : Type*} {t B : ℕ} (v : Fin (t * B) → F) (b : Fin t) : Fin B → F :=
  fun j => v (finProdFinEquiv (b, j))

/-- All block-regular vectors in `Fin (t * B) → F` where each of the `t` disjoint blocks of
length `B` has Hamming weight exactly `1`. -/
def regularWeightSet (F : Type*) [Zero F] [Fintype F] [DecidableEq F] (t B : ℕ) :
    Finset (Fin (t * B) → F) :=
  Finset.univ.filter (fun v : Fin (t * B) → F => ∀ b : Fin t, hammingWeight (blockSlice v b) = 1)

private theorem hammingWeight_eq_sum_blockSlice {F : Type*} [Zero F] [DecidableEq F] {t B : ℕ}
    (v : Fin (t * B) → F) :
    hammingWeight v = ∑ b : Fin t, hammingWeight (blockSlice v b) := by
  unfold hammingWeight
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun i _ => ⟨(finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    unfold blockSlice
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
    exact hi
  · intro i₁ _ i₂ _ hEq
    have h1 : (finProdFinEquiv.symm i₁).1 = (finProdFinEquiv.symm i₂).1 := congrArg Sigma.fst hEq
    have h2 : (finProdFinEquiv.symm i₁).2 = (finProdFinEquiv.symm i₂).2 := by
      simpa using (Sigma.mk.inj_iff.mp hEq).2
    exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)
  · rintro ⟨b, j⟩ hbj
    rw [Finset.mem_sigma] at hbj
    have hj := (Finset.mem_filter.mp hbj.2).2
    refine ⟨finProdFinEquiv (b, j), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
    · simp

/-- **Exact Combinatorial Relationship Between Regular and Exact-Weight Noise Sets**:
1. Every block-regular vector has exact Hamming weight `t`:
   `regularWeightSet F t B ⊆ exactWeightSet F (t * B) t`.
2. `|(regularWeightSet F t B)| = (B * (|F| - 1)) ^ t`.
3. `|(exactWeightSet F (t * B) t)| = Nat.choose (t * B) t * (|F| - 1) ^ t`. -/
theorem regular_subset_exact_weight_card (F : Type*) [Zero F] [Fintype F] [DecidableEq F]
    (t B : ℕ) :
    regularWeightSet F t B ⊆ exactWeightSet F (t * B) t ∧
    (regularWeightSet F t B).card = (B * (Fintype.card F - 1)) ^ t ∧
    (exactWeightSet F (t * B) t).card = Nat.choose (t * B) t * (Fintype.card F - 1) ^ t := by
  refine ⟨?_, ?_, exactWeightSet_card F (t * B) t⟩
  · intro v hv
    simp only [regularWeightSet, exactWeightSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [hammingWeight_eq_sum_blockSlice]
    simp [hv]
  · have hbij : (regularWeightSet F t B).card =
        (Fintype.piFinset (fun _ : Fin t => exactWeightSet F B 1)).card := by
      refine Finset.card_bij (fun v _ => fun b : Fin t => blockSlice v b) ?_ ?_ ?_
      · intro v hv
        simp only [regularWeightSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rw [Fintype.mem_piFinset]
        intro b
        simp only [exactWeightSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hv b
      · intro v₁ _ v₂ _ hEq
        funext idx
        have h := congrFun (congrFun hEq (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2
        unfold blockSlice at h
        rw [Prod.mk.eta, Equiv.apply_symm_apply] at h
        exact h
      · intro f hf
        rw [Fintype.mem_piFinset] at hf
        refine ⟨fun idx => f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2, ?_, ?_⟩
        · simp only [regularWeightSet, Finset.mem_filter, Finset.mem_univ, true_and]
          intro b
          have hfb := hf b
          simp only [exactWeightSet, Finset.mem_filter, Finset.mem_univ, true_and] at hfb
          have hslice : blockSlice (fun idx => f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) b = f b := by
            funext j; dsimp only [blockSlice]; rw [Equiv.symm_apply_apply]
          rw [hslice]; exact hfb
        · funext b j; dsimp only [blockSlice]; rw [Equiv.symm_apply_apply]
    rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      exactWeightSet_card, Nat.choose_one_right, pow_one]

theorem regularWeightSet_nonempty (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {t B : ℕ} (hB : 1 ≤ B) :
    (regularWeightSet F t B).Nonempty := by
  rw [← Finset.card_pos, (regular_subset_exact_weight_card F t B).2.1]
  have hcard : 0 < Fintype.card F - 1 := by
    have := Fintype.one_lt_card (α := F); omega
  exact pow_pos (Nat.mul_pos (by omega) hcard) t

/-- Uniform `PMF` over all block-regular vectors in `Fin (t * B) → F` (`t` blocks of length `B`). -/
def regularWeightPMF (F : Type*) [Field F] [Fintype F] [DecidableEq F] (t B : ℕ) (hB : 1 ≤ B) :
    PMF (Fin (t * B) → F) :=
  unifFinsetPMF (regularWeightSet F t B) (regularWeightSet_nonempty F hB)

/-- Binary (`{0, 1}`-valued) exact-Hamming-weight-`t` vectors in `Fin m → F`.
Over `F = ZMod 2`, this equals `exactWeightSet (ZMod 2) m t` identically. -/
def binaryExactWeightSet (F : Type*) [Zero F] [One F] [Fintype F] [DecidableEq F] (m t : ℕ) :
    Finset (Fin m → F) :=
  Finset.univ.filter (fun v : Fin m → F => (∀ i : Fin m, v i = 0 ∨ v i = 1) ∧ hammingWeight v = t)

theorem binaryExactWeightSet_card (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m t : ℕ) :
    (binaryExactWeightSet F m t).card = Nat.choose m t := by
  have hbij : (binaryExactWeightSet F m t).card =
      (Finset.powersetCard t (Finset.univ : Finset (Fin m))).card := by
    refine Finset.card_bij (fun v _ => Finset.univ.filter (fun i : Fin m => v i ≠ 0)) ?_ ?_ ?_
    · intro v hv
      simp only [binaryExactWeightSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv.2⟩
    · intro v₁ hv₁ v₂ hv₂ hEq
      simp only [binaryExactWeightSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      funext i
      have hiff : v₁ i ≠ 0 ↔ v₂ i ≠ 0 := by
        have h := Finset.ext_iff.mp hEq i
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h
      rcases hv₁.1 i with h1 | h1 <;> rcases hv₂.1 i with h2 | h2
      · rw [h1, h2]
      · exfalso; exact (hiff.mpr (by rw [h2]; exact one_ne_zero)) h1
      · exfalso; exact (hiff.mp (by rw [h1]; exact one_ne_zero)) h2
      · rw [h1, h2]
    · intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨_, hScard⟩
      let v : Fin m → F := fun i => if i ∈ S then 1 else 0
      have hsupp : Finset.univ.filter (fun i : Fin m => v i ≠ 0) = S := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]
        by_cases hi : i ∈ S <;> simp [hi]
      refine ⟨v, ?_, hsupp⟩
      simp only [binaryExactWeightSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i => by by_cases hi : i ∈ S <;> simp [v, hi], ?_⟩
      show (Finset.univ.filter (fun i : Fin m => v i ≠ 0)).card = t
      rw [hsupp, hScard]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem binaryExactWeightSet_nonempty (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m t : ℕ} (ht : t ≤ m) :
    (binaryExactWeightSet F m t).Nonempty := by
  rw [← Finset.card_pos, binaryExactWeightSet_card]
  exact Nat.choose_pos ht

/-- Uniform `PMF` over `{0, 1}`-valued exact-Hamming-weight-`t` vectors in `Fin m → F`. -/
def binaryExactWeightPMF (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m t : ℕ) (ht : t ≤ m) :
    PMF (Fin m → F) :=
  unifFinsetPMF (binaryExactWeightSet F m t) (binaryExactWeightSet_nonempty F ht)

theorem binaryExactWeightSet_zmod2 (m t : ℕ) :
    binaryExactWeightSet (ZMod 2) m t = exactWeightSet (ZMod 2) m t := by
  ext v
  simp only [binaryExactWeightSet, exactWeightSet, Finset.mem_filter, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro _ i
  generalize v i = x
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem binaryExactWeightPMF_zmod2 (m t : ℕ) (ht : t ≤ m) :
    binaryExactWeightPMF (ZMod 2) m t ht = exactWeightPMF (ZMod 2) m t ht := by
  ext v
  simp only [binaryExactWeightPMF, exactWeightPMF, unifFinsetPMF_apply, binaryExactWeightSet_zmod2]

/-- Collision-free event `E` of `LWYY24` Thm 2: binary exact-weight-`t` vectors in
`Fin ((alpha * t) * B) → F` where every block of length `B` has Hamming weight at most `1`. -/
def binaryBlockAtMostOneSet (F : Type*) [Zero F] [One F] [Fintype F] [DecidableEq F]
    (t B alpha : ℕ) : Finset (Fin ((alpha * t) * B) → F) :=
  (binaryExactWeightSet F ((alpha * t) * B) t).filter
    (fun v => ∀ b : Fin (alpha * t), hammingWeight (blockSlice v b) ≤ 1)

theorem binaryBlockAtMostOneSet_card (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (t B alpha : ℕ) :
    (binaryBlockAtMostOneSet F t B alpha).card = Nat.choose (alpha * t) t * B ^ t := by
  let activeBlocks : (Fin ((alpha * t) * B) → F) → Finset (Fin (alpha * t)) :=
    fun v => Finset.univ.filter (fun b : Fin (alpha * t) => hammingWeight (blockSlice v b) = 1)
  have hmaps : ∀ v ∈ binaryBlockAtMostOneSet F t B alpha,
      activeBlocks v ∈ Finset.powersetCard t (Finset.univ : Finset (Fin (alpha * t))) := by
    intro v hv
    simp only [binaryBlockAtMostOneSet, binaryExactWeightSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    have hsum : ∑ b : Fin (alpha * t), hammingWeight (blockSlice v b) = t := by
      rw [← hammingWeight_eq_sum_blockSlice]; exact hv.1.2
    have hpt : ∀ b : Fin (alpha * t),
        hammingWeight (blockSlice v b) = if hammingWeight (blockSlice v b) = 1 then 1 else 0 := by
      intro b
      have hle := hv.2 b
      by_cases h1 : hammingWeight (blockSlice v b) = 1
      · simp [h1]
      · simp [h1]; omega
    have hcardEq : (activeBlocks v).card = ∑ b : Fin (alpha * t), hammingWeight (blockSlice v b) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_congr rfl fun b _ => (hpt b).symm
    rw [hcardEq, hsum]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ T ∈ Finset.powersetCard t (Finset.univ : Finset (Fin (alpha * t))),
      ((binaryBlockAtMostOneSet F t B alpha).filter (fun v => activeBlocks v = T)).card = B ^ t := by
    intro T hT
    have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
    have hbij :
        ((binaryBlockAtMostOneSet F t B alpha).filter (fun v => activeBlocks v = T)).card =
        Fintype.card (T → Fin B) := by
      rw [← Finset.card_univ]
      have huniq : ∀ (v : Fin ((alpha * t) * B) → F) (b : Fin (alpha * t)),
          hammingWeight (blockSlice v b) = 1 → ∃ j : Fin B, blockSlice v b j ≠ 0 := by
        intro v b hw
        unfold hammingWeight at hw
        have hne : (Finset.univ.filter (fun j : Fin B => blockSlice v b j ≠ 0)).Nonempty := by
          rw [← Finset.card_pos, hw]; exact zero_lt_one
        rcases hne with ⟨j, hj⟩
        exact ⟨j, (Finset.mem_filter.mp hj).2⟩
      refine Finset.card_bij
        (fun v hv => fun b : T =>
          Classical.choose (huniq v b.1 (by
            have hact := (Finset.mem_filter.mp hv).2
            have hb : b.1 ∈ activeBlocks v := hact.symm ▸ b.2
            exact (Finset.mem_filter.mp hb).2)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ hEq
        have hmem₁ := (Finset.mem_filter.mp hv₁).1
        have hact₁ := (Finset.mem_filter.mp hv₁).2
        have hmem₂ := (Finset.mem_filter.mp hv₂).1
        have hact₂ := (Finset.mem_filter.mp hv₂).2
        simp only [binaryBlockAtMostOneSet, binaryExactWeightSet, Finset.mem_filter,
          Finset.mem_univ, true_and] at hmem₁ hmem₂
        funext idx
        set b := (finProdFinEquiv.symm idx).1
        set j := (finProdFinEquiv.symm idx).2
        have hidx : idx = finProdFinEquiv (b, j) := (Equiv.apply_symm_apply _ idx).symm
        rw [hidx]
        show blockSlice v₁ b j = blockSlice v₂ b j
        by_cases hb : b ∈ T
        · have hb₁ : b ∈ activeBlocks v₁ := hact₁.symm ▸ hb
          have hb₂ : b ∈ activeBlocks v₂ := hact₂.symm ▸ hb
          have hw₁ : hammingWeight (blockSlice v₁ b) = 1 := (Finset.mem_filter.mp hb₁).2
          have hw₂ : hammingWeight (blockSlice v₂ b) = 1 := (Finset.mem_filter.mp hb₂).2
          set j₁ := Classical.choose (huniq v₁ b hw₁)
          set j₂ := Classical.choose (huniq v₂ b hw₂)
          have hj₁ne : blockSlice v₁ b j₁ ≠ 0 := Classical.choose_spec (huniq v₁ b hw₁)
          have hj₂ne : blockSlice v₂ b j₂ ≠ 0 := Classical.choose_spec (huniq v₂ b hw₂)
          have hjEq : j₁ = j₂ := congrFun hEq ⟨b, hb⟩
          have hcard1 : ∀ (v : Fin ((alpha * t) * B) → F) (j₀ : Fin B),
              hammingWeight (blockSlice v b) = 1 → blockSlice v b j₀ ≠ 0 →
              ∀ j' : Fin B, j' ≠ j₀ → blockSlice v b j' = 0 := by
            intro v j₀ hw hj₀ j' hne
            by_contra hne0
            have hsub : ({j₀, j'} : Finset (Fin B)) ⊆
                Finset.univ.filter (fun k : Fin B => blockSlice v b k ≠ 0) := by
              intro k hk
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl <;> simp [hj₀, hne0]
            have hle := Finset.card_le_card hsub
            rw [Finset.card_pair hne.symm] at hle
            exact absurd (le_trans hle hw.le) (by omega)
          by_cases hjj : j = j₁
          · rw [hjj]
            have h1 : blockSlice v₁ b j₁ = 1 :=
              (hmem₁.1.1 (finProdFinEquiv (b, j₁))).resolve_left hj₁ne
            have h2 : blockSlice v₂ b j₁ = 1 :=
              (hmem₂.1.1 (finProdFinEquiv (b, j₁))).resolve_left (hjEq ▸ hj₂ne)
            rw [h1, h2]
          · rw [hcard1 v₁ j₁ hw₁ hj₁ne j hjj, hcard1 v₂ j₂ hw₂ hj₂ne j (hjEq ▸ hjj)]
        · have hw₁ : hammingWeight (blockSlice v₁ b) = 0 := by
            have hle := hmem₁.2 b
            have hne1 : hammingWeight (blockSlice v₁ b) ≠ 1 := by
              intro h1; exact hb (hact₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            omega
          have hw₂ : hammingWeight (blockSlice v₂ b) = 0 := by
            have hle := hmem₂.2 b
            have hne1 : hammingWeight (blockSlice v₂ b) ≠ 1 := by
              intro h1; exact hb (hact₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            omega
          have hz₁ : blockSlice v₁ b j = 0 := by
            by_contra hne
            have hpos : 0 < hammingWeight (blockSlice v₁ b) :=
              Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
            omega
          have hz₂ : blockSlice v₂ b j = 0 := by
            by_contra hne
            have hpos : 0 < hammingWeight (blockSlice v₂ b) :=
              Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
            omega
          rw [hz₁, hz₂]
      · intro pos _
        let v : Fin ((alpha * t) * B) → F := fun idx =>
          let bj := finProdFinEquiv.symm idx
          if h : bj.1 ∈ T then (if bj.2 = pos ⟨bj.1, h⟩ then 1 else 0) else 0
        have hslice : ∀ b : Fin (alpha * t),
            blockSlice v b = fun j : Fin B =>
              if h : b ∈ T then (if j = pos ⟨b, h⟩ then 1 else 0) else 0 := by
          intro b; funext j
          unfold blockSlice
          dsimp only [v]
          rw [Equiv.symm_apply_apply]
        have hwB : ∀ b : Fin (alpha * t),
            hammingWeight (blockSlice v b) = if b ∈ T then 1 else 0 := by
          intro b
          rw [hslice b]
          by_cases hb : b ∈ T
          · rw [ite_eq_left hb]
            have hfilt : Finset.univ.filter (fun j : Fin B =>
                (if h : b ∈ T then (if j = pos ⟨b, h⟩ then (1 : F) else 0) else 0) ≠ 0) =
                {pos ⟨b, hb⟩} := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, dite_eq_left hb,
                Finset.mem_singleton]
              by_cases hjp : j = pos ⟨b, hb⟩ <;> simp [hjp]
            unfold hammingWeight; rw [hfilt, Finset.card_singleton]
          · rw [ite_eq_right hb]
            unfold hammingWeight
            simp [hb]
        have hactV : activeBlocks v = T := by
          ext b
          simp only [activeBlocks, Finset.mem_filter, Finset.mem_univ, true_and, hwB b]
          by_cases hb : b ∈ T <;> simp [hb]
        have hvMem : v ∈ (binaryBlockAtMostOneSet F t B alpha).filter (fun w => activeBlocks w = T) := by
          simp only [Finset.mem_filter, binaryBlockAtMostOneSet, binaryExactWeightSet,
            Finset.mem_univ, true_and]
          refine ⟨⟨⟨fun idx => ?_, ?_⟩, fun b => ?_⟩, hactV⟩
          · dsimp only [v]
            split_ifs <;> simp
          · rw [hammingWeight_eq_sum_blockSlice]
            simp_rw [hwB]
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, smul_eq_mul, mul_one, hTcard]
          · rw [hwB b]; split_ifs <;> omega
        refine ⟨v, hvMem, ?_⟩
        funext ⟨b, hb⟩
        have hw1 : hammingWeight (blockSlice v b) = 1 := by rw [hwB b, ite_eq_left hb]
        have hspec := Classical.choose_spec (huniq v b hw1)
        have hval := congrFun (hslice b) (Classical.choose (huniq v b hw1))
        rw [hval, dite_eq_left hb] at hspec
        by_contra hne
        simp [hne] at hspec
    rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hTcard]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem binaryBlockAtMostOneSet_nonempty (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {t B alpha : ℕ} (hB : 1 ≤ B) (hα : 1 ≤ alpha) :
    (binaryBlockAtMostOneSet F t B alpha).Nonempty := by
  rw [← Finset.card_pos, binaryBlockAtMostOneSet_card]
  exact Nat.mul_pos (Nat.choose_pos (by nlinarith)) (pow_pos (by omega) t)

/-- Elementary convexity bound `4^{-x} ≤ 1 - x` for `0 ≤ x ≤ 1 / 2` (`LWYY24` Thm 2 proof). -/
private theorem four_rpow_neg_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (4 : ℝ) ^ (-x) ≤ 1 - x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
    (by linarith : 0 ≤ 1 - 2 * x) (by linarith : 0 ≤ 2 * x) (by ring : (1 - 2 * x) + 2 * x = 1)
  have hlhs : Real.exp ((1 - 2 * x) • (0 : ℝ) + (2 * x) • (-Real.log 2)) = (4 : ℝ) ^ (-x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hlog4]
    congr 1; simp only [smul_eq_mul]; ring
  have hrhs : (1 - 2 * x) • Real.exp 0 + (2 * x) • Real.exp (-Real.log 2) = 1 - x := by
    simp only [smul_eq_mul, Real.exp_zero, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [hlhs, hrhs] at hconv
  exact hconv

theorem le_mul_mul_of_pos {t B alpha : ℕ} (hB : 1 ≤ B) (hα : 1 ≤ alpha) :
    t ≤ (alpha * t) * B :=
  le_trans (Nat.le_mul_of_pos_left t hα) (Nat.le_mul_of_pos_right (alpha * t) hB)

/-- **Exact Collision-Free Probability Lower Bound (`LWYY24` Theorem 2)**:
For `B ≥ 1`, `alpha ≥ 2`, and ANY `t : ℕ`:
  `2^{-t / α} ≤ (C(α t, t) · B^t) / C(α t B, t)`!
Equivalently, `|binaryExactWeightSet| / |binaryBlockAtMostOneSet| ≤ 2^{t / α}`! -/
theorem lwyy24_block_atMostOne_prob_ge (t B alpha : ℕ) (hB : 1 ≤ B) (hα : 2 ≤ alpha) :
    (2 : ℝ) ^ (-(t : ℝ) / (alpha : ℝ)) ≤
      ((Nat.choose (alpha * t) t * B ^ t : ℕ) : ℝ) / (Nat.choose ((alpha * t) * B) t : ℝ) := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have hαPos : (0 : ℝ) < (alpha : ℝ) := by exact_mod_cast (by omega : 0 < alpha)
    have htPos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hαtPos : (0 : ℝ) < ((alpha * t : ℕ) : ℝ) := by
      push_cast; exact mul_pos hαPos htPos
    have hchoosePos : (0 : ℝ) < (Nat.choose ((alpha * t) * B) t : ℝ) := by
      exact_mod_cast Nat.choose_pos (le_mul_mul_of_pos hB (by omega : 1 ≤ alpha))
    have hfactPos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
    -- Exact ratio as product over `i ∈ range t`.
    have hprodEq :
        ((Nat.choose (alpha * t) t * B ^ t : ℕ) : ℝ) / (Nat.choose ((alpha * t) * B) t : ℝ) =
        ∏ i ∈ Finset.range t,
          (((alpha * t - i : ℕ) : ℝ) * (B : ℝ)) / (((alpha * t * B - i : ℕ) : ℝ)) := by
      have hnum : (Nat.choose (alpha * t) t : ℝ) * (t.factorial : ℝ) =
          ∏ i ∈ Finset.range t, ((alpha * t - i : ℕ) : ℝ) := by
        have hnat : (alpha * t).descFactorial t = t.factorial * Nat.choose (alpha * t) t :=
          Nat.descFactorial_eq_factorial_mul_choose (alpha * t) t
        rw [Nat.descFactorial_eq_prod_range] at hnat
        have hcast : ((∏ i ∈ Finset.range t, (alpha * t - i) : ℕ) : ℝ) =
            ((t.factorial * Nat.choose (alpha * t) t : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        linarith
      have hden : (Nat.choose ((alpha * t) * B) t : ℝ) * (t.factorial : ℝ) =
          ∏ i ∈ Finset.range t, ((alpha * t * B - i : ℕ) : ℝ) := by
        have hnat : ((alpha * t) * B).descFactorial t = t.factorial * Nat.choose ((alpha * t) * B) t :=
          Nat.descFactorial_eq_factorial_mul_choose ((alpha * t) * B) t
        rw [Nat.descFactorial_eq_prod_range] at hnat
        have hcast : ((∏ i ∈ Finset.range t, ((alpha * t) * B - i) : ℕ) : ℝ) =
            ((t.factorial * Nat.choose ((alpha * t) * B) t : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        linarith
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← hnum, ← hden]
      push_cast
      field_simp [hchoosePos.ne', hfactPos.ne']
    rw [hprodEq]
    -- Each factor ≥ `1 - i / (alpha * t) ≥ 4^{-i / (alpha * t)}`.
    have hfactor : ∀ i ∈ Finset.range t,
        (4 : ℝ) ^ (-((i : ℝ) / ((alpha * t : ℕ) : ℝ))) ≤
          (((alpha * t - i : ℕ) : ℝ) * (B : ℝ)) / (((alpha * t * B - i : ℕ) : ℝ)) := by
      intro i hi
      have hilt : i < t := Finset.mem_range.mp hi
      have hiLeαt : i ≤ alpha * t := by nlinarith
      have hiLtαtB : i < alpha * t * B := by nlinarith
      have hx0 : 0 ≤ (i : ℝ) / ((alpha * t : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hαtPos.le
      have hx1 : (i : ℝ) / ((alpha * t : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hαtPos (by norm_num)]
        have : (2 * i : ℕ) ≤ alpha * t := by nlinarith
        have hR : ((2 * i : ℕ) : ℝ) ≤ ((alpha * t : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hR ⊢; linarith
      have hdenPos : (0 : ℝ) < ((alpha * t * B - i : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < alpha * t * B - i)
      have hdenLe : ((alpha * t * B - i : ℕ) : ℝ) ≤ ((alpha * t : ℕ) : ℝ) * (B : ℝ) := by
        have hnat : alpha * t * B - i ≤ alpha * t * B := Nat.sub_le _ _
        have hR : ((alpha * t * B - i : ℕ) : ℝ) ≤ ((alpha * t * B : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [Nat.cast_mul] using hR
      have h1sub :
          1 - (i : ℝ) / ((alpha * t : ℕ) : ℝ) =
          (((alpha * t - i : ℕ) : ℝ) * (B : ℝ)) / (((alpha * t : ℕ) : ℝ) * (B : ℝ)) := by
        rw [Nat.cast_sub hiLeαt]
        field_simp [hαtPos.ne', hBpos.ne']
      calc (4 : ℝ) ^ (-((i : ℝ) / ((alpha * t : ℕ) : ℝ)))
          ≤ 1 - (i : ℝ) / ((alpha * t : ℕ) : ℝ) := four_rpow_neg_le_one_sub hx0 hx1
        _ = (((alpha * t - i : ℕ) : ℝ) * (B : ℝ)) / (((alpha * t : ℕ) : ℝ) * (B : ℝ)) := h1sub
        _ ≤ (((alpha * t - i : ℕ) : ℝ) * (B : ℝ)) / (((alpha * t * B - i : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hBpos.le) hdenPos hdenLe
    have hprodLe :
        (∏ i ∈ Finset.range t, (4 : ℝ) ^ (-((i : ℝ) / ((alpha * t : ℕ) : ℝ)))) ≤
        ∏ i ∈ Finset.range t,
          (((alpha * t - i : ℕ) : ℝ) * (B : ℝ)) / (((alpha * t * B - i : ℕ) : ℝ)) := by
      have hgen : ∀ s : Finset ℕ, (∀ i ∈ s, i ∈ Finset.range t) →
          (∏ i ∈ s, (4 : ℝ) ^ (-((i : ℝ) / ((alpha * t : ℕ) : ℝ)))) ≤
          ∏ i ∈ s, (((alpha * t - i : ℕ) : ℝ) * (B : ℝ)) / (((alpha * t * B - i : ℕ) : ℝ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hmem
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hfactor a (hmem a (Finset.mem_insert_self a s)))
            (ih fun i hi => hmem i (Finset.mem_insert_of_mem hi))
            (Finset.prod_nonneg fun _ _ => by positivity)
            (le_trans (by positivity) (hfactor a (hmem a (Finset.mem_insert_self a s))))
      exact hgen (Finset.range t) fun _ hi => hi
    have hprod4 :
        (∏ i ∈ Finset.range t, (4 : ℝ) ^ (-((i : ℝ) / ((alpha * t : ℕ) : ℝ)))) =
        (2 : ℝ) ^ (-(((t : ℝ) - 1) / (alpha : ℝ))) := by
      rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hsumId : (∑ i ∈ Finset.range t, (i : ℝ)) = (t : ℝ) * ((t : ℝ) - 1) / 2 := by
        have hnat := Finset.sum_range_id t
        have h2 : 2 * ∑ i ∈ Finset.range t, i = t * (t - 1) := by
          rw [hnat]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
        have hR : (2 : ℝ) * ∑ i ∈ Finset.range t, (i : ℝ) = (t : ℝ) * ((t : ℝ) - 1) := by
          have hc : ((2 * ∑ i ∈ Finset.range t, i : ℕ) : ℝ) = ((t * (t - 1) : ℕ) : ℝ) := by
            exact_mod_cast h2
          rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub ht1] at hc
          simpa using hc
        linarith
      have hexp :
          (∑ i ∈ Finset.range t, -((i : ℝ) / ((alpha * t : ℕ) : ℝ))) =
          -(((t : ℝ) - 1) / (2 * (alpha : ℝ))) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_div, hsumId]
        push_cast
        field_simp [hαPos.ne', htPos.ne']
      rw [hexp, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      congr 1; field_simp [hαPos.ne']
    have hmono : (2 : ℝ) ^ (-(t : ℝ) / (alpha : ℝ)) ≤ (2 : ℝ) ^ (-(((t : ℝ) - 1) / (alpha : ℝ))) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (by linarith) hαPos.le
    exact le_trans hmono (hprod4 ▸ hprodLe)

/-! #### Search-LPN Game & Zero-Loss Field Error-Free Sample Lifting -/

/-- Exact real secret-recovery probability `Pr_{A, s, e}[S(A, A s + e) = s]` of a randomized
search solver `S` on `Search_R(n, m, χ)`. -/
def searchAdv (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] (n m : ℕ)
    (χ : PMF (Fin m → R))
    (S : Matrix (Fin m) (Fin n) R × (Fin m → R) → PMF (Fin n → R)) : ℝ :=
  (((unifPMF (Matrix (Fin m) (Fin n) R)).bind fun A =>
    (unifPMF (Fin n → R)).bind fun s =>
      χ.bind fun e =>
        (S (A, A *ᵥ s + e)).map fun s' => decide (s' = s)) true).toReal

theorem searchAdv_nonneg (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] (n m : ℕ)
    (χ : PMF (Fin m → R))
    (S : Matrix (Fin m) (Fin n) R × (Fin m → R) → PMF (Fin n → R)) :
    0 ≤ searchAdv R n m χ S :=
  pmf_toReal_nonneg _ true

/-- One-step ZERO-LOSS search-LPN error-free sample reduction over any finite field `F`:
draws uniform `z : Fin (n + 1) → F`.
- If `∃ j, z j ≠ 0`, pivots on `j₀` with `u = z j₀ ≠ 0`, embeds `(A, b)` into `(n + 1, m + 1)`,
  runs `S`, and projects `s' ∘ j₀.succAbove`.
- If `z = 0`, appends a uniform column `c` and uniform last coordinate `s_last` with zero final
  sample `(0, 0)`, runs `S`, and projects `s' ∘ Fin.castSucc`. -/
def errorFreeOneSampleSearchRed {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n m : ℕ}
    (S : Matrix (Fin (m + 1)) (Fin (n + 1)) F × (Fin (m + 1) → F) → PMF (Fin (n + 1) → F)) :
    Matrix (Fin m) (Fin n) F × (Fin m → F) → PMF (Fin n → F) :=
  fun (A, b) =>
    (unifPMF (Fin (n + 1) → F)).bind fun z =>
      if h : ∃ j : Fin (n + 1), z j ≠ 0 then
        let j₀ : Fin (n + 1) := Classical.choose h
        let uInv : F := (z j₀)⁻¹
        (unifPMF (Fin m → F)).bind fun c =>
          (unifPMF F).bind fun t =>
            let Atop : Matrix (Fin m) (Fin (n + 1)) F :=
              Matrix.of fun i => Fin.insertNth (α := fun _ => F) j₀ (c i)
                (fun j => A i j + c i * uInv * z (j₀.succAbove j))
            let A' : Matrix (Fin (m + 1)) (Fin (n + 1)) F := matSnocRow Atop z
            let b' : Fin (m + 1) → F :=
              Fin.snoc (α := fun _ => F) (fun i => b i + c i * uInv * t) t
            (S (A', b')).map fun s' j => s' (j₀.succAbove j)
      else
        (unifPMF (Fin m → F)).bind fun c =>
          (unifPMF F).bind fun s_last =>
            let Atop : Matrix (Fin m) (Fin (n + 1)) F :=
              Matrix.of fun i => Fin.snoc (α := fun _ => F) (fun j => A i j) (c i)
            let A' : Matrix (Fin (m + 1)) (Fin (n + 1)) F := matSnocRow Atop 0
            let b' : Fin (m + 1) → F :=
              Fin.snoc (α := fun _ => F) (fun i => b i + s_last * c i) 0
            (S (A', b')).map fun s' j => s' (Fin.castSucc j)

private theorem pmf_map_decide_le {α : Type*} [Fintype α] (p : PMF α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ a : α, P a → Q a) :
    ((p.map fun a => decide (P a)) true).toReal ≤ ((p.map fun a => decide (Q a)) true).toReal := by
  rw [pmf_map_pure_bool_toReal, pmf_map_pure_bool_toReal]
  refine Finset.sum_le_sum fun a _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (pmf_toReal_nonneg p a)
  by_cases hP : P a
  · simp [hP, hPQ a hP]
  · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> norm_num

private theorem snocColMat_bijective {R : Type*} {m n : ℕ} :
    Function.Bijective (fun Ac : Matrix (Fin m) (Fin n) R × (Fin m → R) =>
      Matrix.of (fun i => Fin.snoc (α := fun _ => R) (fun j => Ac.1 i j) (Ac.2 i))) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A₁, c₁⟩ ⟨A₂, c₂⟩ hEq
    refine Prod.ext (by ext i j; simpa using congrFun (congrFun hEq i) (Fin.castSucc j))
      (by ext i; simpa using congrFun (congrFun hEq i) (Fin.last n))
  · intro Atop
    refine ⟨(fun i j => Atop i (Fin.castSucc j), fun i => Atop i (Fin.last n)), ?_⟩
    ext i k
    refine Fin.lastCases (by simp) (fun j => by simp) k

private theorem snocVec_bijective {R : Type*} {n : ℕ} :
    Function.Bijective (fun st : (Fin n → R) × R =>
      Fin.snoc (α := fun _ => R) st.1 st.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ hEq
    refine Prod.ext (by ext j; simpa using congrFun hEq (Fin.castSucc j))
      (by simpa using congrFun hEq (Fin.last n))
  · intro s'
    refine ⟨(fun j => s' (Fin.castSucc j), s' (Fin.last n)), ?_⟩
    ext k
    refine Fin.lastCases (by simp) (fun j => by simp) k

/-- **Zero-Loss One-Step Search-LPN Error-Free Sample Reduction over Any Finite Field `F`**:
  `searchAdv F (n + 1) (m + 1) (extendZeroPMF m 1 χ) S ≤ searchAdv F n m χ (errorFreeOneSampleSearchRed S)`! -/
theorem error_free_one_sample_search_pmf (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n m : ℕ) (χ : PMF (Fin m → F))
    (S : Matrix (Fin (m + 1)) (Fin (n + 1)) F × (Fin (m + 1) → F) → PMF (Fin (n + 1) → F)) :
    searchAdv F (n + 1) (m + 1) (extendZeroPMF m 1 χ) S ≤
      searchAdv F n m χ (errorFreeOneSampleSearchRed S) := by
  let unifZ := unifPMF (Fin (n + 1) → F)
  let unifAtop := unifPMF (Matrix (Fin m) (Fin (n + 1)) F)
  let unifS' := unifPMF (Fin (n + 1) → F)
  have hsplitA :
      (prodPMF unifZ unifAtop).map (fun zA => matSnocRow zA.2 zA.1) =
      unifPMF (Matrix (Fin (m + 1)) (Fin (n + 1)) F) := by
    rw [prodPMF_unif]
    refine unifPMF_map_bijective _ ?_
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun A' => (A' (Fin.last m), Matrix.of fun i => A' (Fin.castSucc i)),
        fun ⟨z, Atop⟩ => Prod.ext (by ext j; simp) (by ext i j; simp),
        fun A' => by ext i j; refine Fin.lastCases (by simp) (fun i₀ => by simp) i⟩
  let condTgt (z : Fin (n + 1) → F) : PMF Bool :=
    unifAtop.bind fun Atop => unifS'.bind fun s' => χ.bind fun e =>
      (S (matSnocRow Atop z, Fin.snoc (α := fun _ => F) (Atop *ᵥ s' + e) (z ⬝ᵥ s'))).map
        fun sHat => decide (sHat = s')
  have hTgtEq :
      ((unifPMF (Matrix (Fin (m + 1)) (Fin (n + 1)) F)).bind fun A' =>
        unifS'.bind fun s' => (extendZeroPMF m 1 χ).bind fun e' =>
          (S (A', A' *ᵥ s' + e')).map fun sHat => decide (sHat = s')) =
      unifZ.bind condTgt := by
    unfold extendZeroPMF condTgt
    rw [← hsplitA]
    simp only [prodPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun z => ?_)
    refine congrArg _ (funext fun Atop => ?_)
    refine congrArg _ (funext fun s' => ?_)
    refine congrArg _ (funext fun e => ?_)
    congr 1; congr 1
    refine Prod.ext rfl ?_
    rw [extendZeroPMF_one_eq_snoc]
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Matrix.mulVec, dotProduct]
    · intro i₀; simp [Matrix.mulVec, dotProduct]
  -- Pull `z` to the outside on the reduction side and compare per `z`!
  let condRed (z : Fin (n + 1) → F) : PMF Bool :=
    (unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
      (unifPMF (Fin n → F)).bind fun s =>
        χ.bind fun e =>
          if h : ∃ j : Fin (n + 1), z j ≠ 0 then
            let j₀ := Classical.choose h
            let uInv := (z j₀)⁻¹
            (unifPMF (Fin m → F)).bind fun c => (unifPMF F).bind fun t =>
              (S (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => F) j₀ (c i)
                    (fun j => A i j + c i * uInv * z (j₀.succAbove j))) z,
                  Fin.snoc (α := fun _ => F) (fun i => (A *ᵥ s + e) i + c i * uInv * t) t)).map
                fun sHat => decide ((fun j => sHat (j₀.succAbove j)) = s)
          else
            (unifPMF (Fin m → F)).bind fun c => (unifPMF F).bind fun s_last =>
              (S (matSnocRow (Matrix.of fun i => Fin.snoc (α := fun _ => F) (fun j => A i j) (c i)) 0,
                  Fin.snoc (α := fun _ => F) (fun i => (A *ᵥ s + e) i + s_last * c i) 0)).map
                fun sHat => decide ((fun j => sHat (Fin.castSucc j)) = s)
  have hRedEq :
      ((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
        (unifPMF (Fin n → F)).bind fun s => χ.bind fun e =>
          (errorFreeOneSampleSearchRed S (A, A *ᵥ s + e)).map fun sHat => decide (sHat = s)) =
      unifZ.bind condRed := by
    unfold errorFreeOneSampleSearchRed condRed
    let body (A : Matrix (Fin m) (Fin n) F) (s : Fin n → F) (e : Fin m → F)
        (z : Fin (n + 1) → F) : PMF Bool :=
      if h : ∃ j : Fin (n + 1), z j ≠ 0 then
        let j₀ := Classical.choose h
        let uInv := (z j₀)⁻¹
        (unifPMF (Fin m → F)).bind fun c => (unifPMF F).bind fun t =>
          (S (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => F) j₀ (c i)
                (fun j => A i j + c i * uInv * z (j₀.succAbove j))) z,
              Fin.snoc (α := fun _ => F) (fun i => (A *ᵥ s + e) i + c i * uInv * t) t)).map
            fun sHat => decide ((fun j => sHat (j₀.succAbove j)) = s)
      else
        (unifPMF (Fin m → F)).bind fun c => (unifPMF F).bind fun s_last =>
          (S (matSnocRow (Matrix.of fun i => Fin.snoc (α := fun _ => F) (fun j => A i j) (c i)) 0,
              Fin.snoc (α := fun _ => F) (fun i => (A *ᵥ s + e) i + s_last * c i) 0)).map
            fun sHat => decide ((fun j => sHat (Fin.castSucc j)) = s)
    have hmapStep : ∀ (A : Matrix (Fin m) (Fin n) F) (s : Fin n → F) (e : Fin m → F),
        ((unifZ.bind fun z =>
          if h : ∃ j : Fin (n + 1), z j ≠ 0 then
            let j₀ := Classical.choose h
            let uInv := (z j₀)⁻¹
            (unifPMF (Fin m → F)).bind fun c => (unifPMF F).bind fun t =>
              (S (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => F) j₀ (c i)
                    (fun j => A i j + c i * uInv * z (j₀.succAbove j))) z,
                  Fin.snoc (α := fun _ => F) (fun i => (A *ᵥ s + e) i + c i * uInv * t) t)).map
                fun s' j => s' (j₀.succAbove j)
          else
            (unifPMF (Fin m → F)).bind fun c => (unifPMF F).bind fun s_last =>
              (S (matSnocRow (Matrix.of fun i => Fin.snoc (α := fun _ => F) (fun j => A i j) (c i)) 0,
                  Fin.snoc (α := fun _ => F) (fun i => (A *ᵥ s + e) i + s_last * c i) 0)).map
                fun s' j => s' (Fin.castSucc j)).map fun sHat => decide (sHat = s)) =
        unifZ.bind (body A s e) := by
      intro A s e
      rw [PMF.map_bind]
      refine congrArg _ (funext fun z => ?_)
      dsimp only [body]
      by_cases h : ∃ j : Fin (n + 1), z j ≠ 0
      · simp only [dite_eq_left h, PMF.map_bind, PMF.map_comp, Function.comp_def]
      · simp only [dite_eq_right h, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine (congrArg _ (funext fun A => congrArg _ (funext fun s => congrArg _ (funext fun e =>
      hmapStep A s e)))).trans ?_
    have hcomm1 : ∀ A : Matrix (Fin m) (Fin n) F,
        ((unifPMF (Fin n → F)).bind fun s => χ.bind fun e => unifZ.bind (body A s e)) =
        (unifZ.bind fun z => (unifPMF (Fin n → F)).bind fun s => χ.bind fun e => body A s e z) := by
      intro A
      have h2 : ∀ s : Fin n → F,
          (χ.bind fun e => unifZ.bind (body A s e)) =
          (unifZ.bind fun z => χ.bind fun e => body A s e z) :=
        fun s => PMF.bind_comm χ unifZ _
      refine (congrArg _ (funext fun s => h2 s)).trans ?_
      exact PMF.bind_comm (unifPMF (Fin n → F)) unifZ _
    refine (congrArg _ (funext fun A => hcomm1 A)).trans ?_
    exact PMF.bind_comm (unifPMF (Matrix (Fin m) (Fin n) F)) unifZ _
  -- Per `z`, prove `(condTgt z true).toReal ≤ (condRed z true).toReal`!
  have hperZ : ∀ z : Fin (n + 1) → F, (condTgt z true).toReal ≤ (condRed z true).toReal := by
    intro z
    by_cases h : ∃ j : Fin (n + 1), z j ≠ 0
    · set j₀ : Fin (n + 1) := Classical.choose h
      have hj₀ne : z j₀ ≠ 0 := Classical.choose_spec h
      set u : Fˣ := Units.mk0 (z j₀) hj₀ne
      have hu : (u : F) = z j₀ := rfl
      have huInv : ((u⁻¹ : Fˣ) : F) = (z j₀)⁻¹ := rfl
      have hAtopBij :
          (prodPMF (unifPMF (Matrix (Fin m) (Fin n) F)) (unifPMF (Fin m → F))).map
            (fun Ac => Matrix.of (fun i => Fin.insertNth (α := fun _ => F) j₀ (Ac.2 i)
              (fun j => Ac.1 i j + Ac.2 i * (z j₀)⁻¹ * z (j₀.succAbove j)))) = unifAtop := by
        rw [prodPMF_unif]
        exact unifPMF_map_bijective _ (errorFreeTopMat_bijective j₀ u z)
      have hSbij :
          (prodPMF (unifPMF (Fin n → F)) (unifPMF F)).map
            (fun st => Fin.insertNth (α := fun _ => F) j₀
              ((z j₀)⁻¹ * (st.2 - ∑ j : Fin n, z (j₀.succAbove j) * st.1 j)) st.1) = unifS' := by
        rw [prodPMF_unif]
        exact unifPMF_map_bijective _ (errorFreeSecret_bijective j₀ u z hu)
      -- Rewrite `condTgt z` via both bijections!
      have hTgtZ :
          condTgt z =
          (unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
            (unifPMF (Fin m → F)).bind fun c =>
              (unifPMF (Fin n → F)).bind fun s =>
                (unifPMF F).bind fun t =>
                  χ.bind fun e =>
                    let Atop : Matrix (Fin m) (Fin (n + 1)) F :=
                      Matrix.of fun i => Fin.insertNth (α := fun _ => F) j₀ (c i)
                        (fun j => A i j + c i * (z j₀)⁻¹ * z (j₀.succAbove j))
                    let s' : Fin (n + 1) → F :=
                      Fin.insertNth (α := fun _ => F) j₀
                        ((z j₀)⁻¹ * (t - ∑ j : Fin n, z (j₀.succAbove j) * s j)) s
                    (S (matSnocRow Atop z,
                        Fin.snoc (α := fun _ => F) (fun i => (A *ᵥ s + e) i + c i * (z j₀)⁻¹ * t) t)).map
                      fun sHat => decide (sHat = s') := by
        unfold condTgt
        rw [← hAtopBij, ← hSbij]
        simp only [prodPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
        simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
        refine congrArg _ (funext fun A => ?_)
        refine congrArg _ (funext fun c => ?_)
        refine congrArg _ (funext fun s => ?_)
        refine congrArg _ (funext fun t => ?_)
        refine congrArg _ (funext fun e => ?_)
        congr 1; congr 1; refine Prod.ext rfl ?_
        have htop :
            (Matrix.of fun i => Fin.insertNth (α := fun _ => F) j₀ (c i)
              (fun j => A i j + c i * (z j₀)⁻¹ * z (j₀.succAbove j))) *ᵥ
              Fin.insertNth (α := fun _ => F) j₀
                ((z j₀)⁻¹ * (t - ∑ j : Fin n, z (j₀.succAbove j) * s j)) s + e =
            fun i => (A *ᵥ s + e) i + c i * (z j₀)⁻¹ * t := by
          funext i
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
          rw [Fin.sum_univ_succAbove _ j₀, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
          simp_rw [Fin.insertNth_apply_succAbove]
          have hsum : ∑ j : Fin n, (A i j + c i * (z j₀)⁻¹ * z (j₀.succAbove j)) * s j =
              (∑ j : Fin n, A i j * s j) +
              c i * (z j₀)⁻¹ * (∑ j : Fin n, z (j₀.succAbove j) * s j) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [hsum]; ring
        have hbot :
            z ⬝ᵥ Fin.insertNth (α := fun _ => F) j₀
              ((z j₀)⁻¹ * (t - ∑ j : Fin n, z (j₀.succAbove j) * s j)) s = t := by
          simp only [dotProduct]
          rw [Fin.sum_univ_succAbove _ j₀, Fin.insertNth_apply_same]
          simp_rw [Fin.insertNth_apply_succAbove]
          rw [← mul_assoc, mul_inv_cancel₀ hj₀ne, one_mul, sub_add_cancel]
        rw [htop, hbot]
      have hRedZ :
          condRed z =
          (unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
            (unifPMF (Fin m → F)).bind fun c =>
              (unifPMF (Fin n → F)).bind fun s =>
                (unifPMF F).bind fun t =>
                  χ.bind fun e =>
                    let Atop : Matrix (Fin m) (Fin (n + 1)) F :=
                      Matrix.of fun i => Fin.insertNth (α := fun _ => F) j₀ (c i)
                        (fun j => A i j + c i * (z j₀)⁻¹ * z (j₀.succAbove j))
                    (S (matSnocRow Atop z,
                        Fin.snoc (α := fun _ => F) (fun i => (A *ᵥ s + e) i + c i * (z j₀)⁻¹ * t) t)).map
                      fun sHat => decide ((fun j => sHat (j₀.succAbove j)) = s) := by
        unfold condRed
        simp only [dite_eq_left h]
        refine congrArg _ (funext fun A => ?_)
        have h1 : ∀ s : Fin n → F,
            (χ.bind fun e => (unifPMF (Fin m → F)).bind fun c => (unifPMF F).bind fun t =>
              (S (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => F) j₀ (c i)
                    (fun j => A i j + c i * (z j₀)⁻¹ * z (j₀.succAbove j))) z,
                  Fin.snoc (α := fun _ => F) (fun i => (A *ᵥ s + e) i + c i * (z j₀)⁻¹ * t) t)).map
                fun sHat => decide ((fun j => sHat (j₀.succAbove j)) = s)) =
            ((unifPMF (Fin m → F)).bind fun c => (unifPMF F).bind fun t => χ.bind fun e =>
              (S (matSnocRow (Matrix.of fun i => Fin.insertNth (α := fun _ => F) j₀ (c i)
                    (fun j => A i j + c i * (z j₀)⁻¹ * z (j₀.succAbove j))) z,
                  Fin.snoc (α := fun _ => F) (fun i => (A *ᵥ s + e) i + c i * (z j₀)⁻¹ * t) t)).map
                fun sHat => decide ((fun j => sHat (j₀.succAbove j)) = s)) := by
          intro s
          rw [PMF.bind_comm χ (unifPMF (Fin m → F))]
          refine congrArg _ (funext fun c => ?_)
          exact PMF.bind_comm χ (unifPMF F) _
        refine (congrArg _ (funext fun s => h1 s)).trans ?_
        exact PMF.bind_comm (unifPMF (Fin n → F)) (unifPMF (Fin m → F)) _
      rw [hTgtZ, hRedZ]
      simp_rw [pmf_bind_toReal]
      refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ (pmf_toReal_nonneg _ _)
      refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (pmf_toReal_nonneg _ _)
      refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (pmf_toReal_nonneg _ _)
      refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (pmf_toReal_nonneg _ _)
      refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (pmf_toReal_nonneg _ _)
      refine pmf_map_decide_le _ _ _ fun sHat hsHat => ?_
      subst hsHat
      funext j
      exact Fin.insertNth_apply_succAbove _ _ _ _
    · -- Case 2: `z = 0`!
      have hz0 : z = 0 := by
        funext j; by_contra hne; exact h ⟨j, hne⟩
      subst hz0
      have hAtopBij :
          (prodPMF (unifPMF (Matrix (Fin m) (Fin n) F)) (unifPMF (Fin m → F))).map
            (fun Ac => Matrix.of (fun i => Fin.snoc (α := fun _ => F) (fun j => Ac.1 i j) (Ac.2 i))) =
          unifAtop := by
        rw [prodPMF_unif]; exact unifPMF_map_bijective _ snocColMat_bijective
      have hSbij :
          (prodPMF (unifPMF (Fin n → F)) (unifPMF F)).map
            (fun st => Fin.snoc (α := fun _ => F) st.1 st.2) = unifS' := by
        rw [prodPMF_unif]; exact unifPMF_map_bijective _ snocVec_bijective
      have hTgtZ :
          condTgt 0 =
          (unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
            (unifPMF (Fin m → F)).bind fun c =>
              (unifPMF (Fin n → F)).bind fun s =>
                (unifPMF F).bind fun s_last =>
                  χ.bind fun e =>
                    (S (matSnocRow (Matrix.of fun i => Fin.snoc (α := fun _ => F) (fun j => A i j) (c i)) 0,
                        Fin.snoc (α := fun _ => F) (fun i => (A *ᵥ s + e) i + s_last * c i) 0)).map
                      fun sHat => decide (sHat = Fin.snoc (α := fun _ => F) s s_last) := by
        unfold condTgt
        rw [← hAtopBij, ← hSbij]
        simp only [prodPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
        simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
        refine congrArg _ (funext fun A => ?_)
        refine congrArg _ (funext fun c => ?_)
        refine congrArg _ (funext fun s => ?_)
        refine congrArg _ (funext fun s_last => ?_)
        refine congrArg _ (funext fun e => ?_)
        congr 1; congr 1; refine Prod.ext rfl ?_
        have htop :
            (Matrix.of fun i => Fin.snoc (α := fun _ => F) (fun j => A i j) (c i)) *ᵥ
              Fin.snoc (α := fun _ => F) s s_last + e =
            fun i => (A *ᵥ s + e) i + s_last * c i := by
          funext i
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
            Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
          ring
        rw [htop, zero_dotProduct]
      have hRedZ :
          condRed 0 =
          (unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
            (unifPMF (Fin m → F)).bind fun c =>
              (unifPMF (Fin n → F)).bind fun s =>
                (unifPMF F).bind fun s_last =>
                  χ.bind fun e =>
                    (S (matSnocRow (Matrix.of fun i => Fin.snoc (α := fun _ => F) (fun j => A i j) (c i)) 0,
                        Fin.snoc (α := fun _ => F) (fun i => (A *ᵥ s + e) i + s_last * c i) 0)).map
                      fun sHat => decide ((fun j => sHat (Fin.castSucc j)) = s) := by
        unfold condRed
        simp only [dite_eq_right h]
        refine congrArg _ (funext fun A => ?_)
        have h1 : ∀ s : Fin n → F,
            (χ.bind fun e => (unifPMF (Fin m → F)).bind fun c => (unifPMF F).bind fun s_last =>
              (S (matSnocRow (Matrix.of fun i => Fin.snoc (α := fun _ => F) (fun j => A i j) (c i)) 0,
                  Fin.snoc (α := fun _ => F) (fun i => (A *ᵥ s + e) i + s_last * c i) 0)).map
                fun sHat => decide ((fun j => sHat (Fin.castSucc j)) = s)) =
            ((unifPMF (Fin m → F)).bind fun c => (unifPMF F).bind fun s_last => χ.bind fun e =>
              (S (matSnocRow (Matrix.of fun i => Fin.snoc (α := fun _ => F) (fun j => A i j) (c i)) 0,
                  Fin.snoc (α := fun _ => F) (fun i => (A *ᵥ s + e) i + s_last * c i) 0)).map
                fun sHat => decide ((fun j => sHat (Fin.castSucc j)) = s)) := by
          intro s
          rw [PMF.bind_comm χ (unifPMF (Fin m → F))]
          refine congrArg _ (funext fun c => ?_)
          exact PMF.bind_comm χ (unifPMF F) _
        refine (congrArg _ (funext fun s => h1 s)).trans ?_
        exact PMF.bind_comm (unifPMF (Fin n → F)) (unifPMF (Fin m → F)) _
      rw [hTgtZ, hRedZ]
      simp_rw [pmf_bind_toReal]
      refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ (pmf_toReal_nonneg _ _)
      refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (pmf_toReal_nonneg _ _)
      refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (pmf_toReal_nonneg _ _)
      refine Finset.sum_le_sum fun s_last _ => mul_le_mul_of_nonneg_left ?_ (pmf_toReal_nonneg _ _)
      refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (pmf_toReal_nonneg _ _)
      refine pmf_map_decide_le _ _ _ fun sHat hsHat => ?_
      subst hsHat
      funext j
      exact Fin.snoc_castSucc _ _ _
  unfold searchAdv
  rw [hTgtEq, hRedEq, pmf_bind_toReal, pmf_bind_toReal]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hperZ z) (pmf_toReal_nonneg _ _)

/-- Iterated `J`-step ZERO-LOSS search-LPN error-free sample reduction over any finite field `F`. -/
def errorFreeIterSearchRed {F : Type*} [Field F] [Fintype F] [DecidableEq F] {nSrc m : ℕ} :
    (J : ℕ) →
    (Matrix (Fin (m + J)) (Fin (nSrc + J)) F × (Fin (m + J) → F) → PMF (Fin (nSrc + J) → F)) →
    (Matrix (Fin m) (Fin nSrc) F × (Fin m → F) → PMF (Fin nSrc → F))
  | 0, S => S
  | J + 1, S => errorFreeIterSearchRed J (errorFreeOneSampleSearchRed S)

/-- **Iterated `J`-Step Zero-Loss Search-LPN Error-Free Sample Reduction over Any Finite Field `F`**:
  `searchAdv F (nSrc + J) (m + J) (extendZeroPMF m J χ) S ≤ searchAdv F nSrc m χ (errorFreeIterSearchRed J S)`! -/
theorem error_free_samples_search_pmf (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (nSrc m J : ℕ) (χ : PMF (Fin m → F))
    (S : Matrix (Fin (m + J)) (Fin (nSrc + J)) F × (Fin (m + J) → F) → PMF (Fin (nSrc + J) → F)) :
    searchAdv F (nSrc + J) (m + J) (extendZeroPMF m J χ) S ≤
      searchAdv F nSrc m χ (errorFreeIterSearchRed J S) := by
  induction J with
  | zero => simp [errorFreeIterSearchRed, extendZeroPMF_zero]
  | succ J ih =>
    have hstep := error_free_one_sample_search_pmf F (nSrc + J) (m + J) (extendZeroPMF m J χ) S
    rw [extendZeroPMF_succ] at hstep
    exact le_trans hstep (ih (errorFreeOneSampleSearchRed S))

/-! #### Exact Block-Completion + Random Permutation + Nonzero-Scalar Transformation -/

/-- Nonzero elements `{ u : F // u ≠ 0 }` of a finite field `F`. -/
abbrev NonZeroElem (F : Type*) [Zero F] := { u : F // u ≠ 0 }

instance {F : Type*} [Field F] : Nonempty (NonZeroElem F) := ⟨⟨1, one_ne_zero⟩⟩

/-- Unpermuted block-completion matrix row for `LWYY24` Thm 2. -/
def regBlockRawA {F : Type*} [CommRing F] {K B n' : ℕ}
    (A_full : Matrix (Fin (K * B + K)) (Fin n') F) (b : Fin K) (j : Fin (B + 1)) (c : Fin n') : F :=
  Fin.lastCases
    (A_full (Fin.natAdd (K * B) b) c - ∑ j₀ : Fin B, A_full (Fin.castAdd K (finProdFinEquiv (b, j₀))) c)
    (fun j₀ => A_full (Fin.castAdd K (finProdFinEquiv (b, j₀))) c)
    j

/-- Unpermuted block-completion label entry for `LWYY24` Thm 2. -/
def regBlockRawB {F : Type*} [CommRing F] {K B : ℕ}
    (b_full : Fin (K * B + K) → F) (b : Fin K) (j : Fin (B + 1)) : F :=
  Fin.lastCases
    (b_full (Fin.natAdd (K * B) b) - (∑ j₀ : Fin B, b_full (Fin.castAdd K (finProdFinEquiv (b, j₀)))) + 1)
    (fun j₀ => b_full (Fin.castAdd K (finProdFinEquiv (b, j₀))))
    j

/-- Block-completed, permuted, and unit-scaled matrix transform for `LWYY24` Thm 2. -/
def regTransformA {F : Type*} [CommRing F] {K B n' : ℕ}
    (πd : Fin K → Equiv.Perm (Fin (B + 1)) × NonZeroElem F)
    (A_full : Matrix (Fin (K * B + K)) (Fin n') F) :
    Matrix (Fin (K * (B + 1))) (Fin n') F :=
  fun idx c =>
    let bj := finProdFinEquiv.symm idx
    (πd bj.1).2.1 * regBlockRawA A_full bj.1 ((πd bj.1).1 bj.2) c

/-- Block-completed, permuted, and unit-scaled label transform for `LWYY24` Thm 2. -/
def regTransformB {F : Type*} [CommRing F] {K B : ℕ}
    (πd : Fin K → Equiv.Perm (Fin (B + 1)) × NonZeroElem F)
    (b_full : Fin (K * B + K) → F) :
    Fin (K * (B + 1)) → F :=
  fun idx =>
    let bj := finProdFinEquiv.symm idx
    (πd bj.1).2.1 * regBlockRawB b_full bj.1 ((πd bj.1).1 bj.2)

private theorem regTransformA_bijective {F : Type*} [Field F] {K B n' : ℕ}
    (πd : Fin K → Equiv.Perm (Fin (B + 1)) × NonZeroElem F) :
    Function.Bijective (regTransformA (n' := n') πd) := by
  let unscaled (A_reg : Matrix (Fin (K * (B + 1))) (Fin n') F) (b : Fin K) (j : Fin (B + 1))
      (c : Fin n') : F :=
    ((πd b).2.1)⁻¹ * A_reg (finProdFinEquiv (b, (πd b).1.symm j)) c
  let invA (A_reg : Matrix (Fin (K * (B + 1))) (Fin n') F) : Matrix (Fin (K * B + K)) (Fin n') F :=
    fun r c =>
      Fin.addCases
        (fun idx₀ =>
          let bj := finProdFinEquiv.symm idx₀
          unscaled A_reg bj.1 (Fin.castSucc bj.2) c)
        (fun b => unscaled A_reg b (Fin.last B) c + ∑ j₀ : Fin B, unscaled A_reg b (Fin.castSucc j₀) c)
        r
  refine Function.bijective_iff_has_inverse.mpr ⟨invA, ?_, ?_⟩
  · intro A_full
    have hunsc : ∀ b j c, unscaled (regTransformA πd A_full) b j c = regBlockRawA A_full b j c := by
      intro b j c
      simp only [unscaled, regTransformA, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
        inv_mul_cancel_left₀ (πd b).2.2]
    ext r c
    refine Fin.addCases ?_ ?_ r
    · intro idx₀
      simp only [invA, Fin.addCases_left, hunsc, regBlockRawA, Fin.lastCases_castSucc,
        Prod.mk.eta, Equiv.apply_symm_apply]
    · intro b
      simp only [invA, Fin.addCases_right, hunsc, regBlockRawA, Fin.lastCases_last,
        Fin.lastCases_castSucc, sub_add_cancel]
  · intro A_reg
    have hraw : ∀ b j c, regBlockRawA (invA A_reg) b j c = unscaled A_reg b j c := by
      intro b j c
      refine Fin.lastCases ?_ ?_ j
      · simp only [regBlockRawA, Fin.lastCases_last, invA, Fin.addCases_right, Fin.addCases_left,
          Equiv.symm_apply_apply, add_sub_cancel_right]
      · intro j₀
        simp only [regBlockRawA, Fin.lastCases_castSucc, invA, Fin.addCases_left,
          Equiv.symm_apply_apply]
    ext idx c
    simp only [regTransformA, hraw, unscaled, Equiv.symm_apply_apply,
      mul_inv_cancel_left₀ (πd (finProdFinEquiv.symm idx).1).2.2, Prod.mk.eta,
      Equiv.apply_symm_apply]

private theorem regTransformB_bijective {F : Type*} [Field F] {K B : ℕ}
    (πd : Fin K → Equiv.Perm (Fin (B + 1)) × NonZeroElem F) :
    Function.Bijective (regTransformB πd) := by
  let unscaled (b_reg : Fin (K * (B + 1)) → F) (b : Fin K) (j : Fin (B + 1)) : F :=
    ((πd b).2.1)⁻¹ * b_reg (finProdFinEquiv (b, (πd b).1.symm j))
  let invB (b_reg : Fin (K * (B + 1)) → F) : Fin (K * B + K) → F :=
    fun r =>
      Fin.addCases
        (fun idx₀ =>
          let bj := finProdFinEquiv.symm idx₀
          unscaled b_reg bj.1 (Fin.castSucc bj.2))
        (fun b => unscaled b_reg b (Fin.last B) - 1 + ∑ j₀ : Fin B, unscaled b_reg b (Fin.castSucc j₀))
        r
  refine Function.bijective_iff_has_inverse.mpr ⟨invB, ?_, ?_⟩
  · intro b_full
    have hunsc : ∀ b j, unscaled (regTransformB πd b_full) b j = regBlockRawB b_full b j := by
      intro b j
      simp only [unscaled, regTransformB, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
        inv_mul_cancel_left₀ (πd b).2.2]
    funext r
    refine Fin.addCases ?_ ?_ r
    · intro idx₀
      simp only [invB, Fin.addCases_left, hunsc, regBlockRawB, Fin.lastCases_castSucc,
        Prod.mk.eta, Equiv.apply_symm_apply]
    · intro b
      simp only [invB, Fin.addCases_right, hunsc, regBlockRawB, Fin.lastCases_last,
        Fin.lastCases_castSucc]
      ring
  · intro b_reg
    have hraw : ∀ b j, regBlockRawB (invB b_reg) b j = unscaled b_reg b j := by
      intro b j
      refine Fin.lastCases ?_ ?_ j
      · simp only [regBlockRawB, Fin.lastCases_last, invB, Fin.addCases_right, Fin.addCases_left,
          Equiv.symm_apply_apply]
        ring
      · intro j₀
        simp only [regBlockRawB, Fin.lastCases_castSucc, invB, Fin.addCases_left,
          Equiv.symm_apply_apply]
    funext idx
    simp only [regTransformB, hraw, unscaled, Equiv.symm_apply_apply,
      mul_inv_cancel_left₀ (πd (finProdFinEquiv.symm idx).1).2.2, Prod.mk.eta,
      Equiv.apply_symm_apply]

/-- Block-completed noise vector produced by `regTransformB` on `Fin.append e 0`. -/
private def regTransformNoise {F : Type*} [CommRing F] {K B : ℕ}
    (πd : Fin K → Equiv.Perm (Fin (B + 1)) × NonZeroElem F)
    (e : Fin (K * B) → F) : Fin (K * (B + 1)) → F :=
  fun idx =>
    let bj := finProdFinEquiv.symm idx
    (πd bj.1).2.1 *
      Fin.lastCases (1 - ∑ j₀ : Fin B, blockSlice e bj.1 j₀) (fun j₀ => blockSlice e bj.1 j₀)
        ((πd bj.1).1 bj.2)

private theorem regTransformB_mulVec_add {F : Type*} [CommRing F] {K B n' : ℕ}
    (πd : Fin K → Equiv.Perm (Fin (B + 1)) × NonZeroElem F)
    (A_full : Matrix (Fin (K * B + K)) (Fin n') F) (s : Fin n' → F) (e : Fin (K * B) → F) :
    regTransformB πd (A_full *ᵥ s + Fin.append e (fun _ : Fin K => (0 : F))) =
      regTransformA πd A_full *ᵥ s + regTransformNoise πd e := by
  funext idx
  set b := (finProdFinEquiv.symm idx).1
  set j := (finProdFinEquiv.symm idx).2
  simp only [regTransformB, regTransformA, regTransformNoise, Pi.add_apply, Matrix.mulVec,
    dotProduct]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_add]
  congr 1
  refine Fin.lastCases ?_ ?_ ((πd b).1 j)
  · simp only [regBlockRawB, regBlockRawA, Fin.lastCases_last, Pi.add_apply, Fin.append_right,
      Fin.append_left, add_zero, Matrix.mulVec, dotProduct, blockSlice]
    have h1 : (∑ x : Fin n', (A_full (Fin.natAdd (K * B) b) x -
        ∑ j₀ : Fin B, A_full (Fin.castAdd K (finProdFinEquiv (b, j₀))) x) * s x) =
        (∑ x : Fin n', A_full (Fin.natAdd (K * B) b) x * s x) -
        ∑ j₀ : Fin B, ∑ x : Fin n', A_full (Fin.castAdd K (finProdFinEquiv (b, j₀))) x * s x := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [h1, Finset.sum_add_distrib]
    ring
  · intro j₀
    simp only [regBlockRawB, regBlockRawA, Fin.lastCases_castSucc, Pi.add_apply, Fin.append_left,
      Matrix.mulVec, dotProduct, blockSlice]

/-- Pushing uniform permutation `π : Equiv.Perm (Fin m)` through `π ↦ π.symm k` is uniform on `Fin m`. -/
private theorem unifPMF_perm_symm_apply {m : ℕ} [NeZero m] (k : Fin m) :
    (unifPMF (Equiv.Perm (Fin m))).map (fun π : Equiv.Perm (Fin m) => π.symm k) =
      unifPMF (Fin m) := by
  classical
  refine unifPMF_map_const_fibers _ (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => π.symm k = k)).card fun j => ?_
  refine Finset.card_bij (fun π _ => π * Equiv.swap j k) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    change (Equiv.swap j k).symm (π.symm k) = k
    rw [hπ, Equiv.symm_swap, Equiv.swap_apply_left]
  · intro π₁ _ π₂ _ hEq
    exact mul_right_cancel hEq
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨σ * Equiv.swap j k, ?_, by simp [mul_assoc]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (Equiv.swap j k).symm (σ.symm k) = j
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]

/-- Single-block noise randomization lemma: for ANY `k : Fin (B + 1)`, applying uniform
`(π, d) ← U(Perm(Fin (B + 1)) × NonZeroElem F)` to `Pi.single k 1` produces exact
`unifFinsetPMF (exactWeightSet F (B + 1) 1) _`! -/
private theorem single_block_perm_scale_eq_weight1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {B : ℕ} (k : Fin (B + 1)) :
    (unifPMF (Equiv.Perm (Fin (B + 1)) × NonZeroElem F)).map
      (fun πd j => πd.2.1 * (Pi.single (M := fun _ : Fin (B + 1) => F) k (1 : F) (πd.1 j))) =
    unifFinsetPMF (exactWeightSet F (B + 1) 1) (exactWeightSet_nonempty F (by omega)) := by
  have h1 : (fun πd : Equiv.Perm (Fin (B + 1)) × NonZeroElem F =>
      fun j : Fin (B + 1) => πd.2.1 * (Pi.single (M := fun _ : Fin (B + 1) => F) k (1 : F) (πd.1 j))) =
      (fun ju : Fin (B + 1) × NonZeroElem F => Pi.single (M := fun _ : Fin (B + 1) => F) ju.1 ju.2.1) ∘
        (fun πd : Equiv.Perm (Fin (B + 1)) × NonZeroElem F => (πd.1.symm k, πd.2)) := by
    funext ⟨π, d⟩ j
    simp only [Function.comp_apply, Pi.single_apply]
    have hiff : π j = k ↔ j = π.symm k := by
      constructor
      · intro h; rw [← h, Equiv.symm_apply_apply]
      · intro h; rw [h, Equiv.apply_symm_apply]
    by_cases h : j = π.symm k
    · simp [h]
    · have h' : π j ≠ k := fun hc => h (hiff.mp hc)
      simp [h, h']
  rw [h1, ← PMF.map_comp]
  have hstep1 :
      (unifPMF (Equiv.Perm (Fin (B + 1)) × NonZeroElem F)).map
        (fun πd => (πd.1.symm k, πd.2)) =
      unifPMF (Fin (B + 1) × NonZeroElem F) := by
    rw [← prodPMF_unif, ← prodPMF_unif, ← unifPMF_perm_symm_apply k]
    unfold prodPMF
    simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [hstep1]
  -- Bijection `(j, u) ↦ Pi.single j u.1` onto `exactWeightSet F (B + 1) 1`.
  have hcardEq : Fintype.card (Fin (B + 1) × NonZeroElem F) =
      (exactWeightSet F (B + 1) 1).card := by
    rw [Fintype.card_prod, Fintype.card_fin, exactWeightSet_card, Nat.choose_one_right, pow_one]
    congr 1
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun x : F => x ≠ 0) = Finset.univ.erase (0 : F) := by
      ext x; simp
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hinj : Function.Injective (fun ju : Fin (B + 1) × NonZeroElem F =>
      Pi.single (M := fun _ : Fin (B + 1) => F) ju.1 ju.2.1) := by
    rintro ⟨j₁, u₁⟩ ⟨j₂, u₂⟩ hEq
    have hj : j₁ = j₂ := by
      by_contra hne
      have h1 := congrFun hEq j₁
      simp [hne] at h1
      exact u₁.2 h1
    subst hj
    have hu : u₁.1 = u₂.1 := by simpa using congrFun hEq j₁
    exact Prod.ext rfl (Subtype.ext hu)
  have hmem : ∀ ju : Fin (B + 1) × NonZeroElem F,
      Pi.single (M := fun _ : Fin (B + 1) => F) ju.1 ju.2.1 ∈ exactWeightSet F (B + 1) 1 := by
    rintro ⟨j, u⟩
    unfold exactWeightSet
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold hammingWeight
    have hfilt : Finset.univ.filter (fun i : Fin (B + 1) =>
        Pi.single (M := fun _ : Fin (B + 1) => F) j u.1 i ≠ 0) = {j} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Pi.single_apply]
      by_cases hi : i = j <;> simp [hi, u.2]
    rw [hfilt, Finset.card_singleton]
  have hsurj : ∀ v ∈ exactWeightSet F (B + 1) 1,
      ∃ ju : Fin (B + 1) × NonZeroElem F,
        Pi.single (M := fun _ : Fin (B + 1) => F) ju.1 ju.2.1 = v := by
    intro v hv
    unfold exactWeightSet at hv
    have hw : hammingWeight v = 1 := (Finset.mem_filter.mp hv).2
    unfold hammingWeight at hw
    have hne : (Finset.univ.filter (fun i : Fin (B + 1) => v i ≠ 0)).Nonempty := by
      rw [← Finset.card_pos, hw]; exact zero_lt_one
    rcases hne with ⟨j, hj⟩
    have hjne : v j ≠ 0 := (Finset.mem_filter.mp hj).2
    refine ⟨(j, ⟨v j, hjne⟩), ?_⟩
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · simp only [Pi.single_eq_of_ne hi]
      symm; by_contra hne0
      have hsub : ({j, i} : Finset (Fin (B + 1))) ⊆ Finset.univ.filter (fun k => v k ≠ 0) := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> simp [hjne, hne0]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hi)] at hle
      omega
  ext v
  rw [PMF.map_apply, tsum_fintype, unifFinsetPMF_apply, ← hcardEq]
  by_cases hv : v ∈ exactWeightSet F (B + 1) 1
  · rw [ite_eq_left hv]
    rcases hsurj v hv with ⟨ju₀, rfl⟩
    rw [Finset.sum_eq_single ju₀]
    · simp [unifPMF_apply]
    · intro ju _ hne
      have hne' : Pi.single (M := fun _ : Fin (B + 1) => F) ju₀.1 ju₀.2.1 ≠
          Pi.single (M := fun _ : Fin (B + 1) => F) ju.1 ju.2.1 := fun h => hne (hinj h).symm
      simp [hne']
    · intro hn; exact absurd (Finset.mem_univ ju₀) hn
  · rw [ite_eq_right hv]
    refine Finset.sum_eq_zero fun ju _ => ?_
    have hne : v ≠ Pi.single (M := fun _ : Fin (B + 1) => F) ju.1 ju.2.1 := fun hEq => hv (hEq ▸ hmem ju)
    simp [hne]

/-- For EVERY fixed `e ∈ binaryBlockAtMostOneSet F t B alpha`, applying uniform block permutations
and nonzero scalars to `Fin.append e 0` yields **EXACTLY** `regularWeightPMF F (alpha * t) (B + 1)`! -/
private theorem regTransformNoise_eq_regularWeightPMF {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {t B alpha : ℕ} (e : Fin ((alpha * t) * B) → F)
    (he : e ∈ binaryBlockAtMostOneSet F t B alpha) :
    (unifPMF (Fin (alpha * t) → Equiv.Perm (Fin (B + 1)) × NonZeroElem F)).map
      (fun πd => regTransformNoise πd e) =
    regularWeightPMF F (alpha * t) (B + 1) (by omega) := by
  simp only [binaryBlockAtMostOneSet, binaryExactWeightSet, Finset.mem_filter, Finset.mem_univ,
    true_and] at he
  -- Every block `b` produces a raw vector `Pi.single (k b) 1`.
  have hrawSingle : ∀ b : Fin (alpha * t), ∃ k : Fin (B + 1),
      (Fin.lastCases (1 - ∑ j₀ : Fin B, blockSlice e b j₀) (fun j₀ => blockSlice e b j₀) :
        Fin (B + 1) → F) = Pi.single (M := fun _ : Fin (B + 1) => F) k 1 := by
    intro b
    have hle := he.2 b
    by_cases hw0 : hammingWeight (blockSlice e b) = 0
    · refine ⟨Fin.last B, ?_⟩
      have hall0 : ∀ j₀ : Fin B, blockSlice e b j₀ = 0 := by
        intro j₀; by_contra hne
        have hpos : 0 < hammingWeight (blockSlice e b) :=
          Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
        omega
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp [hall0]
      · intro j₀; simp [hall0 j₀, Fin.castSucc_ne_last]
    · have hw1 : hammingWeight (blockSlice e b) = 1 := by omega
      have hne : (Finset.univ.filter (fun j₀ : Fin B => blockSlice e b j₀ ≠ 0)).Nonempty := by
        unfold hammingWeight at hw1
        rw [← Finset.card_pos, hw1]; exact zero_lt_one
      rcases hne with ⟨jStar, hjStar⟩
      have hjStarNe : blockSlice e b jStar ≠ 0 := (Finset.mem_filter.mp hjStar).2
      have hjStar1 : blockSlice e b jStar = 1 :=
        (he.1.1 (finProdFinEquiv (b, jStar))).resolve_left hjStarNe
      have hother0 : ∀ j₀ : Fin B, j₀ ≠ jStar → blockSlice e b j₀ = 0 := by
        intro j₀ hne0
        by_contra hnz
        have hsub : ({jStar, j₀} : Finset (Fin B)) ⊆
            Finset.univ.filter (fun k : Fin B => blockSlice e b k ≠ 0) := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> simp [hjStarNe, hnz]
        have hle2 := Finset.card_le_card hsub
        rw [Finset.card_pair (Ne.symm hne0)] at hle2
        unfold hammingWeight at hw1
        omega
      have hsum1 : ∑ j₀ : Fin B, blockSlice e b j₀ = 1 := by
        rw [Finset.sum_eq_single jStar]
        · exact hjStar1
        · intro j₀ _ hne0; exact hother0 j₀ hne0
        · intro hn; exact absurd (Finset.mem_univ jStar) hn
      refine ⟨Fin.castSucc jStar, ?_⟩
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp [hsum1, (Fin.castSucc_ne_last jStar).symm]
      · intro j₀
        by_cases hjj : j₀ = jStar
        · subst hjj; simp [hjStar1]
        · have hneC : Fin.castSucc j₀ ≠ Fin.castSucc jStar := fun hc => hjj (Fin.castSucc_injective B hc)
          simp [hother0 j₀ hjj, Pi.single_eq_of_ne hneC]
  choose k hk using hrawSingle
  -- Factor `regTransformNoise πd e` across blocks `b : Fin (alpha * t)`.
  let blockMap (b : Fin (alpha * t)) (πd : Equiv.Perm (Fin (B + 1)) × NonZeroElem F) : Fin (B + 1) → F :=
    fun j => πd.2.1 * Pi.single (M := fun _ : Fin (B + 1) => F) (k b) (1 : F) (πd.1 j)
  let unslice : (Fin (alpha * t) → Fin (B + 1) → F) → (Fin ((alpha * t) * (B + 1)) → F) :=
    fun f idx => f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  have hcomp :
      (fun πd : Fin (alpha * t) → Equiv.Perm (Fin (B + 1)) × NonZeroElem F => regTransformNoise πd e) =
      unslice ∘ (fun πd b => blockMap b (πd b)) := by
    funext πd idx
    simp only [Function.comp_apply, unslice, blockMap, regTransformNoise, ← hk]
  rw [hcomp, ← PMF.map_comp]
  -- Independent coordinate map on `unifPMF (Fin (alpha * t) → ...)` = `piPMF` of `exactWeightSet F (B + 1) 1`.
  have hpi :
      (unifPMF (Fin (alpha * t) → Equiv.Perm (Fin (B + 1)) × NonZeroElem F)).map
        (fun πd b => blockMap b (πd b)) =
      piPMF (fun _ : Fin (alpha * t) =>
        unifFinsetPMF (exactWeightSet F (B + 1) 1) (exactWeightSet_nonempty F (by omega))) := by
    rw [← prodVecPMF_unif (alpha * t)]
    ext f
    rw [PMF.map_apply, tsum_fintype, piPMF_apply]
    have hrhs :
        (∏ b : Fin (alpha * t), unifFinsetPMF (exactWeightSet F (B + 1) 1)
          (exactWeightSet_nonempty F (by omega)) (f b)) =
        ∏ b : Fin (alpha * t), ∑ x : Equiv.Perm (Fin (B + 1)) × NonZeroElem F,
          if f b = blockMap b x then unifPMF (Equiv.Perm (Fin (B + 1)) × NonZeroElem F) x else 0 := by
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [← single_block_perm_scale_eq_weight1 (k b), PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : f b = blockMap b x
      · simp [blockMap, hx]
      · simp [blockMap, hx]
    rw [hrhs, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun πd _ => ?_
    by_cases hf : f = fun b => blockMap b (πd b)
    · rw [ite_eq_left hf, prodVecPMF_apply]
      refine Finset.prod_congr rfl fun b _ => by rw [ite_eq_left (congrFun hf b)]
    · rw [ite_eq_right hf]
      have hex : ∃ b : Fin (alpha * t), f b ≠ blockMap b (πd b) := by
        by_contra hall; push Not at hall; exact hf (funext hall)
      rcases hex with ⟨b₀, hb₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ b₀) (ite_eq_right hb₀)
  rw [hpi]
  -- Push `piPMF` through the bijection `unslice` to get `regularWeightPMF`!
  ext v
  rw [PMF.map_apply, tsum_fintype, regularWeightPMF, unifFinsetPMF_apply]
  let sliceV : Fin (alpha * t) → Fin (B + 1) → F := fun b => blockSlice v b
  have hunslice_bij : Function.Bijective unslice :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun w b => blockSlice w b,
        fun f => by funext b j; dsimp only [unslice, blockSlice]; rw [Equiv.symm_apply_apply],
        fun w => by funext idx; dsimp only [unslice, blockSlice]; rw [Prod.mk.eta, Equiv.apply_symm_apply]⟩
  rw [Finset.sum_eq_single sliceV]
  · have hEq : v = unslice sliceV := by
      funext idx; unfold unslice sliceV blockSlice; rw [Prod.mk.eta, Equiv.apply_symm_apply]
    rw [ite_eq_left hEq, piPMF_apply]
    by_cases hv : v ∈ regularWeightSet F (alpha * t) (B + 1)
    · rw [ite_eq_left hv]
      have hblk : ∀ b : Fin (alpha * t), sliceV b ∈ exactWeightSet F (B + 1) 1 := by
        intro b
        simp only [regularWeightSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [exactWeightSet, Finset.mem_filter, Finset.mem_univ, true_and, sliceV]
        exact hv b
      have hprod : (∏ b : Fin (alpha * t), unifFinsetPMF (exactWeightSet F (B + 1) 1)
          (exactWeightSet_nonempty F (by omega)) (sliceV b)) =
          ((exactWeightSet F (B + 1) 1).card : ENNReal)⁻¹ ^ (alpha * t) := by
        have h1 : ∀ b : Fin (alpha * t), unifFinsetPMF (exactWeightSet F (B + 1) 1)
            (exactWeightSet_nonempty F (by omega)) (sliceV b) =
            ((exactWeightSet F (B + 1) 1).card : ENNReal)⁻¹ :=
          fun b => by rw [unifFinsetPMF_apply, ite_eq_left (hblk b)]
        rw [Finset.prod_congr rfl (fun b _ => h1 b), Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [hprod, (regular_subset_exact_weight_card F (alpha * t) (B + 1)).2.1, exactWeightSet_card,
        Nat.choose_one_right, pow_one, Nat.cast_pow, ENNReal.inv_pow]
    · rw [ite_eq_right hv]
      have hex : ∃ b : Fin (alpha * t), sliceV b ∉ exactWeightSet F (B + 1) 1 := by
        by_contra hall; push Not at hall
        apply hv
        simp only [regularWeightSet, Finset.mem_filter, Finset.mem_univ, true_and]
        intro b
        have hb := hall b
        simp only [exactWeightSet, Finset.mem_filter, Finset.mem_univ, true_and, sliceV] at hb
        exact hb
      rcases hex with ⟨b₀, hb₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ b₀) (by rw [unifFinsetPMF_apply, ite_eq_right hb₀])
  · intro f _ hf
    have hne : v ≠ unslice f := by
      intro hEq
      apply hf
      apply hunslice_bij.1
      rw [← hEq]; funext idx; unfold unslice sliceV blockSlice; rw [Prod.mk.eta, Equiv.apply_symm_apply]
    rw [ite_eq_right hne]
  · intro hn; exact absurd (Finset.mem_univ sliceV) hn

/-- Concrete randomized transformation mapping `Plain/Search(n', K * B + K, extendZero χ_E)`
identically to `Plain/Search(n', K * (B + 1), regularWeightPMF F K (B + 1))`. -/
def regFromCondTransform {F : Type*} [Field F] [Fintype F] [DecidableEq F] {K B n' : ℕ}
    (x : Matrix (Fin (K * B + K)) (Fin n') F × (Fin (K * B + K) → F)) :
    PMF (Matrix (Fin (K * (B + 1))) (Fin n') F × (Fin (K * (B + 1)) → F)) :=
  (unifPMF (Fin K → Equiv.Perm (Fin (B + 1)) × NonZeroElem F)).map fun πd =>
    (regTransformA πd x.1, regTransformB πd x.2)

/-- Exact distribution equivalence on the real search game for any `χ_E` supported on
`binaryBlockAtMostOneSet F t B alpha`. -/
theorem regFromCond_search_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n' t B alpha : ℕ} (hB : 1 ≤ B) (hα : 1 ≤ alpha)
    (S : Matrix (Fin ((alpha * t) * (B + 1))) (Fin n') F ×
         (Fin ((alpha * t) * (B + 1)) → F) → PMF (Fin n' → F)) :
    let χE := unifFinsetPMF (binaryBlockAtMostOneSet F t B alpha)
      (binaryBlockAtMostOneSet_nonempty F hB hα)
    searchAdv F n' ((alpha * t) * (B + 1))
      (regularWeightPMF F (alpha * t) (B + 1) (by omega)) S =
    searchAdv F n' ((alpha * t) * B + alpha * t)
      (extendZeroPMF ((alpha * t) * B) (alpha * t) χE)
      (fun x => (regFromCondTransform x).bind S) := by
  intro χE
  let unifPermD := unifPMF (Fin (alpha * t) → Equiv.Perm (Fin (B + 1)) × NonZeroElem F)
  have hdistEq :
      ((unifPMF (Matrix (Fin ((alpha * t) * B + alpha * t)) (Fin n') F)).bind fun A_full =>
        (unifPMF (Fin n' → F)).bind fun s =>
          (extendZeroPMF ((alpha * t) * B) (alpha * t) χE).bind fun e_full =>
            ((regFromCondTransform (A_full, A_full *ᵥ s + e_full)).bind S).map
              fun sHat => decide (sHat = s)) =
      ((unifPMF (Matrix (Fin ((alpha * t) * (B + 1))) (Fin n') F)).bind fun A_reg =>
        (unifPMF (Fin n' → F)).bind fun s =>
          (regularWeightPMF F (alpha * t) (B + 1) (by omega)).bind fun e_reg =>
            (S (A_reg, A_reg *ᵥ s + e_reg)).map fun sHat => decide (sHat = s)) := by
    unfold extendZeroPMF regFromCondTransform
    simp only [PMF.bind_map, PMF.map_bind, Function.comp_def]
    -- Reorder to `s → e → πd → A_full`, apply bijection `regTransformA πd`, then apply `regTransformNoise_eq_regularWeightPMF`!
    rw [PMF.bind_comm (unifPMF (Matrix (Fin ((alpha * t) * B + alpha * t)) (Fin n') F)) (unifPMF (Fin n' → F))]
    conv_rhs => rw [PMF.bind_comm (unifPMF (Matrix (Fin ((alpha * t) * (B + 1))) (Fin n') F)) (unifPMF (Fin n' → F))]
    refine congrArg _ (funext fun s => ?_)
    rw [PMF.bind_comm (unifPMF (Matrix (Fin ((alpha * t) * B + alpha * t)) (Fin n') F)) χE]
    have hperE : ∀ e : Fin ((alpha * t) * B) → F, e ∈ binaryBlockAtMostOneSet F t B alpha →
        ((unifPMF (Matrix (Fin ((alpha * t) * B + alpha * t)) (Fin n') F)).bind fun A_full =>
          unifPermD.bind fun πd =>
            (S (regTransformA πd A_full,
                regTransformB πd (A_full *ᵥ s + Fin.append e (fun _ : Fin (alpha * t) => (0 : F))))).map
              fun sHat => decide (sHat = s)) =
        ((unifPMF (Matrix (Fin ((alpha * t) * (B + 1))) (Fin n') F)).bind fun A_reg =>
          (regularWeightPMF F (alpha * t) (B + 1) (by omega)).bind fun e_reg =>
            (S (A_reg, A_reg *ᵥ s + e_reg)).map fun sHat => decide (sHat = s)) := by
      intro e he
      rw [PMF.bind_comm (unifPMF (Matrix (Fin ((alpha * t) * B + alpha * t)) (Fin n') F)) unifPermD]
      have hbijA : ∀ πd : Fin (alpha * t) → Equiv.Perm (Fin (B + 1)) × NonZeroElem F,
          ((unifPMF (Matrix (Fin ((alpha * t) * B + alpha * t)) (Fin n') F)).bind fun A_full =>
            (S (regTransformA πd A_full,
                regTransformB πd (A_full *ᵥ s + Fin.append e (fun _ : Fin (alpha * t) => (0 : F))))).map
              fun sHat => decide (sHat = s)) =
          ((unifPMF (Matrix (Fin ((alpha * t) * (B + 1))) (Fin n') F)).bind fun A_reg =>
            (S (A_reg, A_reg *ᵥ s + regTransformNoise πd e)).map
              fun sHat => decide (sHat = s)) := by
        intro πd
        simp_rw [regTransformB_mulVec_add]
        have hpush := unifPMF_map_bijective (regTransformA (n' := n') πd) (regTransformA_bijective πd)
        conv_rhs => rw [← hpush, PMF.bind_map]
        rfl
      simp_rw [hbijA]
      rw [PMF.bind_comm unifPermD (unifPMF (Matrix (Fin ((alpha * t) * (B + 1))) (Fin n') F))]
      refine congrArg _ (funext fun A_reg => ?_)
      rw [← regTransformNoise_eq_regularWeightPMF e he, PMF.bind_map]
      rfl
    ext b
    rw [PMF.bind_apply]
    have hsum :
        (∑' e : Fin ((alpha * t) * B) → F,
          χE e * (((unifPMF (Matrix (Fin ((alpha * t) * B + alpha * t)) (Fin n') F)).bind fun A_full =>
            unifPermD.bind fun πd =>
              (S (regTransformA πd A_full,
                  regTransformB πd (A_full *ᵥ s + Fin.append e (fun _ : Fin (alpha * t) => (0 : F))))).map
                fun sHat => decide (sHat = s)) b)) =
        ∑' e : Fin ((alpha * t) * B) → F,
          χE e * (((unifPMF (Matrix (Fin ((alpha * t) * (B + 1))) (Fin n') F)).bind fun A_reg =>
            (regularWeightPMF F (alpha * t) (B + 1) (by omega)).bind fun e_reg =>
              (S (A_reg, A_reg *ᵥ s + e_reg)).map fun sHat => decide (sHat = s)) b) := by
      refine tsum_congr fun e => ?_
      by_cases he : e ∈ binaryBlockAtMostOneSet F t B alpha
      · rw [hperE e he]
      · simp [χE, unifFinsetPMF_apply, he]
    rw [hsum, ENNReal.tsum_mul_right, χE.tsum_coe, one_mul]
  unfold searchAdv
  rw [hdistEq]

/-- Exact distribution equivalence on the decisional game (`Plain`) for `χ_E` supported on
`binaryBlockAtMostOneSet F t B alpha`. -/
theorem regFromCond_plain_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n' t B alpha : ℕ} (hB : 1 ≤ B) (hα : 1 ≤ alpha)
    (D : Matrix (Fin ((alpha * t) * (B + 1))) (Fin n') F ×
         (Fin ((alpha * t) * (B + 1)) → F) → Bool) :
    let χE := unifFinsetPMF (binaryBlockAtMostOneSet F t B alpha)
      (binaryBlockAtMostOneSet_nonempty F hB hα)
    plainAdv F n' ((alpha * t) * (B + 1))
      (regularWeightPMF F (alpha * t) (B + 1) (by omega)) D =
    plainAdvRand F n' ((alpha * t) * B + alpha * t)
      (extendZeroPMF ((alpha * t) * B) (alpha * t) χE)
      (fun x => (regFromCondTransform x).map D) := by
  intro χE
  let unifPermD := unifPMF (Fin (alpha * t) → Equiv.Perm (Fin (B + 1)) × NonZeroElem F)
  have hreal :
      (noisyDist (unifPMF (Matrix (Fin ((alpha * t) * B + alpha * t)) (Fin n') F)) (unifPMF (Fin n' → F))
        (extendZeroPMF ((alpha * t) * B) (alpha * t) χE)).bind (fun x => (regFromCondTransform x).map D) =
      (noisyDist (unifPMF (Matrix (Fin ((alpha * t) * (B + 1))) (Fin n') F)) (unifPMF (Fin n' → F))
        (regularWeightPMF F (alpha * t) (B + 1) (by omega))).map D := by
    unfold noisyDist extendZeroPMF regFromCondTransform
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [PMF.bind_comm (unifPMF (Matrix (Fin ((alpha * t) * B + alpha * t)) (Fin n') F)) (unifPMF (Fin n' → F))]
    conv_rhs => rw [PMF.bind_comm (unifPMF (Matrix (Fin ((alpha * t) * (B + 1))) (Fin n') F)) (unifPMF (Fin n' → F))]
    refine congrArg _ (funext fun s => ?_)
    rw [PMF.bind_comm (unifPMF (Matrix (Fin ((alpha * t) * B + alpha * t)) (Fin n') F)) χE]
    have hperE : ∀ e : Fin ((alpha * t) * B) → F, e ∈ binaryBlockAtMostOneSet F t B alpha →
        ((unifPMF (Matrix (Fin ((alpha * t) * B + alpha * t)) (Fin n') F)).bind fun A_full =>
          unifPermD.map fun πd =>
            D (regTransformA πd A_full,
               regTransformB πd (A_full *ᵥ s + Fin.append e (fun _ : Fin (alpha * t) => (0 : F))))) =
        ((unifPMF (Matrix (Fin ((alpha * t) * (B + 1))) (Fin n') F)).bind fun A_reg =>
          (regularWeightPMF F (alpha * t) (B + 1) (by omega)).map fun e_reg =>
            D (A_reg, A_reg *ᵥ s + e_reg)) := by
      intro e he
      rw [pmf_bind_map_comm (unifPMF (Matrix (Fin ((alpha * t) * B + alpha * t)) (Fin n') F)) unifPermD]
      have hbijA : ∀ πd : Fin (alpha * t) → Equiv.Perm (Fin (B + 1)) × NonZeroElem F,
          ((unifPMF (Matrix (Fin ((alpha * t) * B + alpha * t)) (Fin n') F)).map fun A_full =>
            D (regTransformA πd A_full,
               regTransformB πd (A_full *ᵥ s + Fin.append e (fun _ : Fin (alpha * t) => (0 : F))))) =
          ((unifPMF (Matrix (Fin ((alpha * t) * (B + 1))) (Fin n') F)).map fun A_reg =>
            D (A_reg, A_reg *ᵥ s + regTransformNoise πd e)) := by
        intro πd
        simp_rw [regTransformB_mulVec_add]
        have hpush := unifPMF_map_bijective (regTransformA (n' := n') πd) (regTransformA_bijective πd)
        conv_rhs => rw [← hpush, PMF.map_comp]
        rfl
      simp_rw [hbijA]
      rw [pmf_bind_map_comm unifPermD (unifPMF (Matrix (Fin ((alpha * t) * (B + 1))) (Fin n') F))]
      refine congrArg _ (funext fun A_reg => ?_)
      rw [← regTransformNoise_eq_regularWeightPMF e he, PMF.map_comp]
      rfl
    ext b
    rw [PMF.bind_apply]
    have hsum :
        (∑' e : Fin ((alpha * t) * B) → F,
          χE e * (((unifPMF (Matrix (Fin ((alpha * t) * B + alpha * t)) (Fin n') F)).bind fun A_full =>
            unifPermD.map fun πd =>
              D (regTransformA πd A_full,
                 regTransformB πd (A_full *ᵥ s + Fin.append e (fun _ : Fin (alpha * t) => (0 : F))))) b)) =
        ∑' e : Fin ((alpha * t) * B) → F,
          χE e * (((unifPMF (Matrix (Fin ((alpha * t) * (B + 1))) (Fin n') F)).bind fun A_reg =>
            (regularWeightPMF F (alpha * t) (B + 1) (by omega)).map fun e_reg =>
              D (A_reg, A_reg *ᵥ s + e_reg)) b) := by
      refine tsum_congr fun e => ?_
      by_cases he : e ∈ binaryBlockAtMostOneSet F t B alpha
      · rw [hperE e he]
      · simp [χE, unifFinsetPMF_apply, he]
    rw [hsum, ENNReal.tsum_mul_right, χE.tsum_coe, one_mul]
  have hunif :
      (unifInstanceDist (unifPMF (Matrix (Fin ((alpha * t) * B + alpha * t)) (Fin n') F))).bind
        (fun x => (regFromCondTransform x).map D) =
      (unifInstanceDist (unifPMF (Matrix (Fin ((alpha * t) * (B + 1))) (Fin n') F))).map D := by
    unfold unifInstanceDist regFromCondTransform
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hcomm1 : ∀ A_full : Matrix (Fin ((alpha * t) * B + alpha * t)) (Fin n') F,
        ((unifPMF (Fin ((alpha * t) * B + alpha * t) → F)).bind fun b_full =>
          unifPermD.map fun πd => D (regTransformA πd A_full, regTransformB πd b_full)) =
        (unifPermD.bind fun πd =>
          (unifPMF (Fin ((alpha * t) * (B + 1)) → F)).map fun b_reg => D (regTransformA πd A_full, b_reg)) := by
      intro A_full
      rw [pmf_bind_map_comm]
      refine congrArg _ (funext fun πd => ?_)
      have hpushB := unifPMF_map_bijective (regTransformB πd) (regTransformB_bijective πd)
      conv_rhs => rw [← hpushB, PMF.map_comp]
      rfl
    refine (congrArg _ (funext fun A_full => hcomm1 A_full)).trans ?_
    rw [PMF.bind_comm (unifPMF (Matrix (Fin ((alpha * t) * B + alpha * t)) (Fin n') F)) unifPermD]
    have hconst : ∀ πd : Fin (alpha * t) → Equiv.Perm (Fin (B + 1)) × NonZeroElem F,
        ((unifPMF (Matrix (Fin ((alpha * t) * B + alpha * t)) (Fin n') F)).bind fun A_full =>
          (unifPMF (Fin ((alpha * t) * (B + 1)) → F)).map fun b_reg => D (regTransformA πd A_full, b_reg)) =
        ((unifPMF (Matrix (Fin ((alpha * t) * (B + 1))) (Fin n') F)).bind fun A_reg =>
          (unifPMF (Fin ((alpha * t) * (B + 1)) → F)).map fun b_reg => D (A_reg, b_reg)) := by
      intro πd
      have hpushA := unifPMF_map_bijective (regTransformA (n' := n') πd) (regTransformA_bijective πd)
      conv_rhs => rw [← hpushA, PMF.bind_map]
      rfl
    simp_rw [hconst, PMF.bind_const]
  unfold plainAdv plainAdvRand noisyAdvRand
  change |(((noisyDist _ _ (regularWeightPMF F (alpha * t) (B + 1) (by omega))).map D) true).toReal -
          (((unifInstanceDist _).map D) true).toReal| = _
  rw [← hreal, ← hunif]

/-- Concrete subset conditioning inequality for `searchAdv`: for ANY `T ⊆ S`,
  `searchAdv R n m (unifFinsetPMF T hT) S_alg ≤ (|S| / |T|) · searchAdv R n m (unifFinsetPMF S hS) S_alg`! -/
theorem searchAdv_subset_le (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] (n m : ℕ)
    {T S : Finset (Fin m → R)} (hTS : T ⊆ S) (hT : T.Nonempty) (hS : S.Nonempty)
    (S_alg : Matrix (Fin m) (Fin n) R × (Fin m → R) → PMF (Fin n → R)) :
    searchAdv R n m (unifFinsetPMF T hT) S_alg ≤
      ((S.card : ℝ) / (T.card : ℝ)) * searchAdv R n m (unifFinsetPMF S hS) S_alg := by
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  unfold searchAdv
  simp_rw [pmf_bind_toReal]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun A _ => ?_
  rw [← mul_assoc, mul_comm ((S.card : ℝ) / (T.card : ℝ)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pmf_toReal_nonneg _ _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← mul_assoc, mul_comm ((S.card : ℝ) / (T.card : ℝ)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pmf_toReal_nonneg _ _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [unifFinsetPMF_toReal, unifFinsetPMF_toReal]
  by_cases he : e ∈ T
  · have heS : e ∈ S := hTS he
    rw [ite_eq_left he, ite_eq_left heS]
    have hcoeff : ((S.card : ℝ) / (T.card : ℝ)) * (S.card : ℝ)⁻¹ = (T.card : ℝ)⁻¹ := by
      field_simp [hTpos.ne', hSpos.ne']
    rw [← mul_assoc, hcoeff]
  · rw [ite_eq_right he, zero_mul]
    exact mul_nonneg (div_nonneg hSpos.le hTpos.le)
      (mul_nonneg (by split_ifs <;> positivity) (pmf_toReal_nonneg _ _))

/-- Concrete single-call search reduction for `LWYY24` Theorem 2:
lifts exact-weight-`t` LPN`(n, (alpha * t) * B, t)` to regular-weight LPN`(n + alpha * t, (alpha * t) * (B + 1), alpha * t)`
by composing `errorFreeIterSearchRed (alpha * t)` with `regFromCondTransform`. -/
def exactToRegularSearchRed (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n t B alpha : ℕ)
    (S : Matrix (Fin ((alpha * t) * (B + 1))) (Fin (n + alpha * t)) F ×
         (Fin ((alpha * t) * (B + 1)) → F) → PMF (Fin (n + alpha * t) → F)) :
    Matrix (Fin ((alpha * t) * B)) (Fin n) F × (Fin ((alpha * t) * B) → F) → PMF (Fin n → F) :=
  errorFreeIterSearchRed (alpha * t) (fun x => (regFromCondTransform x).bind S)

/-- **Finite-PMF Proof of `LWYY24` Theorem 2 (`Exact-LPN → Regular-LPN`, ANY Finite Field `F`)**:
For ANY finite field `F`, block size `B ≥ 1`, oversampling factor `alpha ≥ 2`, dimension `n`,
weight `t`, and ANY randomized solver `S` for Regular-LPN`(n + α t, (α t)(B + 1), α t)`:
  `searchAdv F (n + α t) ((α t)(B + 1)) (regularWeightPMF F (α t) (B + 1)) S ≤ 2^{t / α} · searchAdv F n ((α t) B) (binaryExactWeightPMF F ((α t) B) t) (exactToRegularSearchRed F n t B alpha S)`!
**EXACT bound with ZERO additive error term and ZERO unproved assumptions!** -/
theorem exact_to_regular_lpn_pmf (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n t B alpha : ℕ) (hB : 1 ≤ B) (hα : 2 ≤ alpha)
    (S : Matrix (Fin ((alpha * t) * (B + 1))) (Fin (n + alpha * t)) F ×
         (Fin ((alpha * t) * (B + 1)) → F) → PMF (Fin (n + alpha * t) → F)) :
    searchAdv F (n + alpha * t) ((alpha * t) * (B + 1))
      (regularWeightPMF F (alpha * t) (B + 1) (by omega)) S ≤
      (2 : ℝ) ^ ((t : ℝ) / (alpha : ℝ)) *
        searchAdv F n ((alpha * t) * B)
          (binaryExactWeightPMF F ((alpha * t) * B) t (le_mul_mul_of_pos hB (by omega)))
          (exactToRegularSearchRed F n t B alpha S) := by
  have htLe : t ≤ (alpha * t) * B := le_mul_mul_of_pos hB (by omega)
  have h1 := regFromCond_search_eq F (n' := n + alpha * t) hB (by omega : 1 ≤ alpha) S
  have h2 := error_free_samples_search_pmf F n ((alpha * t) * B) (alpha * t)
    (unifFinsetPMF (binaryBlockAtMostOneSet F t B alpha)
      (binaryBlockAtMostOneSet_nonempty F hB (by omega)))
    (fun x => (regFromCondTransform x).bind S)
  have hsub : binaryBlockAtMostOneSet F t B alpha ⊆ binaryExactWeightSet F ((alpha * t) * B) t :=
    Finset.filter_subset _ _
  have h3 := searchAdv_subset_le F n ((alpha * t) * B) hsub
    (binaryBlockAtMostOneSet_nonempty F hB (by omega))
    (binaryExactWeightSet_nonempty F htLe)
    (exactToRegularSearchRed F n t B alpha S)
  have hratio :
      ((binaryExactWeightSet F ((alpha * t) * B) t).card : ℝ) /
        ((binaryBlockAtMostOneSet F t B alpha).card : ℝ) ≤
      (2 : ℝ) ^ ((t : ℝ) / (alpha : ℝ)) := by
    rw [binaryExactWeightSet_card, binaryBlockAtMostOneSet_card]
    have hprob := lwyy24_block_atMostOne_prob_ge t B alpha hB hα
    have hnumPos : (0 : ℝ) < ((Nat.choose (alpha * t) t * B ^ t : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.choose_pos (by nlinarith)) (pow_pos (by omega) t)
    have hdenPos : (0 : ℝ) < (Nat.choose ((alpha * t) * B) t : ℝ) := by
      exact_mod_cast Nat.choose_pos htLe
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((t : ℝ) / (alpha : ℝ)) := by positivity
    have hneg : (2 : ℝ) ^ (-(t : ℝ) / (alpha : ℝ)) = ((2 : ℝ) ^ ((t : ℝ) / (alpha : ℝ)))⁻¹ := by
      rw [neg_div, Real.rpow_neg (by norm_num)]
    rw [hneg] at hprob
    rw [div_le_iff₀ hnumPos]
    have hmul := mul_le_mul_of_nonneg_left hprob h2pos.le
    rw [mul_inv_cancel₀ h2pos.ne', mul_div_assoc', one_le_div hdenPos] at hmul
    push_cast at hmul ⊢
    linarith
  calc searchAdv F (n + alpha * t) ((alpha * t) * (B + 1))
        (regularWeightPMF F (alpha * t) (B + 1) (by omega)) S
      = searchAdv F (n + alpha * t) ((alpha * t) * B + alpha * t)
          (extendZeroPMF ((alpha * t) * B) (alpha * t)
            (unifFinsetPMF (binaryBlockAtMostOneSet F t B alpha)
              (binaryBlockAtMostOneSet_nonempty F hB (by omega))))
          (fun x => (regFromCondTransform x).bind S) := h1
    _ ≤ searchAdv F n ((alpha * t) * B)
          (unifFinsetPMF (binaryBlockAtMostOneSet F t B alpha)
            (binaryBlockAtMostOneSet_nonempty F hB (by omega)))
          (exactToRegularSearchRed F n t B alpha S) := h2
    _ ≤ (((binaryExactWeightSet F ((alpha * t) * B) t).card : ℝ) /
          ((binaryBlockAtMostOneSet F t B alpha).card : ℝ)) *
          searchAdv F n ((alpha * t) * B)
            (binaryExactWeightPMF F ((alpha * t) * B) t htLe)
            (exactToRegularSearchRed F n t B alpha S) := h3
    _ ≤ (2 : ℝ) ^ ((t : ℝ) / (alpha : ℝ)) *
          searchAdv F n ((alpha * t) * B)
            (binaryExactWeightPMF F ((alpha * t) * B) t htLe)
            (exactToRegularSearchRed F n t B alpha S) :=
        mul_le_mul_of_nonneg_right hratio (searchAdv_nonneg _ _ _ _ _)

/-- **`LWYY24` Theorem 2 Specialized to Binary Exact-Weight LPN over `ZMod 2`**:
Directly reduces standard `exactWeightPMF (ZMod 2) ((alpha * t) * B) t` to
`regularWeightPMF (ZMod 2) (alpha * t) (B + 1)` with exact loss `2^{t / alpha}`! -/
theorem exact_to_regular_lpn_zmod2_pmf
    (n t B alpha : ℕ) (hB : 1 ≤ B) (hα : 2 ≤ alpha)
    (S : Matrix (Fin ((alpha * t) * (B + 1))) (Fin (n + alpha * t)) (ZMod 2) ×
         (Fin ((alpha * t) * (B + 1)) → ZMod 2) → PMF (Fin (n + alpha * t) → ZMod 2)) :
    searchAdv (ZMod 2) (n + alpha * t) ((alpha * t) * (B + 1))
      (regularWeightPMF (ZMod 2) (alpha * t) (B + 1) (by omega)) S ≤
      (2 : ℝ) ^ ((t : ℝ) / (alpha : ℝ)) *
        searchAdv (ZMod 2) n ((alpha * t) * B)
          (exactWeightPMF (ZMod 2) ((alpha * t) * B) t (le_mul_mul_of_pos hB (by omega)))
          (exactToRegularSearchRed (ZMod 2) n t B alpha S) := by
  rw [← binaryExactWeightPMF_zmod2]
  exact exact_to_regular_lpn_pmf (ZMod 2) n t B alpha hB hα S

/-- **Closed End-to-End `LWYY24` Theorem 2 Kernel-Certified Security Theorem**:
Directly composes `exact_to_regular_lpn_pmf` + `certifyExactToRegularLPNSecurity_sound`
with ZERO unproved assumptions! -/
theorem exact_to_regular_lpn_cert_pmf (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {srcBits targetBits : ℚ} {n t B alpha : ℕ} (hB : 1 ≤ B)
    (S : Matrix (Fin ((alpha * t) * (B + 1))) (Fin (n + alpha * t)) F ×
         (Fin ((alpha * t) * (B + 1)) → F) → PMF (Fin (n + alpha * t) → F))
    (hcert : certifyExactToRegularLPNSecurity srcBits targetBits t alpha = true)
    (hSrc : searchAdv F n ((alpha * t) * B)
        (binaryExactWeightPMF F ((alpha * t) * B) t (le_mul_mul_of_pos hB (by
          unfold certifyExactToRegularLPNSecurity at hcert
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
          omega)))
        (exactToRegularSearchRed F n t B alpha S) ≤ (2 : ℝ) ^ (-(srcBits : ℝ))) :
    searchAdv F (n + alpha * t) ((alpha * t) * (B + 1))
      (regularWeightPMF F (alpha * t) (B + 1) (by omega)) S ≤
      (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  have hα2 : 2 ≤ alpha := by
    unfold certifyExactToRegularLPNSecurity at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    exact hcert.1
  exact certifyExactToRegularLPNSecurity_sound hcert hSrc
    (exact_to_regular_lpn_pmf F n t B alpha hB hα2 S)

/-- **Closed End-to-End `LWYY24` Theorem 2 Kernel-Certified Security Theorem over `ZMod 2`**:
Directly from standard `exactWeightPMF (ZMod 2)`! -/
theorem exact_to_regular_lpn_zmod2_cert_pmf
    {srcBits targetBits : ℚ} {n t B alpha : ℕ} (hB : 1 ≤ B)
    (S : Matrix (Fin ((alpha * t) * (B + 1))) (Fin (n + alpha * t)) (ZMod 2) ×
         (Fin ((alpha * t) * (B + 1)) → ZMod 2) → PMF (Fin (n + alpha * t) → ZMod 2))
    (hcert : certifyExactToRegularLPNSecurity srcBits targetBits t alpha = true)
    (hSrc : searchAdv (ZMod 2) n ((alpha * t) * B)
        (exactWeightPMF (ZMod 2) ((alpha * t) * B) t (le_mul_mul_of_pos hB (by
          unfold certifyExactToRegularLPNSecurity at hcert
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
          omega)))
        (exactToRegularSearchRed (ZMod 2) n t B alpha S) ≤ (2 : ℝ) ^ (-(srcBits : ℝ))) :
    searchAdv (ZMod 2) (n + alpha * t) ((alpha * t) * (B + 1))
      (regularWeightPMF (ZMod 2) (alpha * t) (B + 1) (by omega)) S ≤
      (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  have hα2 : 2 ≤ alpha := by
    unfold certifyExactToRegularLPNSecurity at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    exact hcert.1
  exact certifyExactToRegularLPNSecurity_sound hcert hSrc
    (exact_to_regular_lpn_zmod2_pmf n t B alpha hB hα2 S)

/-- **`FJR22` Theorem 1 (`α = 1`, ANY Finite Field `F`, Search-LPN)**:
Direct exact-weight → regular-weight reduction with exact penalty `Nat.choose (t * B) t / B ^ t`. -/
theorem fjr22_exact_to_regular_lpn_search_pmf (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n t B : ℕ) (hB : 1 ≤ B)
    (S : Matrix (Fin (t * B)) (Fin n) F × (Fin (t * B) → F) → PMF (Fin n → F)) :
    searchAdv F n (t * B) (regularWeightPMF F t B hB) S ≤
      ((Nat.choose (t * B) t : ℝ) / (B : ℝ) ^ t) *
        searchAdv F n (t * B) (exactWeightPMF F (t * B) t (by nlinarith)) S := by
  have hsub := (regular_subset_exact_weight_card F t B).1
  have h1 := searchAdv_subset_le F n (t * B) hsub
    (regularWeightSet_nonempty F hB) (exactWeightSet_nonempty F (by nlinarith)) S
  have hratio :
      ((exactWeightSet F (t * B) t).card : ℝ) / ((regularWeightSet F t B).card : ℝ) =
      (Nat.choose (t * B) t : ℝ) / (B : ℝ) ^ t := by
    rw [(regular_subset_exact_weight_card F t B).2.1, (regular_subset_exact_weight_card F t B).2.2]
    have hcard : (0 : ℝ) < ((Fintype.card F - 1 : ℕ) : ℝ) := by
      have := Fintype.one_lt_card (α := F); exact_mod_cast (by omega : 0 < Fintype.card F - 1)
    push_cast
    rw [mul_pow]
    field_simp [pow_ne_zero t hcard.ne']
  rw [hratio] at h1
  exact h1

/-- **`FJR22` Theorem 1 Decisional Variant (ANY Finite Field `F`, via `OtherLaw` Rényi-2)**:
Composes `regular_subset_exact_weight_card` + `renyi2_unifFinsetPMF` + `other_law_renyi2_closed_pmf`
to bound decisional Regular-LPN`(nSrc + 2, t * B, t)` directly from decisional Exact-LPN`(nSrc, t * B, t)`! -/
theorem fjr22_exact_to_regular_lpn_decisional_pmf (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (nSrc t B : ℕ) (hB : 1 ≤ B)
    (D : Matrix (Fin (t * B)) (Fin (nSrc + 2)) F × (Fin (t * B) → F) → Bool) :
    plainAdv F (nSrc + 2) (t * B) (regularWeightPMF F t B hB) D ≤
      Real.sqrt (2 * ((Nat.choose (t * B) t : ℝ) / (B : ℝ) ^ t) *
        (plainAdvRand F nSrc (t * B) (exactWeightPMF F (t * B) t (by nlinarith))
            (errorFreeIterRed 2 (twoCallRankOneRed D)) +
          (Fintype.card F : ℝ) ^ (-(nSrc : ℤ)) / ((Fintype.card F : ℝ) - 1))) := by
  have hnu : nonUnitFrac F ≤ 1 / (Fintype.card F : ℝ) := by
    classical
    unfold nonUnitFrac
    rw [nonUnitCount_eq, one_div, div_eq_mul_inv]
    have hfilt : (Finset.univ.filter (fun x : F => ¬ IsUnit x)) = {0} := by
      ext x; simp [isUnit_iff_ne_zero]
    rw [hfilt, Finset.card_singleton, Nat.cast_one, one_mul]
  have hsub := (regular_subset_exact_weight_card F t B).1
  have habs : ∀ e : Fin (t * B) → F,
      regularWeightPMF F t B hB e ≠ 0 → exactWeightPMF F (t * B) t (by nlinarith) e ≠ 0 := by
    intro e he
    simp only [regularWeightPMF, exactWeightPMF, unifFinsetPMF_apply] at he ⊢
    by_cases hmem : e ∈ regularWeightSet F t B
    · rw [ite_eq_left (hsub hmem)]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    · simp [hmem] at he
  have hclosed := other_law_renyi2_closed_pmf F nSrc (t * B) (Fintype.card F)
    (Fintype.one_lt_card (α := F)) hnu (unifPMF (Fin (nSrc + 2) → F))
    (exactWeightPMF F (t * B) t (by nlinarith)) (regularWeightPMF F t B hB) habs D
  have hrenyiU : renyi2 (unifPMF (Fin (nSrc + 2) → F)) (unifPMF (Fin (nSrc + 2) → F)) = 1 := by
    unfold renyi2
    have hterm : ∀ s : Fin (nSrc + 2) → F,
        ((unifPMF (Fin (nSrc + 2) → F) s).toReal) ^ 2 / (unifPMF (Fin (nSrc + 2) → F) s).toReal =
        (unifPMF (Fin (nSrc + 2) → F) s).toReal := by
      intro s
      have hpos : 0 < (unifPMF (Fin (nSrc + 2) → F) s).toReal := by
        rw [unifPMF_toReal]; exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
      field_simp [hpos.ne']
    simp_rw [hterm, pmf_sum_toReal_eq_one]
  have hrenyiE : renyi2 (regularWeightPMF F t B hB) (exactWeightPMF F (t * B) t (by nlinarith)) =
      (Nat.choose (t * B) t : ℝ) / (B : ℝ) ^ t := by
    rw [regularWeightPMF, exactWeightPMF, renyi2_unifFinsetPMF hsub]
    rw [(regular_subset_exact_weight_card F t B).2.1, (regular_subset_exact_weight_card F t B).2.2]
    have hcard : (0 : ℝ) < ((Fintype.card F - 1 : ℕ) : ℝ) := by
      have := Fintype.one_lt_card (α := F); exact_mod_cast (by omega : 0 < Fintype.card F - 1)
    push_cast
    rw [mul_pow]
    field_simp [pow_ne_zero t hcard.ne']
  rw [hrenyiU, hrenyiE, mul_one] at hclosed
  exact hclosed

end

end FormalProof4FHE.LWE.Estimator.LPNReductionsTheory
