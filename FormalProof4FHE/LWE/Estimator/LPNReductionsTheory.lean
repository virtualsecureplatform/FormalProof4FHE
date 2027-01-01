/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.LPNReductions
public import FormalProof4FHE.LWE.Estimator.IntervalSoundness
public import FormalProof4FHE.LWE.Estimator.ReductionTheory
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
   - Theorem 4.4 (`primal_dual_parity_check_equiv`): Primal-LPN ↔ Dual-LPN syndrome equivalence.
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
`|F|^k / |F|^n` (`000063` Theorem 5.2 rank-deficiency bound). -/
theorem prob_not_surj_ZA_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n m k : ℕ}
    (Z : Matrix (Fin k) (Fin m) F) (hZ : Function.Surjective (Matrix.mulVec Z)) :
    ∑ A : Matrix (Fin m) (Fin n) F,
        (unifPMF (Matrix (Fin m) (Fin n) F) A).toReal *
          @ite ℝ (¬ Function.Surjective (Matrix.mulVec (Z * A))) (Classical.propDecidable _) 1 0 ≤
      ((Fintype.card F : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ n) := by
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
    _ ≤ ((Fintype.card F : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ n) := by
        rw [div_eq_mul_inv]
        have hcardLe : ((Finset.univ.erase (0 : Fin k → F)).card : ℝ) ≤ (Fintype.card F : ℝ) ^ k := by
          have h1 : (Finset.univ.erase (0 : Fin k → F)).card ≤ Fintype.card (Fin k → F) :=
            Finset.card_le_univ _
          rw [Fintype.card_fun, Fintype.card_fin] at h1
          exact_mod_cast h1
        exact mul_le_mul_of_nonneg_right hcardLe (by positivity)

/-- Per-hint/per-error gap for `error_leak_field_pmf`. -/
private def leakyErrorGap {F : Type*} [CommRing F] [Fintype F] {n m k : ℕ}
    (D : Matrix (Fin m) (Fin n) F × (Fin m → F) × (Fin k → F) → Bool)
    (y : Fin k → F) (e : Fin m → F) : ℝ :=
  (((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
      (unifPMF (Fin n → F)).map fun s => D (A, A *ᵥ s + e, y)) true).toReal -
  (((unifPMF (Matrix (Fin m) (Fin n) F)).bind fun A =>
      (unifPMF (Fin m → F)).map fun b => D (A, b, y)) true).toReal

/-- Key single-guess estimate for `000063` Theorem 5.2: for every guess `y : Fin k → F`, the
signed distinguishing gap of `errorLeakGuessRed Z y D` is within `|F|^k / |F|^n` of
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
      ((Fintype.card F : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ n) := by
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
        ((Fintype.card F : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ n) := by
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
      _ ≤ ((Fintype.card F : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ n) := prob_not_surj_ZA_le Z hZ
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
  calc
    |∑ e : Fin m → F,
        ((χ e).toReal * (((realForE e) true).toReal - (unifDistY true).toReal) -
         if Z *ᵥ e = y then (χ e).toReal * leakyErrorGap D y e else 0)|
      ≤ ∑ e : Fin m → F,
          |(χ e).toReal * (((realForE e) true).toReal - (unifDistY true).toReal) -
           if Z *ᵥ e = y then (χ e).toReal * leakyErrorGap D y e else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e : Fin m → F, (χ e).toReal * (((Fintype.card F : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ n)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases he : Z *ᵥ e = y
        · rw [ite_eq_left he, hcaseEq e he, sub_self, abs_zero]
          exact mul_nonneg (pmf_toReal_nonneg _ _) (by positivity)
        · rw [ite_eq_right he, sub_zero, abs_mul, abs_of_nonneg (pmf_toReal_nonneg _ _)]
          exact mul_le_mul_of_nonneg_left (hcaseNe e he) (pmf_toReal_nonneg _ _)
    _ = ((Fintype.card F : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ n) := by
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
  `leakyErrorAdv F n m k Z χ D ≤ |S| · (ε + |F|^k / |F|^n) + Pr_{e ← χ}[Z *ᵥ e ∉ S]`. -/
theorem error_leak_field_pmf_subset (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n m k : ℕ) (Z : Matrix (Fin k) (Fin m) F) (hZ : Function.Surjective (Matrix.mulVec Z))
    (S : Finset (Fin k → F)) (χ : PMF (Fin m → F))
    (D : Matrix (Fin m) (Fin n) F × (Fin m → F) × (Fin k → F) → Bool)
    (ε : ℝ) (hε : ∀ y ∈ S, plainAdvRand F n m χ (errorLeakGuessRed Z y D) ≤ ε) :
    leakyErrorAdv F n m k Z χ D ≤
      (S.card : ℝ) * (ε + ((Fintype.card F : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ n)) +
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
      (S.card : ℝ) * (ε + ((Fintype.card F : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ n)) := by
    calc
      |∑ y ∈ S, ∑ e : Fin m → F, if Z *ᵥ e = y then (χ e).toReal * leakyErrorGap D y e else 0|
        ≤ ∑ y ∈ S, |∑ e : Fin m → F, if Z *ᵥ e = y then (χ e).toReal * leakyErrorGap D y e else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ S, (ε + ((Fintype.card F : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ n)) := by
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
      _ = (S.card : ℝ) * (ε + ((Fintype.card F : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ n)) := by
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
  `leakyErrorAdv F n m k Z χ D ≤ |F|^k · (plainAdvRand F n m χ W + |F|^k / |F|^n)`. -/
theorem error_leak_field_pmf (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n m k : ℕ) (Z : Matrix (Fin k) (Fin m) F) (hZ : Function.Surjective (Matrix.mulVec Z))
    (χ : PMF (Fin m → F))
    (D : Matrix (Fin m) (Fin n) F × (Fin m → F) × (Fin k → F) → Bool) :
    ∃ σ : (Fin k → F) → Bool,
      leakyErrorAdv F n m k Z χ D ≤
        ((Fintype.card F : ℝ) ^ k) *
          (plainAdvRand F n m χ (errorLeakRandRed Z σ D) +
            ((Fintype.card F : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ n)) := by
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
        ∑ y : Fin k → F, (|diffY y| + ((Fintype.card F : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ n)) := by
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
      _ ≤ ∑ y : Fin k → F, (|diffY y| + ((Fintype.card F : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ n)) := by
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

/-- Soundness of `LPNReductions.errorFreeSampleOverheadLog2` (local-ring case `rho ≥ 2`). -/
theorem errorFreeSampleOverheadLog2_sound {n j rho prec : ℕ} (hrho : 2 ≤ rho) :
    (rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1) ≤
      (2 : ℝ) ^ ((errorFreeSampleOverheadLog2 n j rho prec).hi : ℝ) := by
  unfold errorFreeSampleOverheadLog2
  rw [ite_eq_left hrho]
  have hcont := localRingOverheadLog2_contains (n := n) (prec := prec) hrho
  have hpos : 0 < (rho : ℝ) ^ (-(n : ℤ)) / ((rho : ℝ) - 1) := by
    have hrhoPos : (0 : ℝ) < (rho : ℝ) := by positivity
    have hrhoM1 : (0 : ℝ) < (rho : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hrho
      linarith
    exact div_pos (zpow_pos hrhoPos _) hrhoM1
  exact two_rpow_neg_log2_le hpos hcont.2

/-- Soundness of `LPNReductions.errorFreeSampleGeneralOverheadLog2` (`000063` Lemma 6.2(b)). -/
theorem errorFreeSampleGeneralOverheadLog2_contains {n j prec : ℕ} {nu : ℚ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n) (hnu : 0 < nu) :
    (errorFreeSampleGeneralOverheadLog2 n j nu prec).Contains
      (Real.log (2 * (j : ℝ) * (nu : ℝ) ^ (n - j + 1)) / Real.log 2) := by
  unfold errorFreeSampleGeneralOverheadLog2
  have hcond : ¬ (j == 0 || j > n || nu ≤ 0) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]
    exact ⟨⟨by omega, by omega⟩, not_le.mpr hnu⟩
  rw [ite_eq_right hcond]
  have hnuR : (0 : ℝ) < (nu : ℝ) := by exact_mod_cast hnu
  have h1 : (Interval.log2 (Interval.ofNat (2 * j)) prec).Contains
      (Real.log ((2 * j : ℕ) : ℝ) / Real.log 2) :=
    (ofNat_contains (2 * j)).log2 (ofNat_lo_pos (by omega)) prec
  have h2 : (Interval.log2 (Interval.point nu) prec).Contains (Real.log (nu : ℝ) / Real.log 2) :=
    (point_contains nu).log2 hnu prec
  have hcomb := h1.add (h2.scaleNonneg (Nat.cast_nonneg (n - j + 1)))
  have hlogEq :
      Real.log (2 * (j : ℝ) * (nu : ℝ) ^ (n - j + 1)) / Real.log 2 =
      Real.log ((2 * j : ℕ) : ℝ) / Real.log 2 +
        (((n - j + 1 : ℕ) : ℚ) : ℝ) * (Real.log (nu : ℝ) / Real.log 2) := by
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

/-- **Certified Soundness of `LPNReductions.certifyCheapSamplerSecurity` (`000063` Thm 6.5)**:
Whenever `certifyCheapSamplerSecurity srcBits targetBits n m J nu L beta theta prec = true`,
if `ε ≤ 2^{-srcBits}` and
`advTarget ≤ L^m · (ε + 2 J ν^{n - J + 1}) + (L + β (θ - 1))^m / θ^{J + 1}`, then
`advTarget ≤ 2^{-targetBits}`! -/
theorem certifyCheapSamplerSecurity_sound {srcBits targetBits : ℚ} {n m J prec : ℕ}
    {nu L beta theta : ℚ} {ε advTarget : ℝ}
    (hcert : certifyCheapSamplerSecurity srcBits targetBits n m J nu L beta theta prec = true)
    (hε : ε ≤ (2 : ℝ) ^ (-(srcBits : ℝ)))
    (hRed : advTarget ≤
      (L : ℝ) ^ m * (ε + 2 * (J : ℝ) * (nu : ℝ) ^ (n - J + 1)) +
      ((L : ℝ) + (beta : ℝ) * ((theta : ℝ) - 1)) ^ m / (theta : ℝ) ^ (J + 1)) :
    advTarget ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  unfold certifyCheapSamplerSecurity translateCheapSamplerBits cheapSamplerBounds at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨hJn, hnu0⟩, hLpos⟩, hβ0⟩, hθ1⟩, hle⟩
  have hnotBad : ¬ (J > n || L ≤ 0 || beta < 0 || theta < 1 || nu < 0) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    exact ⟨⟨⟨⟨by omega, not_le.mpr hLpos⟩, not_lt.mpr hβ0⟩, not_lt.mpr hθ1⟩, not_lt.mpr hnu0⟩
  simp only [hnotBad, Bool.false_eq_true, ↓reduceIte] at hle
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hβR : (0 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hβ0
  have hθR : (1 : ℝ) ≤ (theta : ℝ) := by exact_mod_cast hθ1
  have hθPos : (0 : ℝ) < (theta : ℝ) := lt_of_lt_of_le zero_lt_one hθR
  have hbaseQ : (0 : ℚ) < L + beta * (theta - 1) := by
    have : 0 ≤ beta * (theta - 1) := mul_nonneg hβ0 (sub_nonneg.mpr hθ1)
    linarith
  have hbaseR : (0 : ℝ) < (L : ℝ) + (beta : ℝ) * ((theta : ℝ) - 1) := by exact_mod_cast hbaseQ
  -- Enclosure of `log₂(L^m)` = `m * log₂ L`:
  have hlogL := (point_contains L).log2 hLpos prec
  have hlogLm := hlogL.scaleNonneg (Nat.cast_nonneg m)
  have hLmEq : (L : ℝ) ^ m = (2 : ℝ) ^ ((m : ℝ) * (Real.log (L : ℝ) / Real.log 2)) :=
    pow_eq_two_rpow_log2 hLR m
  -- Enclosure of `log₂(L^m * 2^{-srcBits})`:
  have hsrcScaled := hlogLm.sub (point_contains srcBits)
  -- Enclosure of Chernoff term `T₂ = (L + β(θ - 1))^m / θ^{J + 1}`:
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
  -- Case split on `J == 0 || nu == 0` vs `J ≥ 1 ∧ nu > 0`:
  by_cases htriv : (J == 0 || nu == 0) = true
  · simp only [htriv, ↓reduceIte] at hle
    have hT1zero : (L : ℝ) ^ m * (2 * (J : ℝ) * (nu : ℝ) ^ (n - J + 1)) = 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at htriv
      rcases htriv with rfl | rfl
      · simp
      · simp [zero_pow (Nat.succ_ne_zero _)]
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
    have hnuPos : 0 < nu := by
      by_contra hle0
      have hnuEq0 : nu = 0 := le_antisymm (not_lt.mp hle0) hnu0
      exact htriv (by simp [hnuEq0])
    have hnonInv := errorFreeSampleGeneralOverheadLog2_contains hJ1 hJn hnuPos (prec := prec)
    have ht1Log := hlogLm.add hnonInv
    have haddTail := log2Add_contains ht1Log hlogChern prec
    have hnegNeg : ∀ I : Interval, Interval.neg (Interval.neg I) = I := fun ⟨a, b⟩ => by
      simp [Interval.neg]
    rw [hnegNeg] at hle
    have htot := log2Add_contains hsrcScaled haddTail prec
    have hnuR : (0 : ℝ) < (nu : ℝ) := by exact_mod_cast hnuPos
    have hT1Eq :
        (L : ℝ) ^ m * (2 * (J : ℝ) * (nu : ℝ) ^ (n - J + 1)) =
        (2 : ℝ) ^ (((m : ℚ) : ℝ) * (Real.log (L : ℝ) / Real.log 2) +
          Real.log (2 * (J : ℝ) * (nu : ℝ) ^ (n - J + 1)) / Real.log 2) := by
      have hpos : 0 < 2 * (J : ℝ) * (nu : ℝ) ^ (n - J + 1) := by positivity
      conv_lhs => rw [hLmEq, ← two_rpow_log2_eq hpos]
      rw [← Real.rpow_add (by norm_num)]
      push_cast; rfl
    have hleR : (targetBits : ℝ) ≤ -((RedCostModel.log2Add
        (Interval.sub (Interval.scaleNonneg (m : ℚ) (Interval.log2 (Interval.point L) prec)) (Interval.point srcBits))
        (RedCostModel.log2Add
          (Interval.add (Interval.scaleNonneg (m : ℚ) (Interval.log2 (Interval.point L) prec))
            (errorFreeSampleGeneralOverheadLog2 n J nu prec))
          (Interval.sub (Interval.scaleNonneg (m : ℚ) (Interval.log2 (Interval.point (L + beta * (theta - 1))) prec))
            (Interval.scaleNonneg ((J + 1 : ℕ) : ℚ) (Interval.log2 (Interval.point theta) prec))) prec)
        prec).hi : ℝ) := by exact_mod_cast hle
    calc advTarget
        ≤ (L : ℝ) ^ m * ε +
          ((L : ℝ) ^ m * (2 * (J : ℝ) * (nu : ℝ) ^ (n - J + 1)) +
           ((L : ℝ) + (beta : ℝ) * ((theta : ℝ) - 1)) ^ m / (theta : ℝ) ^ (J + 1)) := by
          linarith [hRed]
      _ ≤ (2 : ℝ) ^ (((m : ℚ) : ℝ) * (Real.log (L : ℝ) / Real.log 2) - (srcBits : ℝ)) +
          (2 : ℝ) ^ (log2AddReal
            (((m : ℚ) : ℝ) * (Real.log (L : ℝ) / Real.log 2) +
              Real.log (2 * (J : ℝ) * (nu : ℝ) ^ (n - J + 1)) / Real.log 2)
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

end

end FormalProof4FHE.LWE.Estimator.LPNReductionsTheory
