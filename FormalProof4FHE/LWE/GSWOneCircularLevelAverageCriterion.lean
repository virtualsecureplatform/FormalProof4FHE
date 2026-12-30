import FormalProof4FHE.LWE.GSWOneCircularLevelPairSecurity
import FormalProof4FHE.LWE.GSWOneCircularBinaryGateAlgebra

/-! # Integrated moment bounds for public sums of row programs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelAverage
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open FreeSet (aux)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open PhaseBatch (phase)
open LevelMoment (moment)

open OnePairPhase (Cost change)

open Mini.Remix.Roll.Wet (swap)
open UniversalShuffle (integrate)

/-! ## Fixing the coins of a sum of noisy outputs -/

section

variable {Ω A : Type} [Fintype Ω] [Fintype A] (P : ProbComp Ω) (μ : ProbComp A)
  (f : Ω → A → ℝ)
local notation "avg" => fun x ↦ expectation μ (f x)
local notation "en" => expectation P fun x ↦ expectation μ fun y ↦ f x y ^ 2

theorem below (F : A → ℝ) : ∃ a, F a ≤ expectation μ F := by
  have : Nonempty A := (support_nonempty μ).to_type
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ F Finset.univ_nonempty
  refine ⟨a,?_⟩
  calc
    F a = expectation μ (fun _ ↦ F a) := (expectation_const _ _).symm
    _ ≤ _ := integrate _ fun b ↦ ha b (Finset.mem_univ b)

theorem step (g : Ω → ℝ) :
    ∃ a, (expectation P fun x ↦ (g x + f x a)^2) ≤
      (expectation P fun x ↦ (g x + (avg) x)^2) + en := by
  obtain ⟨a,ha⟩ := below μ (fun a ↦ expectation P fun x ↦ (g x + f x a)^2)
  refine ⟨a,ha.trans ?_⟩
  rw [swap,← expectation_add]
  apply integrate
  intro x
  have he (y : A) : (g x + f x y)^2 = (g x)^2 + (2*g x)*f x y + f x y ^ 2 := by ring
  simp only [he,expectation_add,expectation_const,expectation_const_mul]
  nlinarith [sq_nonneg (expectation μ (f x))]

/-- Fix all coins independently of the input. Each summand costs at most
its raw second moment in the integrated squared error. -/
theorem select (m : ℕ) (g : Ω → ℝ) :
    ∃ a : Fin m → A, (expectation P fun x ↦ (g x + ∑ i, f x (a i))^2) ≤
      (expectation P fun x ↦ (g x + m * expectation μ (f x))^2) + m * (en) := by
  induction m generalizing g with
  | zero => exact ⟨Fin.elim0,by simp⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih (fun x ↦ g x + expectation μ (f x))
    obtain ⟨b,hb⟩ := step P μ f (fun x ↦ g x + ∑ i, f x (a i))
    refine ⟨Fin.cons b a,?_⟩
    have e (x : Ω) : g x + ∑ i, f x ((Fin.cons b a : Fin (m+1) → A) i) = g x + ∑ i, f x (a i) + f x b := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      abel
    have e₁ (x : Ω) : g x + ∑ i, f x (a i) + expectation μ (f x) =
        g x + expectation μ (f x) + ∑ i, f x (a i) := by abel
    have e₂ (x : Ω) : g x + (↑(m+1):ℝ) * expectation μ (f x) =
        g x + expectation μ (f x) + m * expectation μ (f x) := by push_cast; ring
    simp only [e,e₂]
    simp only [e₁] at hb
    exact hb.trans ((add_le_add_left ha _).trans (by push_cast; exact le_of_eq (by ring)))

end

/-! ## Compiling a sum of public row programs -/

section
variable (k z : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Ω" => Bits (aux k) × IntervalTriangle.Table k
local notation "φ" => BinaryGate.phase k
local notation "A₀" => adder (width (FreeSet.index k))

def joint : ProbComp Ω := do
  let s ← $ᵗ Ks
  let X ← trial s
  return (s,X)

theorem pair (F : Ω → ℝ) :
    expectation (joint k) F = 𝔼 s : Ks, expectation (trial s) fun X ↦ F (s,X) := by
  simp only [joint,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

variable {m : ℕ}

def total (C : Row) (V : Fin m → Map) (X : Tr) : Row :=
  (C.1 + ∑ t, (V t X).1, C.2 + ∑ t, (V t X).2)

theorem linear (C : Row) (V : Fin m → Map) (X : Tr) (s : Ks) :
    φ s (total k C V X) = φ s C + ∑ t, φ s (V t X) := by
  simp only [BinaryGate.phase,total,dotProduct_add,dotProduct_sum,Finset.sum_sub_distrib]
  abel

theorem circuit (C : Row) (V : Fin m → Map) {r : ℕ} (hc : ∀ t, Cost k (V t) r) :
    Cost k (total k C V) (m * (r + A₀) + A₀) := by
  have hw : p = 2 ^ w := by unfold modulus; rfl
  constructor
  · intro i
    simp only [total,Pi.add_apply,Finset.sum_apply]
    have h := sum hw (fun t X ↦ (V t X).1 i) (fun t ↦ (hc t).1 i) Finset.univ
    simpa only [Finset.card_univ,Fintype.card_fin,zero_add] using plus hw (constant (C.1 i)) h
  have h := sum hw (fun t X ↦ (V t X).2) (fun t ↦ (hc t).2) Finset.univ
  simpa only [Finset.card_univ,Fintype.card_fin,zero_add,total] using! plus hw (constant C.2) h

noncomputable def price : Polynomial ℕ :=
  let t := (Polynomial.X+1)^2
  t*(4*t+2)

theorem price_bound : A₀ ≤ price.eval k := by
  have h : price.eval k = adder (width k) := by
    simp only [price,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one]
    rfl
  rw [h]
  have := (IntervalTriangle.widths k).2.2
  unfold adder
  gcongr

noncomputable def size (C L : Polynomial ℕ) := L * (C + price) + price

theorem size_bound (C L : Polynomial ℕ) (hm : m ≤ L.eval k) :
    m*(C.eval k + A₀) + A₀ ≤ (size C L).eval k := by
  rw [size,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_add]
  have := price_bound k
  gcongr

end

/-! ## Integer lifts control modular phase failures -/

section
variable (k z : ℕ)
local notation "D" => 2^(width (FreeSet.index k) - 2*z)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "mag" => LatticeCrypto.centeredRepr
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Ω" => Bits (aux k) × IntervalTriangle.Table k
local notation "φ" => BinaryGate.phase k

theorem tail (i j : I) (U : Map) (s : Ks) (X : Tr) (t : ℤ)
    (ht : φ s (U X) - LevelPair.target k z i j s = (t:R)) :
    ((D:ℕ):ℝ)^2 * LevelPair.miss k z i j U s X ≤ 4 * (t:ℝ)^2 := by
  unfold LevelPair.miss
  split
  · rw [mul_zero]
    positivity
  next h =>
    have h₀ : D/2 < t.natAbs := by
      unfold LevelPair.Good at h
      change ¬ (mag (φ s (U X) - LevelPair.target k z i j s)).natAbs ≤ D/2 at h
      rw [ht] at h
      exact (lt_of_not_ge h).trans_le (centeredRepr_intCast_natAbs_le t)
    have hh : ((D:ℕ):ℤ) ≤ 2*|t| := by rw [← Int.natCast_natAbs]; omega
    have hl : ((D:ℕ):ℝ) ≤ 2*|(t:ℝ)| := by exact_mod_cast hh
    rw [mul_one]
    apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2)
    rw [mul_pow,sq_abs]
    norm_num

theorem risk (i j : I) (U : Map) (f : Ω → ℤ)
    (hf : ∀ s X, φ s (U X) - LevelPair.target k z i j s = (f (s,X):R)) :
    ((D:ℕ):ℝ)^2 * LevelPair.error k z i j U ≤
      4 * expectation (joint k) (fun x ↦ (f x:ℝ)^2) := by
  rw [← expectation_const_mul]
  have h := integrate (joint k) fun x ↦ tail k z i j U x.1 x.2 (f x) (hf x.1 x.2)
  rw [expectation_const_mul,pair] at h
  exact h

end

/-! ## The integrated moment criterion for one approximate pair -/

section
variable (k z : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "D" => 2^(width (FreeSet.index k) - 2*z)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Ω" => Bits (aux k) × IntervalTriangle.Table k
local notation "φ" => BinaryGate.phase k

variable {A : Type} [Fintype A]

noncomputable def bound (μ : ProbComp A) (g : Ks → ℤ) (f : Ω → A → ℤ) (m : ℕ) :=
  (expectation (joint k) fun x ↦ ((g x.1:ℝ) + m * expectation μ (fun a ↦ (f x a:ℝ)))^2) +
    m * expectation (joint k) (fun x ↦ expectation μ (fun a ↦ (f x a:ℝ)^2))

theorem enough (i j : I) (h : i < j) (μ : ProbComp A) (C : Row) (V : A → Map)
    (g : Ks → ℤ) (f : Ω → A → ℤ)
    (hg : ∀ s, φ s C - LevelPair.target k z i j s = (g s:R))
    (hf : ∀ (x : Ω) a, φ x.1 (V a x.2) = (f x a:R))
    (P L : Polynomial ℕ) (hv : ∀ a, Cost k (V a) (P.eval k)) {m : ℕ} (hm : m ≤ L.eval k)
    (hb : 8 * (n:ℝ) * bound k μ g f m ≤ ((D:ℕ):ℝ)^2) :
    LevelPair.Enough k z ((size P L).eval k) := by
  obtain ⟨a,ha⟩ := select (joint k) μ (fun x y ↦ (f x y:ℝ)) m (fun x ↦ (g x.1:ℝ))
  let U := total k C (fun t ↦ V (a t))
  have hu := circuit k C (fun t ↦ V (a t)) (fun t ↦ hv (a t))
  have hc := size_bound k P L hm
  refine ⟨i,j,U,h,⟨fun t ↦ (hu.1 t).budget hc,hu.2.budget hc⟩,?_⟩
  let e : Ω → ℤ := fun x ↦ g x.1 + ∑ t, f x (a t)
  have he (s : Ks) (X : Tr) : φ s (U X) - LevelPair.target k z i j s = (e (s,X):R) := by
    unfold U
    rw [linear]
    simp only [e,Int.cast_add,Int.cast_sum,← hg,← hf]
    abel
  have ha' : (expectation (joint k) fun x ↦ (e x:ℝ)^2) ≤ bound k μ g f m := by
    simpa only [e,Int.cast_add,Int.cast_sum,bound] using ha
  have ht := (risk k z i j U e he).trans (mul_le_mul_of_nonneg_left ha' (by norm_num))
  have hd : 0 < ((D:ℕ):ℝ)^2 := by positivity
  apply le_of_mul_le_mul_left _ hd
  linarith only [hb,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n)]

end

end FormalProof4FHE.LWE.GSWOneCircular.LevelAverage
