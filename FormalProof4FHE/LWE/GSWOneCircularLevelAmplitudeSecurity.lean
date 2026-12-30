import FormalProof4FHE.LWE.GSWOneCircularLevelAverageCriterion

/-! # Weak parity signals suffice for the fresh stored game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelAmplitude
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
open IntervalCover (noise)
open FreeSet (aux)
open ActiveSet (Full)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate

open OnePairPhase (Cost)

open UniversalShuffle (integrate)

open LevelAverage (joint)

/-! ## The weak output weight and the available number of summands -/

section
variable (k z : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "n" => Nat.choose (aux k) 2
local notation "D" => 2^(width (FreeSet.index k) - 2*z)
local notation "Ks" => Bits (aux k)
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "φ" => BinaryGate.phase k
local notation "α₀" => 2^(width (FreeSet.index k)-6*z)
local notation "L" => 2^(5*z)
local notation "F" => 2^(width (FreeSet.index k)-z-2)
local notation "E₀" => 2^(3*z)

def Ready := 6*z+2 ≤ w ∧ 128*n ≤ E₀

theorem ready (c : ℕ) : ∀ᶠ i in atTop, Ready i (Query.depth c i) := by
  filter_upwards [LevelRound.levels c 6,eventually_ge_atTop 128] with i hi hi'
  have he : 0 < i := by omega
  have h₀ := Query.depth_lower c i
  have hd : dimension i + 1 ≤ Query.budget c i := by
    exact (Nat.le_mul_of_pos_right _ (pow_pos he (2*c))).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos i))
  have ht : i+1 ≤ Query.budget c i := Nat.le_mul_of_pos_left _ (by positivity)
  have hz : 0 < Query.depth c i := Nat.succ_pos _
  refine ⟨by omega,?_⟩
  have h₁ : aux i ≤ 2^Query.depth c i := (IntervalTriangle.room i).trans (by omega)
  have h₂ : 128 ≤ 2^Query.depth c i := by omega
  rw [mul_comm 3,pow_mul,pow_succ _ 2,mul_comm]
  exact Nat.mul_le_mul ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left h₁ _)) h₂

theorem quarter (hr : Ready k z) : (L:ℕ) * α₀ = 4 * F := by
  have h := hr.1
  rw [show (4:ℕ) = 2^2 from rfl,← pow_add,← pow_add]
  congr 1
  omega

theorem square (hr : Ready k z) : (E₀:ℕ) * L * (α₀:ℕ)^2 = (D:ℕ)^2 := by
  have h := hr.1
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  congr 1
  omega

theorem limit (c : ℕ) : (2:ℕ)^(5*Query.depth c k) ≤ (Query.poly c ^ 5).eval k := by
  rw [mul_comm,pow_mul,Polynomial.eval_pow]
  exact Nat.pow_le_pow_left (by have := Query.depth_upper c k; omega) _

theorem calibrate (hr : Ready k z) {t : ℝ} (ht : ((α₀:ℕ):ℝ) ≤ 4*t) (hh : t ≤ 2*((α₀:ℕ):ℝ)) :
    ∃ m : ℕ, m ≤ L ∧ |(m:ℝ)*t - ((F:ℕ):ℝ)| ≤ 2*((α₀:ℕ):ℝ) := by
  have hp : 0 < ((α₀:ℕ):ℝ) := by positivity
  have ht' : 0 < t := by linarith
  have hq : ((L:ℕ):ℝ) * ((α₀:ℕ):ℝ) = 4 * ((F:ℕ):ℝ) := by exact_mod_cast quarter k z hr
  let m := ⌊((F:ℕ):ℝ) / t⌋₊
  have hl : (m:ℝ) * t ≤ ((F:ℕ):ℝ) := (le_div_iff₀ ht').mp (Nat.floor_le (by positivity))
  have hu : ((F:ℕ):ℝ) < (m+1:ℝ)*t := (div_lt_iff₀ ht').mp (Nat.lt_floor_add_one _)
  refine ⟨m,?_,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have hL : (m:ℝ)*t ≤ ((L:ℕ):ℝ)*t := by
    linarith only [hl,hq,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (L:ℕ))]
  exact_mod_cast (le_of_mul_le_mul_right hL ht')

def sign (b : Bool) : ℤ := if b then 1 else -1

def parity (i j : I) (s : Ks) := sign (xor (s i) (s j))

def offset (i j : I) : Row :=
  (Pi.single i (((2*F):ℕ):R) + Pi.single j (((2*F):ℕ):R),((F:ℕ):R))

def residual (i j : I) (s : Ks) : ℤ := -(parity k i j s * ((F:ℕ):ℤ))

theorem phase_offset (hr : Ready k z) (i j : I) (s : Ks) :
    φ s (offset k z i j) - LevelPair.target k z i j s = (residual k z i j s:R) := by
  have hw : (2:R)^(w-z) = 4*((F:ℕ):R) := by
    have := hr.1
    rw [Nat.cast_pow,Nat.cast_ofNat,show w-z = 2+(w-z-2) by omega,pow_add]
    norm_num
  rw [BinaryGate.phase,offset,dotProduct_add,dotProduct_single,dotProduct_single,
    LevelPair.target,hw]
  cases hi : s i <;> cases hj : s j <;>
    simp [residual,parity,sign,binaryEmbed,hi,hj] <;> ring

end

/-! ## Controlling the mean square by calibration and two moments -/

section

theorem shift_sq {a m t y v h sign : ℝ} (he : sign^2 = 1) (hc : |m*t-v| ≤ 2*h)
    (ha : a = -(sign*v)) :
    (a + m*y)^2 ≤ 2*m^2*(y - sign*t)^2 + 8*h^2 := by
  have h₁ : (sign*(m*t-v))^2 ≤ (2*h)^2 := by
    rw [mul_pow,he,one_mul,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hc _
  subst a
  nlinarith only [h₁,sq_nonneg (m*(y-sign*t) - sign*(m*t-v))]

theorem moments {m l r u v h : ℝ} (hm : 0 ≤ m) (hl : m ≤ l) (ho : 1 ≤ l)
    (hu : 0 ≤ u) (hb : l*u ≤ h^2) (hv : v ≤ 5*h^2)
    (hr : r ≤ 2*m^2*u + 8*h^2) : r + m*v ≤ 15*l*h^2 := by
  have h₁ : m^2*u ≤ l*h^2 := by
    calc
      _ ≤ l^2*u := by gcongr
      _ = l*(l*u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (le_trans zero_le_one ho)
  have h₂ : m*v ≤ l*(5*h^2) :=
    (mul_le_mul_of_nonneg_left hv hm).trans (mul_le_mul_of_nonneg_right hl (by positivity))
  linarith only [hr,h₁,h₂,mul_le_mul_of_nonneg_right ho (sq_nonneg h)]

end
section
variable (k z : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "D" => 2^(width (FreeSet.index k) - 2*z)
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Ω" => Bits (aux k) × IntervalTriangle.Table k
local notation "φ" => BinaryGate.phase k
local notation "α₀" => 2^(width (FreeSet.index k)-6*z)
local notation "L" => 2^(5*z)
local notation "F" => 2^(width (FreeSet.index k)-z-2)
local notation "E₀" => 2^(3*z)

variable {A : Type} [Fintype A]

noncomputable def bias (i j : I) (μ : ProbComp A) (f : Ω → A → ℤ) (t : ℝ) :=
  expectation (joint k) fun x ↦
    ((expectation μ fun a ↦ (f x a:ℝ)) - (parity k i j x.1:ℝ)*t)^2

noncomputable def energy (μ : ProbComp A) (f : Ω → A → ℤ) :=
  expectation (joint k) fun x ↦ expectation μ fun a ↦ (f x a:ℝ)^2

theorem estimate (i j : I) (μ : ProbComp A) (f : Ω → A → ℤ) {t : ℝ}
    (hb : ((L:ℕ):ℝ)*bias k i j μ f t ≤ ((α₀:ℕ):ℝ)^2)
    (hv : energy k μ f ≤ 5*((α₀:ℕ):ℝ)^2) {m : ℕ} (hm : m ≤ L)
    (hc : |(m:ℝ)*t - ((F:ℕ):ℝ)| ≤ 2*((α₀:ℕ):ℝ)) :
    LevelAverage.bound k μ (residual k z i j) f m ≤ 15*((L:ℕ):ℝ)*((α₀:ℕ):ℝ)^2 := by
  have ho : 1 ≤ ((L:ℕ):ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by decide : 0 < 2)
  have hu : 0 ≤ bias k i j μ f t := by
    rw [← expectation_const (joint k) 0]
    exact integrate _ (fun _ ↦ sq_nonneg _)
  refine moments (Nat.cast_nonneg _) (by exact_mod_cast hm) ho hu hb hv ?_
  rw [bias,← expectation_const_mul,← expectation_const (joint k) (8*((α₀:ℕ):ℝ)^2),
    ← expectation_add]
  refine integrate _ fun x ↦ shift_sq ?_ hc ?_
  · unfold parity sign
    split <;> norm_num
  simp only [residual,Int.cast_neg,Int.cast_mul,Int.cast_natCast]

theorem room (hr : Ready k z) :
    8 * (n:ℝ) * (15*((L:ℕ):ℝ)*((α₀:ℕ):ℝ)^2) ≤ ((D:ℕ):ℝ)^2 := by
  have h : (8:ℕ)*n*15 ≤ E₀ := by have := hr.2; omega
  exact_mod_cast (show (8:ℕ)*n*(15*L*(α₀:ℕ)^2) ≤ (D:ℕ)^2 from by
    rw [← square k z hr,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))

def Weak (r : ℕ) :=
  ∃ (i j : I), i < j ∧ ∃ (A : Type) (_ : Fintype A) (μ : ProbComp A) (V : A → Map)
    (f : Ω → A → ℤ) (t : ℝ),
      (∀ a, Cost k (V a) r) ∧
      (∀ (x : Ω) a, φ x.1 (V a x.2) = (f x a:R)) ∧
      ((α₀:ℕ):ℝ) ≤ 4*t ∧ t ≤ 2*((α₀:ℕ):ℝ) ∧
      ((L:ℕ):ℝ)*bias k i j μ f t ≤ ((α₀:ℕ):ℝ)^2 ∧
      energy k μ f ≤ 5*((α₀:ℕ):ℝ)^2

theorem enough (hr : Ready k z) (P Q : Polynomial ℕ) (h : Weak k z (P.eval k))
    (hq : L ≤ Q.eval k) : LevelPair.Enough k z ((LevelAverage.size P Q).eval k) := by
  obtain ⟨i,j,hij,A,hA,μ,V,f,t,hv,hf,ht,ht',hb,he⟩ := h
  obtain ⟨m,hm,hc⟩ := calibrate k z hr ht ht'
  refine LevelAverage.enough k z i j hij μ (offset k z i j) V (residual k z i j) f
    (phase_offset k z hr i j) hf P Q hv (hm.trans hq) ?_
  exact (mul_le_mul_of_nonneg_left (estimate k z i j μ f hb he hm hc)
    (by positivity)).trans (room k z hr)

end

def Programs : Prop :=
  ∀ c : ℕ, ∃ P : Polynomial ℕ, ∀ᶠ i in atTop, Weak i (Query.depth c i) (P.eval i)

theorem programs (h : Programs) : LevelPair.Programs := by
  intro c
  obtain ⟨P,hp⟩ := h c
  refine ⟨LevelAverage.size P (Query.poly c ^ 5),?_⟩
  filter_upwards [hp,ready c] with k hk hr
  exact enough k _ hr P _ hk (limit k c)

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  LevelPair.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.LevelAmplitude
