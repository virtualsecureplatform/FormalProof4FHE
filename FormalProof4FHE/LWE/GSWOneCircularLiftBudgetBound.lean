import FormalProof4FHE.LWE.GSWOneCircularLiftGameSecurity
import FormalProof4FHE.LWE.GSWOneCircularFiniteWorkSecurity

/-! # Statistical bounds for a short binary LWE premise -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LiftBudget
open GSWSelfKey Prediction Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open PublicChallenge (levels)
open LiftBlock (Fits slack)
open ConcreteBudget (coefficient)
open FiniteBlock (masking)

/-! ## Integer checks for the joint statistical comparison -/

section

variable {q r m c B size rounds δ : ℕ}
local notation "D" => (1 / (2:ℝ)^δ)

theorem retry (h : m * 2^δ ≤ 2^rounds) : (m:ℝ) * (1/2:ℝ)^rounds ≤ D := by
  rw [div_pow,one_pow,← mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast h

theorem shift (h : m * B * 2^δ ≤ 2*r+1) :
    (m:ℝ) * ((B:ℝ)/(2*r+1)) ≤ D := by
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast h

/-- Bound the two collision terms before taking a square root.
Both checks use integers. -/
theorem joint (hs : 0 < size)
    (ht : c^2*q*(4*B)*(2^δ)^2 ≤ (2*r+1)^2)
    (hp : c^2*q*2*(2^δ)^2 ≤ size) :
    (c:ℝ) * SubsetShift.gap q r B size ≤ 2*D := by
  have ha : (c:ℝ)^2*q*(4*B/((2:ℝ)*r+1)^2) ≤ D^2 := by
    rw [← mul_div_assoc,div_pow,one_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast ht
  have hb : (c:ℝ)^2*q*(2/(size:ℝ)) ≤ D^2 := by
    rw [← mul_div_assoc,div_pow,one_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast hp
  unfold SubsetShift.gap
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_assoc, mul_add, mul_pow]
  linarith only [ha,hb,sq_nonneg D]

end

/-! ## Cancelling the common power of two -/

section

variable {q r m c B size rounds δ : ℕ}

/-- Cancel the power of two shared by the large modulus and
the embedded errors. Only the small word width enters the check. -/
theorem rescale {a s w u : ℕ}
    (hs : u*2^w = 2^s*r) (ha : a*2^s ≤ 2^w) : a*u ≤ r := by
  apply Nat.le_of_mul_le_mul_left (c := 2^s) _ (by positivity)
  rw [← hs, show 2^s*(a*u) = u*(a*2^s) by ring]
  exact Nat.mul_le_mul_left u ha

theorem rescale_sq {a s w u : ℕ}
    (hq : q = u*2^w) (hs : q = 2^s*r) (ha : a*(2^s)^2 ≤ 2^w) :
    a*u*q ≤ r^2 := by
  have hb := rescale (a := a*2^s) (s := s) (hq.symm.trans hs)
    (by rw [mul_assoc,← sq]; exact ha)
  rw [hs,show a*u*(2^s*r) = (a*2^s*u)*r by ring,sq]
  exact Nat.mul_le_mul_right _ hb

theorem limit_eq (n u ρ : ℕ) : SplitLift.limit n u ρ = (1+ρ+n)*u := by
  unfold SplitLift.limit
  ring

/-- Joint shifts use the squared denominator. The factor of four in
the collision estimate cancels against the doubled interval radius. -/
theorem collisions {n ρ s w u : ℕ} (hq : q = u*2^w)
    (hs : q = 2^s*r)
    (ht : c^2*(m+1)*(1+ρ+n)*(2^δ)^2*(2^s)^2 ≤ 2^w) :
    c^2*q*(4*((m+1)*SplitLift.limit n u ρ))*(2^δ)^2 ≤ (2*r+1)^2 := by
  have hh := rescale_sq hq hs ht
  rw [limit_eq]
  refine le_trans ?_ (Nat.pow_le_pow_left (Nat.le_succ (2*r)) 2)
  rw [mul_pow 2 r]
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left (2^2) hh)

end

/-! ## Small integer checks for the lifted security theorem -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "q" => modulus k
local notation "pub" => publicSamples k
local notation "M" => count k
local notation "C" => ((dimension k+1) * levels k)
local notation "s" => scale k
local notation "r" => wideRadius k
variable {w ρ δ : ℕ}
local notation "u" => (2^(width k-w) : ℕ)

/-- These checks contain no large-modulus samples, distributions or
square roots. The margin δ bounds each contribution separately. -/
structure Short (w ρ δ : ℕ) : Prop where
  width_le : w ≤ W
  carry : 2*(M+1)*(1+ρ+N)*2^s ≤ 2^w
  shift : M*(1+ρ+N)*2^δ*2^s ≤ 2^w
  joint : C^2*(M+1)*(1+ρ+N)*(2^δ)^2*(2^s)^2 ≤ 2^w
  retry : M*2^δ ≤ 2^(retries k)

theorem fits (hk : 1 ≤ k) (h : Short k w ρ δ) : Fits k w ρ := by
  have hq : q = u*2^w := by
    unfold modulus
    rw [← pow_add,Nat.sub_add_cancel h.width_le]
    rfl
  have hs : 4 ≤ 2^s := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ s by unfold scale; omega)
  have hr : 0 < r := by unfold wideRadius weight radius; positivity
  refine ⟨h.width_le,?_,?_⟩
  · rw [← radius_eq k hk]
    nlinarith
  · rw [limit_eq]
    exact le_trans (le_of_eq (by ring)) (rescale (hq.symm.trans (radius_eq k hk).symm) h.carry)

theorem selectors (h : coefficient k * 2^δ ≤ 2^k) :
    C^2*q*2*(2^δ)^2 ≤ 2^pub := by
  have hc : C * 2^δ ≤ 2^k :=
    (Nat.mul_le_mul_right (2^δ) (Nat.le_add_left C (N^2))).trans h
  have hq : q ≤ 2^GSWQuadraticPreimageParameters.growth k := by
    unfold GSWQuadraticPreimageParameters.growth modulus
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  rw [publicSamples,pow_succ 2,pow_add 2,mul_comm 2 k,pow_mul 2]
  have hh := Nat.mul_le_mul_right 2 (Nat.mul_le_mul hq (Nat.pow_le_pow_left hc 2))
  exact le_trans (le_of_eq (by ring)) hh

end

/-! ## Bounding the additive error of the lift -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "q" => modulus k
local notation "pub" => publicSamples k
local notation "M" => count k
local notation "C" => ((dimension k+1) * levels k)
local notation "r" => wideRadius k
variable {w ρ δ : ℕ}
local notation "u" => (2^(width k-w) : ℕ)
local notation "B" => SplitLift.limit (dimension k) (2^(width k-w)) ρ
local notation "D" => (1 / (2:ℝ)^δ)

theorem masking_eq :
    ((C:ℕ):ℝ) * PublicSubset.unitLoss q N (2^pub) = masking k := by
  unfold PublicSubset.unitLoss masking
  rw [pow_succ,mul_comm ((q:ℝ)^N)]
  push_cast
  rfl

theorem extra (hk : 1 ≤ k) (hc : coefficient k * 2^δ ≤ 2^k) (h : Short k w ρ δ) :
    slack k w ρ ≤ masking k + 4 * D := by
  have hq := LiftBlock.factor k (fits k hk h)
  have hs := (radius_eq k hk).symm
  have ha : M*B*2^δ ≤ 2*r+1 := by
    have ht := rescale (hq.symm.trans hs) h.shift
    rw [limit_eq,show M*((1+ρ+N)*u)*2^δ = M*(1+ρ+N)*2^δ*u by ring]
    omega
  have hg := joint (by positivity) (collisions hq hs h.joint) (selectors k hc)
  unfold slack PublicSubset.cost PublicSubset.gap SubsetShift.error
  rw [masking_eq]
  linarith only [retry h.retry,shift ha,hg]

end

end FormalProof4FHE.LWE.GSWOneCircular.LiftBudget
