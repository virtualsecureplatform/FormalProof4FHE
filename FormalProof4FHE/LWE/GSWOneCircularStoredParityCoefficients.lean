import FormalProof4FHE.LWE.GSWOneCircularStoredParityEquation

/-! # Uniform coefficients in the exact equation and independent low digits -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Coefficients
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LatticeCrypto
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "j₀" => Swap.first k

open Digits.Carry (block pos hint)
local notation "W" => block k
local notation "T" => ZMod (2^k)
local notation "U" => Fin N → T

def high (A : AType) : U := fun i ↦ ↑((A i j₀).val / W)

def low (A : AType) : Fin N → ℕ := fun i ↦ (A i j₀).val % W

def shift (u : U) : AType :=
  Matrix.of fun i j ↦ if j = j₀ then ↑(u i).val * (↑W : R) else 0

theorem linear (s : Secret k) (A : AType) :
    hint k s A = ↑((binaryEmbed s ⬝ᵥ high k A : T).val * W) := by
  have h : (binaryEmbed s ⬝ᵥ high k A : T) = ↑(Carry.total k s A) := by
    rw [Carry.total,Nat.cast_sum,dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases h : s i <;> simp [high,binaryEmbed,h]
  rw [h,ZMod.val_natCast]
  rfl

theorem move (A : AType) (u : U) (i : Fin N) :
    (A + shift k u) i j₀ = (↑((A i j₀).val + (u i).val * W) : R) := by
  simp [shift]

theorem high_shift (A : AType) (u : U) :
    high k (A + shift k u) = high k A + u := by
  funext i
  simp only [high,move,ZMod.val_natCast,Pi.add_apply]
  have h (m : ℕ) : m % modulus k / W = m / W % 2^k := by
    rw [← Carry.factor,Nat.mod_mul_left_div_self]
  rw [h,Nat.add_mul_div_right _ _ (pos k),ZMod.natCast_mod,Nat.cast_add,ZMod.natCast_zmod_val]

theorem low_shift (A : AType) (u : U) :
    low k (A + shift k u) = low k A := by
  funext i
  simp only [low,move,ZMod.val_natCast]
  rw [Nat.mod_mod_of_dvd _ (show W ∣ modulus k by rw [← Carry.factor]; exact dvd_mul_left _ _),
    Nat.add_mul_mod_self_right]

theorem uniform (G : U → (Fin N → ℕ) → ℝ) :
    (𝔼 A, G (high k A) (low k A)) = 𝔼 A, 𝔼 u, G u (low k A) := by
  have he (u : U) : (𝔼 A, G (high k A) (low k A)) =
      𝔼 A, G (high k A + u) (low k A) := by
    symm
    refine Fintype.expect_equiv (Equiv.addRight (shift k u)) _ _ fun A ↦ ?_
    rw [Equiv.coe_addRight,high_shift,low_shift]
  calc
    _ = 𝔼 u, 𝔼 A, G (high k A + u) (low k A) := by
      simp only [← he,Finset.expect_const Finset.univ_nonempty]
    _ = _ := by
      rw [Finset.expect_comm]
      exact Finset.expect_congr rfl fun A _ ↦
        Fintype.expect_equiv (Equiv.addLeft (high k A)) _ _ fun u ↦ rfl

def value (s : Secret k) (u : U) : T := binaryEmbed s ⬝ᵥ u

theorem difference (s t : Secret k) (hne : s ≠ t) (F : T → ℝ) :
    (𝔼 u, F (value k s u - value k t u)) = 𝔼 z, F z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let v := fun b : T ↦ (Pi.single i (if s i then b else -b) : U)
  have hv (b : T) : value k s (v b) - value k t (v b) = b := by
    cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at hi
    all_goals simp [v,value,dotProduct,binaryEmbed,hs,ht,Pi.single_apply]
  let d := fun u ↦ value k s u - value k t u
  have hh (b : T) : (𝔼 u, F (d u + b)) = 𝔼 u, F (d u) := by
    refine Fintype.expect_equiv (Equiv.addRight (v b)) _ _ fun u ↦ ?_
    simp only [Equiv.coe_addRight,d,value,dotProduct_add]
    rw [add_sub_add_comm]
    exact congrArg (fun z ↦ F (d u + z)) (hv b).symm
  calc
    _ = 𝔼 b, 𝔼 u, F (d u + b) := by simp only [hh,Finset.expect_const Finset.univ_nonempty]; rfl
    _ = _ := by
      rw [Finset.expect_comm]
      have he (u : U) : (𝔼 b, F (d u + b)) = 𝔼 z, F z :=
        Fintype.expect_equiv (Equiv.addLeft (d u)) _ _ fun b ↦ rfl
      simp only [he,Finset.expect_const Finset.univ_nonempty]

theorem collision (s t : Secret k) (hne : s ≠ t) :
    (𝔼 A, if value k s (high k A) = value k t (high k A) then (1:ℝ) else 0) =
      (1/2:ℝ)^k := by
  rw [uniform k (fun u _ ↦ if value k s u = value k t u then (1:ℝ) else 0)]
  have h := difference k s t hne (fun z ↦ if z = 0 then (1:ℝ) else 0)
  simp only [sub_eq_zero] at h
  rw [Finset.expect_const Finset.univ_nonempty,h,Fintype.expect_eq_sum_div_card]
  simp [one_div]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Coefficients
