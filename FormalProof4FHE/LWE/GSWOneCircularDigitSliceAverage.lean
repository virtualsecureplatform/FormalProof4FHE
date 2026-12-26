import FormalProof4FHE.LWE.GSWOneCircularIntervalBitsSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeDiagonalProtocol

/-! # Dyadic averages and translations of a mask column -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitSlice
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open GSWQuadraticPreimageGSW
open NativeParity (offset offset_run)
open NativeHints (address response)
open NativeInterior (outside)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open IntervalBits (frame mass translate out)
open NativeDiagonal (parseval)
open NativeMeasure (countAt parity)

/-! ## A dyadic average and its signed difference -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "q" => modulus k
local notation "R" => ZMod (modulus k)

noncomputable def avg (j : ℕ) (G : R → ℝ) (z : R) :=
  𝔼 u : R, G (z + 2^j*u)

noncomputable def layer (j : ℕ) (G : R → ℝ) (z : R) :=
  avg k (j+1) G z - avg k j G z

theorem last (G : R → ℝ) (z : R) : avg k W G z = G z := by
  have hh : (2:R)^W = 0 := by
    rw [show (2:R) = ↑(2:ℕ) by simp,← Nat.cast_pow,
      show 2^W = q by unfold modulus; rfl,ZMod.natCast_self]
  simp [avg,hh]

theorem periodic (j : ℕ) (G : R → ℝ) (z a : R) :
    avg k j G (z + 2^j*a) = avg k j G z := by
  unfold avg
  refine Fintype.expect_equiv (Equiv.addLeft a) _ _ fun u ↦ ?_
  simp only [Equiv.coe_addLeft,mul_add,add_assoc]

theorem twice (j : ℕ) (G : R → ℝ) (z a : R) :
    avg k j (avg k (j+1) G) (z + 2^j*a) = avg k j G z := by
  rw [periodic]
  unfold avg
  rw [Finset.expect_comm]
  refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
  intro u _
  refine Fintype.expect_equiv (Equiv.addRight (2*u)) _ _ fun v ↦ ?_
  simp only [Equiv.coe_addRight,pow_succ,mul_add,mul_assoc,add_assoc]

theorem two_parts (j : ℕ) (G : R → ℝ) (z : R) :
    avg k (j+1) G z + avg k (j+1) G (z + 2^j) = 2 * avg k j G z := by
  let H := fun u ↦ avg k (j+1) G u + avg k (j+1) G (u + 2^j)
  have hp (u : R) : H (u + 2^j) = H u := by
    unfold H
    rw [show u + 2^j + 2^j = u + 2^(j+1)*1 by ring,periodic,add_comm]
  have hn (n : ℕ) : H (z+2^j*(n:R)) = H z := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,mul_add,mul_one,← add_assoc,hp,ih]
  have hu : avg k j H z = H z := by
    unfold avg
    refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
    intro u _
    simpa using hn u.val
  change H z = _
  rw [← hu,two_mul]
  change (𝔼 u : R, (avg k (j+1) G (z+2^j*u) + avg k (j+1) G (z+2^j*u+2^j))) = _
  rw [Finset.expect_add_distrib]
  have he (a : R) := twice k j G z a
  apply congrArg₂ (· + ·)
  · simpa only [avg,mul_zero,add_zero] using he 0
  · refine Eq.trans ?_ (he 1)
    refine Finset.expect_congr rfl fun u _ ↦ ?_
    rw [mul_one,add_right_comm]

theorem anti (j : ℕ) (G : R → ℝ) (z : R) :
    layer k j G (z + 2^j) = -layer k j G z := by
  have he := periodic k j G z 1
  rw [mul_one] at he
  unfold layer
  rw [he]
  linarith [two_parts k j G z]

theorem anti_nat (j : ℕ) (G : R → ℝ) (z : R) (n : ℕ) :
    layer k j G (z-2^j*n) = (-1:ℝ)^n * layer k j G z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := anti k j G (z-2^j*(↑n+1))
    rw [show z-2^j*(↑n+1)+2^j = z-2^j*n by ring,ih] at he
    rw [Nat.cast_succ,pow_succ]
    linarith

end

/-! ## Adding a random upper part of one mask column -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Raw" => HelperEntropy.Observation k
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "V" => Fin (dimension k) → ZMod (modulus k)

def addAt (c : Col) (a : V) (z : R) : Raw :=
  ((fun i ↦ Pi.single c (a i)), Pi.single c z)

theorem addAt_offset (s : Ks) (c : Col) (a : V) (z : R) :
    offset s (addAt k c a z) = Pi.single c (z - binaryEmbed s ⬝ᵥ a) := by
  ext b
  by_cases hb : b = c
  · subst b
    simp only [offset,addAt,Pi.sub_apply,vecMul,Pi.single_eq_same]
  · simp [offset,addAt,Pi.sub_apply,vecMul,Pi.single_eq_of_ne hb,dotProduct]

def draw (j : ℕ) (x : Ks) (u : V) : V :=
  (2:R)^j • (binaryEmbed x : V) + (2:R)^(j+1) • u

theorem picked (s x : Ks) : (binaryEmbed s ⬝ᵥ binaryEmbed x : R) = ↑(countAt x s) := by
  rw [countAt,Nat.cast_sum,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  cases hx : x i <;> cases hs : s i <;> simp [binaryEmbed,hx,hs]

theorem drawn (j : ℕ) (s x : Ks) (u : V) :
    binaryEmbed s ⬝ᵥ draw k j x u =
      (2:R)^j * ↑(countAt x s) + (2:R)^(j+1)*(binaryEmbed s ⬝ᵥ u) := by
  rw [draw,dotProduct_add,dotProduct_smul,dotProduct_smul,picked,smul_eq_mul,smul_eq_mul]

noncomputable def line (F : Fun) (s : Ks) (v : Body) (c : Col) (z : R) :=
  mass k F s (v + Pi.single c z)

theorem move (F : Fun) (s : Ks) (v : Body) (c : Col) (a : V) (z : R) :
    (𝔼 A, F (frame k s v A + addAt k c a z)) =
      line k F s v c (z - binaryEmbed s ⬝ᵥ a) := by
  rw [← translate,addAt_offset,line]

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitSlice
