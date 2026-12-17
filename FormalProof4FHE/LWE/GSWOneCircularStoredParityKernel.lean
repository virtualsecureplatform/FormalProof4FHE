import FormalProof4FHE.LWE.GSWOneCircularStoredParityCoefficients
import FormalProof4FHE.LWE.GSWOneCircularStoredParityEquationGates

/-! # The uniform law on the kernel of a nonzero binary secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Kernel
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

open Coefficients (value high low shift high_shift)
open scoped Classical

def pack (a : T) : R := ↑a.val * (↑W : R)

theorem plus (a b : T) : pack k (a+b) = pack k a + pack k b := by
  unfold pack
  rw [ZMod.val_add,← Nat.cast_mul,Carry.embed,Nat.cast_mul,Nat.cast_add,add_mul]

theorem minus (a b : T) : pack k (a-b) = pack k a - pack k b := by
  rw [eq_sub_iff_add_eq,← plus,sub_add_cancel]

def code (s : Secret k) (A : AType) := value k s (Coefficients.high k A)

theorem encode (s : Secret k) (A : AType) : hint k s A = pack k (code k s A) := by
  rw [Coefficients.linear,Nat.cast_mul]
  rfl

def spike (i : Fin N) (b : R) : AType :=
  Matrix.of fun l j ↦ if j = j₀ then if l = i then b else 0 else 0

theorem spike_zero (i : Fin N) : spike k i 0 = 0 := by
  ext l j; simp [spike]

theorem spike_add (i : Fin N) (a b : R) :
    spike k i (a+b) = spike k i a + spike k i b := by
  ext l j
  by_cases h : j = j₀ <;> by_cases g : l = i <;> simp [spike,h,g]

theorem raised (i : Fin N) (b : T) :
    spike k i (pack k b) = Coefficients.shift k (Pi.single i b) := by
  ext l j
  by_cases h : j = j₀ <;> by_cases g : l = i <;> simp [spike,h,g,pack,Coefficients.shift]

theorem move (s : Secret k) {i : Fin N} (hi : s i = true) (A : AType) (b : T) :
    code k s (A + spike k i (pack k b)) = code k s A + b := by
  rw [raised,code,high_shift,value,dotProduct_add]
  have he : (binaryEmbed s ⬝ᵥ Pi.single i b : T) = b := by
    simp [dotProduct,binaryEmbed,Pi.single_apply,hi]
  rw [he]
  rfl

def remove (s : Secret k) (i : Fin N) (A : AType) :=
  A - spike k i (hint k s A)

theorem fixed (s : Secret k) {i : Fin N} (hi : s i = true) (A : AType) (b : T) :
    remove k s i (A + spike k i (pack k b)) = remove k s i A := by
  unfold remove
  rw [encode,move k s hi,plus,spike_add,encode]
  abel

theorem zero (s : Secret k) {i : Fin N} (hi : s i = true) (A : AType) :
    code k s (remove k s i A) = 0 := by
  have h := move k s hi (remove k s i A) (code k s A)
  rw [← encode,remove,sub_add_cancel] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

theorem restore (s : Secret k) {i : Fin N} (hi : s i = true)
    (F : AType → T → ℝ) :
    (𝔼 A, F A (code k s A)) =
      𝔼 b, 𝔼 A, F (remove k s i A + spike k i (pack k b)) b := by
  have he (b : T) : (𝔼 A, F A (code k s A)) =
      𝔼 A, F (A + spike k i (pack k b)) (code k s A + b) := by
    symm
    refine Fintype.expect_equiv (Equiv.addRight (spike k i (pack k b))) _ _ fun A ↦ ?_
    rw [Equiv.coe_addRight,move k s hi]
  calc
    _ = 𝔼 b, 𝔼 A, F (A + spike k i (pack k b)) (code k s A + b) := by
      simp only [← he,Finset.expect_const Finset.univ_nonempty]
    _ = _ := by
      rw [Finset.expect_comm]
      conv_rhs => rw [Finset.expect_comm]
      refine Finset.expect_congr rfl fun A _ ↦ ?_
      refine Fintype.expect_equiv (Equiv.addLeft (code k s A)) _ _ fun b ↦ ?_
      rw [Equiv.coe_addLeft,plus,spike_add,← encode,remove,← add_assoc,sub_add_cancel]

theorem uniform (s : Secret k) {i : Fin N} (hi : s i = true)
    (F : AType → ℝ) :
    (𝔼 A, if code k s A = 0 then F A else 0) =
      (𝔼 A, F (remove k s i A)) / (2:ℝ)^k := by
  rw [restore k s hi (fun A b ↦ if b = 0 then F A else 0),Fintype.expect_eq_sum_div_card]
  rw [Finset.sum_eq_single 0]
  · simp [pack,spike_zero]
  · intro b _ hb
    simp [hb]
  · simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Kernel
