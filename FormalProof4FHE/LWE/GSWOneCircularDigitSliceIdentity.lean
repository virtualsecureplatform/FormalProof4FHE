import FormalProof4FHE.LWE.GSWOneCircularDigitSliceAverage

/-! # Exact Walsh coefficients and telescoping changes of phase -/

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

/-! ## The exact parity coefficient of a response digit -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Raw" => HelperEntropy.Observation k
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "V" => Fin (dimension k) → ZMod (modulus k)

/-- The signed difference of two nested averages. The mask digits above j
and the response digits above the cut are uniformly resampled. -/
noncomputable def slice (F : Fun) (c : Col) (j : ℕ) (X : Raw) (x : Ks) :=
  𝔼 u : V, layer k j (fun z ↦ F (X + addAt k c (draw k j x u) z)) 0

noncomputable def weight (F : Fun) (s : Ks) (c : Col) (j : ℕ) (X : Raw) :=
  NativeDiagonal.probe s (slice k F c j X)

theorem move_avg (F : Fun) (s : Ks) (v : Body) (c : Col) (a : V) (j : ℕ) :
    (𝔼 A, avg k j (fun z ↦ F (frame k s v A + addAt k c a z)) 0) =
      avg k j (line k F s v c) (-(binaryEmbed s ⬝ᵥ a)) := by
  unfold avg
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun u _ ↦ ?_
  rw [move,zero_add,sub_eq_neg_add]

theorem move_layer (F : Fun) (s : Ks) (v : Body) (c : Col) (a : V) (j : ℕ) :
    (𝔼 A, layer k j (fun z ↦ F (frame k s v A + addAt k c a z)) 0) =
      layer k j (line k F s v c) (-(binaryEmbed s ⬝ᵥ a)) := by
  simp only [layer,Finset.expect_sub_distrib,move_avg]

theorem discard (G : R → ℝ) (j : ℕ) (z a : R) :
    layer k j G (z + 2^(j+1)*a) = layer k j G z := by
  unfold layer
  rw [periodic,pow_succ,mul_assoc,periodic]

theorem move_slice (F : Fun) (s : Ks) (v : Body) (c : Col) (j : ℕ) (x : Ks) :
    (𝔼 A, slice k F c j (frame k s v A) x) =
      (-1:ℝ)^countAt x s * layer k j (line k F s v c) 0 := by
  unfold slice
  rw [Finset.expect_comm]
  refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
  intro u _
  rw [move_layer,drawn,neg_add,← mul_neg ((2:R)^(j+1)),discard,← zero_sub,anti_nat]

theorem wave (s x : Ks) : (Parity.walsh s x : ℝ) = (-1:ℝ)^countAt x s := by
  simp only [Parity.walsh,Int.cast_prod,countAt,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  cases s i <;> cases x i <;> simp [Parity.bitSign]

theorem identity (F : Fun) (s : Ks) (v : Body) (c : Col) (j : ℕ) :
    (𝔼 A, weight k F s c j (frame k s v A)) =
      layer k j (line k F s v c) 0 := by
  unfold weight NativeDiagonal.probe
  rw [Finset.expect_comm]
  refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
  intro x _
  rw [← Finset.mul_expect,move_slice,wave,← mul_assoc,← sq,← pow_mul,Nat.mul_comm (countAt x s) 2,pow_mul]
  norm_num

end

/-! ## Telescoping over digits at unit cost -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ

noncomputable def coefficient (F : Fun) (s : Ks) (c : Col) (j : ℕ) (v : Body) :=
  𝔼 A, weight k F s c j (frame k s v A)

theorem line_at (F : Fun) (s : Ks) (v : Body) (c : Col) (z : R) (j : ℕ) :
    coefficient k F s c j (v + Pi.single c z) =
      layer k j (line k F s v c) z := by
  rw [coefficient,identity]
  simp only [line,layer,avg,zero_add,Pi.single_add,add_assoc]

theorem telescope (G : R → ℝ) (z : R) {d : ℕ} (hd : d ≤ W) :
    G z - avg k d G z = ∑ j ∈ Finset.Ico d W, layer k j G z := by
  unfold layer
  rw [Finset.sum_Ico_sub (fun j ↦ avg k j G z) hd,last]

/-- All other columns can be held at arbitrary phases. The bound needs only
the digits at and above d, where the shift is a multiple of 2^d. -/
theorem column (F : Fun) (s : Ks) (v : Body) (c : Col) (a : R)
    {d : ℕ} (hd : d ≤ W) (ε : ℕ → ℝ)
    (he : ∀ j ∈ Finset.Ico d W, ∀ v, |coefficient k F s c j v| ≤ ε j) :
    |mass k F s (v + Pi.single c (2^d*a)) - mass k F s v| ≤
      2 * ∑ j ∈ Finset.Ico d W, ε j := by
  let G := line k F s v c
  have hu (z : R) : |G z - avg k d G z| ≤ ∑ j ∈ Finset.Ico d W, ε j := by
    rw [telescope k G z hd]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [show G = line k F s v c by rfl,← line_at]
    exact he j hj _
  have hp := periodic k d G 0 a
  rw [zero_add] at hp
  have hz := hu (2^d*a)
  rw [hp] at hz
  have h0 : mass k F s v = G 0 := by simp [G,line]
  rw [h0,two_mul]
  exact (abs_sub_le _ (avg k d G 0) _).trans
    (add_le_add hz (by rw [abs_sub_comm]; exact hu 0))

theorem uniform_column (F : Fun) (s : Ks) (v : Body) (c : Col) (a : R)
    {d : ℕ} (hd : d ≤ W) {δ : ℝ}
    (he : ∀ j ∈ Finset.Ico d W, ∀ v, |coefficient k F s c j v| ≤ δ) :
    |mass k F s (v + Pi.single c (2^d*a)) - mass k F s v| ≤
      2 * ((W-d:ℕ):ℝ) * δ := by
  simpa only [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,mul_assoc] using
    column k F s v c a hd (fun _ ↦ δ) he

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitSlice
