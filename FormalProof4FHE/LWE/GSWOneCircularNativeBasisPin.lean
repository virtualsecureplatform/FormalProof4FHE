import FormalProof4FHE.LWE.GSWOneCircularNativeLabelGame

/-! # Prescribing the projection of the encryption secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBasis
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open NativeSpan (mass applyRow matrix_kernel)
open NativeMeasure (adjust countAt parity applyBit law)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

/-! ## Uniform projections with one prescribed image -/

section

variable {q n d r : ℕ} [NeZero q]
local notation "V" => Fin d → ZMod q
local notation "S" => Fin n → ZMod q
local notation "T" => Matrix (Fin d) (Fin d) (ZMod q)
local notation "P" => Matrix (Fin n) (Fin d) (ZMod q)
local notation "H" => Matrix (Fin d) (Fin r) (ZMod q)
local notation "Fn" => Matrix (Fin n) (Fin r) (ZMod q) → (Fin r → ZMod q) → ℝ
open Triangle.FreeMask.Extract.Row (adjacent)
open NativeOffset (Apart part part_same part_nonneg perturbed independent collect split_independent)
open NativeLabel (Thin indicator thin_bound mark_nonneg)
open NativeOffset (shear back shear_act shear_back shear_stable)

/-- The correction can be supported on a single row of C. -/
def pin (s u : S) (z : V) (C : P) : P := C + vecMulVec u (z - s ᵥ* C)

omit [NeZero q] in
theorem pin_value (s u : S) (hu : s ⬝ᵥ u = 1) (z : V) (C : P) :
    s ᵥ* pin s u z C = z := by
  simp [pin,vecMul_add,vecMul_vecMulVec,hu]

omit [NeZero q] in
theorem pin_mul (s u : S) (z : V) (C : P) (L : T) :
    pin s u z C * L = pin s u (z ᵥ* L) (C * L) := by
  simp [pin,Matrix.add_mul,vecMulVec_mul,sub_vecMul,vecMul_vecMul]

/-- Mixing the samplers over a fresh image recovers the uniform law. -/
theorem unpin (s u : S) (f : P → ℝ) :
    (𝔼 z : V, 𝔼 C, f (pin s u z C)) = 𝔼 C, f C := by
  have hC (C : P) : (𝔼 z : V, f (pin s u z C)) = 𝔼 v, f (C + vecMulVec u v) :=
    Fintype.expect_equiv (Equiv.subRight (s ᵥ* C)) _ _ fun _ ↦ rfl
  have hv (v : V) : (𝔼 C : P, f (C + vecMulVec u v)) = 𝔼 C, f C :=
    Fintype.expect_equiv (Equiv.addRight (vecMulVec u v)) _ _ fun _ ↦ rfl
  rw [Finset.expect_comm]
  simp_rw [hC]
  rw [Finset.expect_comm]
  simp only [hv,Finset.expect_const Finset.univ_nonempty]

/-- Fixing the projected label and then forming the joint transcript. -/
noncomputable def readAt (s u : S) (F : Fn) (z v : V) :=
  𝔼 C : P, 𝔼 Y : H, F (pin s u z C * Y) (v ᵥ* Y)

theorem reindex (s u : S) (F : Fn) (z v : V) (L J : T) (hl : L * J = 1) :
    readAt s u F (z ᵥ* L) (v ᵥ* L) = readAt s u F z v := by
  have hj : J * L = 1 := mul_eq_one_comm.mp hl
  let e : Equiv.Perm (P) := {
    toFun := fun C ↦ C * L
    invFun := fun C ↦ C * J
    left_inv := fun _ ↦ by simp [Matrix.mul_assoc,hl]
    right_inv := fun _ ↦ by simp [Matrix.mul_assoc,hj] }
  let g : Equiv.Perm (H) := {
    toFun := fun Y ↦ J * Y
    invFun := fun Y ↦ L * Y
    left_inv := fun _ ↦ by simp [← Matrix.mul_assoc,hl]
    right_inv := fun _ ↦ by simp [← Matrix.mul_assoc,hj] }
  symm
  apply Fintype.expect_equiv e
  intro C
  apply Fintype.expect_equiv g
  intro Y
  simp only [e,g,Equiv.coe_fn_mk,← pin_mul,Matrix.mul_assoc,← Matrix.mul_assoc L,hl,
    Matrix.one_mul,vecMul_vecMul]

theorem average (s u : S) (hu : s ⬝ᵥ u = 1) (F : Fn) (f : (V) → V) :
    perturbed s F (fun _ z ↦ f z - z) = 𝔼 z, readAt s u F z (f z) := by
  unfold perturbed
  rw [← unpin s u]
  simp only [pin_value s u hu,add_sub_cancel,readAt]

theorem read_range (s u : S) (F : Fn) (hf : ∀ X y, F X y ∈ Set.Icc (0:ℝ) 1) (z v : V) :
    readAt s u F z v ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ (hf _ _).1,
    Finset.expect_le Finset.univ_nonempty fun _ _ ↦
      Finset.expect_le Finset.univ_nonempty fun _ _ ↦ (hf _ _).2⟩

end

/-! ## Fixing the projected response at a basis vector -/

section

variable {q n d r : ℕ} [NeZero q]
local notation "V" => Fin d → ZMod q
local notation "S" => Fin n → ZMod q
local notation "Fn" => Matrix (Fin n) (Fin r) (ZMod q) → (Fin r → ZMod q) → ℝ
open Triangle.FreeMask.Extract.Row (adjacent)
open NativeOffset (Apart part part_same part_nonneg perturbed independent collect split_independent)
local notation "I" => Fin d
open NativeLabel (Thin indicator thin_bound mark_nonneg)
open NativeOffset (shear back shear_act shear_back shear_stable)

def basis (i : I) : V := Pi.single i 1

def label (i : I) (real : Bool) (z : V) : V := if real then z else basis i

omit [NeZero q] in
theorem dot_basis (x : V) (i : I) : x ⬝ᵥ basis i = x i := by
  simp [basis,dotProduct_single]

omit [NeZero q] in
theorem basis_self (i : I) : (basis i : V) i = 1 := by simp [basis]

omit [NeZero q] in
theorem basis_other {i j : I} (h : j ≠ i) : (basis i : V) j = 0 := by simp [basis,h]

theorem pivot (s u : S) (F : Fn) (real : Bool) (i j : I) (h : j ≠ i)
    (z : V) (hz : IsUnit (z j)) :
    readAt s u F z (label i real z) = readAt s u F (basis j) (label i real (basis j)) := by
  let w : V := basis j
  have he : w ⬝ᵥ w = 1 := by rw [show w = basis j from rfl,dot_basis,basis_self]
  have hi : basis i ⬝ᵥ w = 0 := by rw [show w = basis j from rfl,dot_basis,basis_other h]
  have hv : IsUnit (z ⬝ᵥ w) := by rw [show w = basis j from rfl,dot_basis]; exact hz
  have hh := reindex s u F w (label i real w) _ _ (shear_back w w z he hv)
  cases real <;> simpa only [label,Bool.false_eq_true,ite_false,ite_true,shear_act w w z he,
    shear_stable w w z (basis i) hi] using hh

theorem normalized (s u : S) (F : Fn) (real : Bool) (i j : I) (h : j ≠ i)
    (z : V) (hz : ¬ Thin i z) :
    readAt s u F z (label i real z) = readAt s u F (basis j) (label i real (basis j)) := by
  unfold Thin at hz
  push Not at hz
  obtain ⟨l,hl,hz⟩ := hz
  rw [pivot s u F real i l hl z hz]
  by_cases he : l = j
  · subst l; rfl
  have ha : IsUnit ((basis l + basis j : V) l) := by
    rw [Pi.add_apply,basis_self,basis_other he,add_zero]; exact isUnit_one
  have hb : IsUnit ((basis l + basis j : V) j) := by
    rw [Pi.add_apply,basis_self,basis_other (Ne.symm he),zero_add]; exact isUnit_one
  exact (pivot s u F real i l hl _ ha).symm.trans (pivot s u F real i j h _ hb)

theorem normalize_le (hq : ∃ l, q = 2^l) (s u : S) (hu : s ⬝ᵥ u = 1)
    (F : Fn) (hf : ∀ X y, F X y ∈ Set.Icc (0:ℝ) 1)
    (real : Bool) (i j : I) (h : j ≠ i) :
    |perturbed s F (fun _ z ↦ label i real z - z) -
      readAt s u F (basis j) (label i real (basis j))| ≤ 2 * (1/2:ℝ)^d := by
  rw [average s u hu F (label i real),← Finset.expect_const (ι := V) Finset.univ_nonempty
    (readAt s u F (basis j) (label i real (basis j))),← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_ (thin_bound hq i))
  apply Finset.expect_le_expect
  intro z _
  by_cases hz : Thin i z
  · rw [indicator,ite_eq_left hz]
    have h₀ := read_range s u F hf z (label i real z)
    have h₁ := read_range s u F hf (basis j) (label i real (basis j))
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ h₁.1).trans h₀.2,(sub_le_self _ h₀.1).trans h₁.2⟩
  rw [normalized _ _ F real i j h z hz,sub_self,abs_zero]
  exact mark_nonneg _

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeBasis
