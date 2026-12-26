import FormalProof4FHE.LWE.GSWOneCircularNativeOrbitDraw

/-! # A matrix change preserving the label and the compressed masks -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeOffset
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

/-! ## Changing a projection while preserving its true label -/

section

variable {q n d r : ℕ} [NeZero q]
local notation "V" => Fin d → ZMod q
local notation "S" => Fin n → ZMod q
local notation "T" => Matrix (Fin d) (Fin d) (ZMod q)
local notation "P" => Matrix (Fin n) (Fin d) (ZMod q)
local notation "H" => Matrix (Fin d) (Fin r) (ZMod q)
local notation "Mask" => Matrix (Fin n) (Fin r) (ZMod q)
local notation "Fn" => Matrix (Fin n) (Fin r) (ZMod q) → (Fin r → ZMod q) → ℝ
open Triangle.FreeMask.Extract.Row (adjacent)

def Apart (z a : V) := ∃ u : V, z ⬝ᵥ u = 0 ∧ a ⬝ᵥ u = 1

def shear (a u v : V) : T := 1 + vecMulVec u (v - a)

def back (a u v : V) : T := 1 - (v ⬝ᵥ u)⁻¹ • vecMulVec u (v - a)

omit [NeZero q] in
theorem shear_act (a u v : V) (ha : a ⬝ᵥ u = 1) : a ᵥ* shear a u v = v := by
  simp [shear,vecMul_add,vecMul_vecMulVec,ha]

omit [NeZero q] in
theorem shear_stable (a u v z : V) (hz : z ⬝ᵥ u = 0) : z ᵥ* shear a u v = z := by
  simp [shear,vecMul_add,vecMul_vecMulVec,hz]

omit [NeZero q] in
theorem shear_back (a u v : V) (ha : a ⬝ᵥ u = 1) (hv : IsUnit (v ⬝ᵥ u)) :
    shear a u v * back a u v = 1 := by
  let A := vecMulVec u (v - a)
  have he : A * A = (v ⬝ᵥ u - 1) • A := by
    simp [A,vecMulVec_mul_vecMulVec,sub_dotProduct,ha]
  change (1 + A) * (1 - (v ⬝ᵥ u)⁻¹ • A) = 1
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,Matrix.one_mul,he,
    sub_smul,one_smul,add_sub_cancel,smul_smul,ZMod.inv_mul_of_unit _ hv,one_smul]
  abel

omit [NeZero q] in
theorem shear_preserves (a u v z : V) (hz : z ⬝ᵥ u = 0) (ha : a ⬝ᵥ u = 1)
    (hv : IsUnit (v ⬝ᵥ u)) : z ᵥ* back a u v = z := by
  calc
    _ = z ᵥ* shear a u v ᵥ* back a u v := by rw [shear_stable a u v z hz]
    _ = _ := by rw [vecMul_vecMul,shear_back a u v ha hv,vecMul_one]

noncomputable def part (s : S) (F : Fn) (X : Mask) (z a : V) :=
  𝔼 C : P, 𝔼 Y : H, if C * Y = X ∧ s ᵥ* C = z then F X ((z + a) ᵥ* Y) else 0

theorem part_nonneg (s : S) (F : Fn) (hp : ∀ X y, 0 ≤ F X y) (X : Mask) (z a : V) :
    0 ≤ part s F X z a := by
  refine Finset.expect_nonneg fun C _ ↦ Finset.expect_nonneg fun Y _ ↦ ?_
  split
  · apply hp
  exact le_rfl

theorem part_same (s : S) (F : Fn) (X : Mask) (z a u v : V)
    (hz : z ⬝ᵥ u = 0) (ha : a ⬝ᵥ u = 1) (hv : IsUnit (v ⬝ᵥ u)) :
    part s F X z v = part s F X z a := by
  let L := shear a u v
  let J := back a u v
  have hl : L * J = 1 := shear_back a u v ha hv
  have hj : J * L = 1 := mul_eq_one_comm.mp hl
  let e : Equiv.Perm (P) := {
    toFun := fun C ↦ C * J
    invFun := fun C ↦ C * L
    left_inv := fun _ ↦ by simp [Matrix.mul_assoc,hj]
    right_inv := fun _ ↦ by simp [Matrix.mul_assoc,hl] }
  let g : Equiv.Perm (H) := {
    toFun := fun Y ↦ L * Y
    invFun := fun Y ↦ J * Y
    left_inv := fun _ ↦ by simp [← Matrix.mul_assoc,hj]
    right_inv := fun _ ↦ by simp [← Matrix.mul_assoc,hl] }
  have h₀ : z ᵥ* L = z := shear_stable a u v z hz
  have h₁ : z ᵥ* J = z := shear_preserves a u v z hz ha hv
  have h₂ : (z+a) ᵥ* L = z+v := by rw [add_vecMul,h₀,shear_act a u v ha]
  unfold part
  apply Fintype.expect_equiv e
  intro C
  apply Fintype.expect_equiv g
  intro Y
  have hC : s ᵥ* (C * J) = z ↔ s ᵥ* C = z := by
    rw [← vecMul_vecMul]
    constructor
    · intro hc
      have hh := congrArg (fun x ↦ x ᵥ* L) hc
      simpa only [vecMul_vecMul,hj,vecMul_one,h₀,Matrix.mul_assoc,Matrix.mul_one] using hh
    · intro hc
      rw [hc,h₁]
  simp only [e,g,Equiv.coe_fn_mk,Matrix.mul_assoc,← Matrix.mul_assoc J,hj,Matrix.one_mul,
    hC,← vecMul_vecMul (z+a) L,h₂]

theorem part_bound (hq : ∃ l, q = 2^l) (s : S) (F : Fn) (hp : ∀ X y, 0 ≤ F X y)
    (X : Mask) (z a : V) (h : Apart z a) :
    part s F X z a ≤ 2 * 𝔼 v, part s F X z v := by
  obtain ⟨u,hz,ha⟩ := h
  have he : (𝔼 v, part s F X z (v+a)) = 𝔼 v, part s F X z v :=
    Fintype.expect_equiv (Equiv.addRight a) _ _ fun _ ↦ rfl
  rw [two_mul]
  conv_rhs => rhs; rw [← he]
  rw [← Finset.expect_add_distrib]
  refine Finset.le_expect Finset.univ_nonempty fun v _ ↦ ?_
  rcases adjacent (v ⬝ᵥ u) hq with hv|hv
  · rw [part_same s F X z a u v hz ha hv]
    exact le_add_of_nonneg_right (part_nonneg _ _ hp _ _ _)
  have hh : IsUnit ((v+a) ⬝ᵥ u) := by rw [add_dotProduct,ha]; exact hv
  rw [part_same s F X z a u (v+a) hz ha hh]
  exact le_add_of_nonneg_left (part_nonneg _ _ hp _ _ _)

end

/-! ## Averaging inside each fiber of the true projection -/

section

variable {q n d r : ℕ} [NeZero q]
local notation "V" => Fin d → ZMod q
local notation "S" => Fin n → ZMod q
local notation "P" => Matrix (Fin n) (Fin d) (ZMod q)
local notation "H" => Matrix (Fin d) (Fin r) (ZMod q)
local notation "Mask" => Matrix (Fin n) (Fin r) (ZMod q)
local notation "Fn" => Matrix (Fin n) (Fin r) (ZMod q) → (Fin r → ZMod q) → ℝ
local notation "MapZ" => Matrix (Fin n) (Fin r) (ZMod q) → (Fin d → ZMod q) → Fin d → ZMod q
open Triangle.FreeMask.Extract.Row (adjacent)

noncomputable def perturbed (s : S) (F : Fn) (L : MapZ) :=
  𝔼 C : P, 𝔼 Y : H, F (C*Y) ((s ᵥ* C + L (C*Y) (s ᵥ* C)) ᵥ* Y)

noncomputable def independent (F : Fn) :=
  𝔼 C : P, 𝔼 Y : H, 𝔼 v : V, F (C*Y) (v ᵥ* Y)

theorem collect (s : S) (F : Fn) (L : MapZ) :
    (∑ X, ∑ z, part s F X z (L X z)) = perturbed s F L := by
  simp only [part,← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun C _ ↦ Finset.expect_congr rfl fun Y _ ↦ ?_
  simp [ite_and]

theorem split_independent (s : S) (F : Fn) :
    (∑ X, ∑ z, 𝔼 v : V, part s F X z v) = independent (d := d) F := by
  have hh (v : V) := collect s F (fun _ _ ↦ v)
  simp only [← Finset.expect_sum_comm,hh]
  unfold perturbed independent
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro C _
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro Y _
  exact Fintype.expect_equiv (Equiv.addLeft (s ᵥ* C)) _ _ fun _ ↦ rfl

theorem apart_bound (hq : ∃ l, q = 2^l) (s : S) (F : Fn) (hp : ∀ X y, 0 ≤ F X y)
    (L : MapZ) (h : ∀ X z, (∃ C : P, s ᵥ* C = z) → Apart z (L X z)) :
    perturbed s F L ≤ 2 * independent (d := d) F := by
  rw [← collect,← split_independent (d := d) s F]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hz : ∃ C : P, s ᵥ* C = z
  · exact part_bound hq s F hp X z _ (h X z hz)
  push Not at hz
  simp [part,hz]

theorem constant_bound (hq : ∃ l, q = 2^l) (s : S) (F : Fn) (hp : ∀ X y, 0 ≤ F X y)
    (a : V) (ha : ∃ u, a ⬝ᵥ u = 1) :
    perturbed s F (fun _ _ ↦ a) ≤ 2 * independent (d := d) F := by
  let G : Fn := fun X y ↦ F X (s ᵥ* X + y)
  have he : independent (d := d) G = independent (d := d) F := by
    refine Finset.expect_congr rfl fun C _ ↦ Finset.expect_congr rfl fun Y _ ↦ ?_
    apply Fintype.expect_equiv (Equiv.addLeft (s ᵥ* C))
    intro v
    simp only [G,Equiv.coe_addLeft,add_vecMul,vecMul_vecMul]
  have ht : perturbed s F (fun _ _ ↦ a) =
      perturbed (0 : S) G (fun _ _ ↦ a) := by
    simp only [perturbed,G,zero_vecMul,zero_add,add_vecMul,vecMul_vecMul]
  rw [ht,← he]
  apply apart_bound hq _ _ (fun _ _ ↦ hp _ _)
  rintro X z ⟨C,rfl⟩
  obtain ⟨u,hu⟩ := ha
  exact ⟨u,by simp,hu⟩

/-- On a fixed true label and matrix product, the offset may be
chosen arbitrarily subject to the displayed linear condition.
A separate finite menu of primitive offsets is always allowed. -/
def Admissible (L : MapZ) (l : ℕ) :=
  ∃ U : Finset (V), U.card ≤ l ∧ (∀ a ∈ U, ∃ u, a ⬝ᵥ u = 1) ∧
    ∀ X z, Apart z (L X z) ∨ L X z ∈ U

theorem bounded (hq : ∃ j, q = 2^j) (s : S) (F : Fn) (hp : ∀ X y, 0 ≤ F X y)
    (L : MapZ) {l : ℕ} (hl : Admissible L l) :
    perturbed s F L ≤ (2 + 2*(l:ℝ)) * independent (d := d) F := by
  obtain ⟨U,hU,hu,h⟩ := hl
  have hi : 0 ≤ independent (d := d) F := Finset.expect_nonneg fun C _ ↦
    Finset.expect_nonneg fun Y _ ↦ Finset.expect_nonneg fun v _ ↦ hp _ _
  have hh (X : Mask) (z : V) : part s F X z (L X z) ≤
      2 * (𝔼 v, part s F X z v) + ∑ a ∈ U, part s F X z a := by
    rcases h X z with ha|ha
    · exact (part_bound hq s F hp X z _ ha).trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun a _ ↦ part_nonneg _ _ hp _ _ _))
    exact (Finset.single_le_sum (f := fun a ↦ part s F X z a)
      (fun a _ ↦ part_nonneg _ _ hp _ _ _) ha).trans (le_add_of_nonneg_left
        (mul_nonneg (by norm_num) (Finset.expect_nonneg fun v _ ↦ part_nonneg _ _ hp _ _ _)))
  have he : (∑ X, ∑ z, ∑ a ∈ U, part s F X z a) =
      ∑ a ∈ U, perturbed s F (fun _ _ ↦ a) := by
    have hc (a : V) := (collect s F (fun _ _ ↦ a)).symm
    simp_rw [hc]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro X _
    rw [Finset.sum_comm]
  rw [← collect]
  refine (Finset.sum_le_sum fun X _ ↦ Finset.sum_le_sum fun z _ ↦ hh X z).trans ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,split_independent,he]
  rw [add_mul]
  apply add_le_add le_rfl
  refine (Finset.sum_le_sum fun a ha ↦ constant_bound hq s F hp a (hu a ha)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,mul_comm (U.card:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hU) (by norm_num)) hi

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeOffset
