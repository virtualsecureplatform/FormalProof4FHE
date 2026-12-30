module
public import FormalProof4FHE.HasteBoots.HayateDesignLoss

@[expose] public section
/-! The coefficients of the reduced Wronskian are linear forms in the maximal minors. They commute with reduction to any residue field. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {K r : ℕ}
variable {F : Type} [Field F]

abbrev Slot (K r : ℕ) := Fin (r*(K-r)+1)

def coordinate (g : R) (v : Fin r → Fin K → R) (n : Slot K r) : R :=
  ∑ p : Fin r → Fin K, if n.val = weight p - baseDegree r then
    (∏ j, (g^(p j).val)^j.val) * minor v p else 0

theorem map_minor (f : R →+* S) (v : Fin r → Fin K → R) (p : Fin r → Fin K) :
    f (minor v p) = minor (fun i j => f (v i j)) p := by
  rw [minor,RingHom.map_det]
  rfl

theorem map_coordinate (f : R →+* S) (g : R) (v : Fin r → Fin K → R) (n : Slot K r) :
    f (coordinate g v n) = coordinate (f g) (fun i j => f (v i j)) n := by
  simp only [coordinate,map_sum,apply_ite f,map_mul,map_prod,map_pow,map_minor,map_zero]

theorem coord_eq (g : F) (v : Fin r → Fin K → F) (n : Slot K r) :
    coordinate g v n = (reduced g v).coeff n.val := by
  simp only [reduced,finsetSum_coeff,coeff_C_mul_X_pow,coordinate]

theorem has_coordinate {g : F} (inj : Function.Injective (fun d : Fin K => g ^ d.val))
    {v : Fin r → Fin K → F} {p : Fin r → Fin K} (hp : minor v p ≠ 0) :
    ∃ n, coordinate g v n ≠ 0 := by
  have h : reduced g v ≠ 0 := fun z =>
    wronskian_ne_zero inj hp (by rw [remove_power,z,zero_mul])
  refine ⟨⟨_,Nat.lt_succ_of_le (reduced_degree g v)⟩,?_⟩
  rw [coord_eq]
  exact leadingCoeff_ne_zero.mpr h

theorem factor_coordinate (g : R) (v w : Fin r → Fin K → R) (c : R)
    (h : ∀ p, minor v p = c * minor w p) (n : Slot K r) :
    coordinate g v n = c * coordinate g w n := by
  unfold coordinate
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  split
  · rw [h,mul_left_comm]
  · rw [mul_zero]

def pivotMatrix (v : Fin r → Fin K → R) (p : Fin r → Fin K) :=
  Matrix.of fun i j => v i (p j)

def rowTransform (B : Matrix (Fin r) (Fin r) R) (v : Fin r → Fin K → R) :=
  fun i j => (B * Matrix.of v) i j

theorem transform_minor (B : Matrix (Fin r) (Fin r) R) (v : Fin r → Fin K → R)
    (p : Fin r → Fin K) : minor (rowTransform B v) p = B.det * minor v p := by
  exact Matrix.det_mul B (pivotMatrix v p)

def normalizeRows (v : Fin r → Fin K → F) (p : Fin r → Fin K) :=
  rowTransform (pivotMatrix v p)⁻¹ v

theorem normalized_minor (v : Fin r → Fin K → F) (p q : Fin r → Fin K) :
    minor (normalizeRows v p) q = (minor v p)⁻¹ * minor v q := by
  rw [normalizeRows,transform_minor,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  rfl

theorem normalized_entry {v : Fin r → Fin K → F} {p : Fin r → Fin K}
    (hp : minor v p ≠ 0) (i : Fin r) (j : Fin K) :
    normalizeRows v p i j * minor v p = minor v (Function.update p i j) := by
  let A := pivotMatrix v p
  let b := fun l => v l j
  have h := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer A b hp.isUnit) i
  have e : A.updateCol i b = pivotMatrix v (Function.update p i j) := by
    apply Matrix.ext
    intro x y
    by_cases hy : y = i <;> simp [pivotMatrix,A,b,hy]
  rw [Matrix.cramer_apply,e,Pi.smul_apply,smul_eq_mul,mul_comm] at h
  exact h

end
end FormalProof4FHE.HasteBoots.HayateDesign
