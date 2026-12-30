module
public import FormalProof4FHE.HasteBoots.HayateDesignWronskian

@[expose] public section
/-! Two determinant expansions for the multiplicative folded Wronskian. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {K N r : ℕ}


def weight (p : Fin r → Fin K) : ℕ := ∑ i, (p i).val

def minor {R : Type} [CommRing R] (v : Fin r → Fin K → R) (p : Fin r → Fin K) :=
  (Matrix.of fun i j => v i (p j)).det

theorem expand_rows (c : Fin r → Fin K → F) (u : Fin K → Fin r → F) :
    (Matrix.of fun i j => ∑ d, C (c i d * u d j) * X^d.val).det =
      ∑ p : Fin r → Fin K, C ((∏ i, c i (p i)) *
        (Matrix.of fun i j => u (p i) j).det) * X^weight p := by
  let D := (Matrix.detRowAlternating (n := Fin r) (R := F[X])).toMultilinearMap
  let l := fun i d => C (c i d) * X^d.val
  let t := fun d j => C (u d j)
  have eq : (Matrix.of fun i j => ∑ d, C (c i d * u d j) * X^d.val) =
      Matrix.of (fun i => ∑ d, l i d • t d) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,l,t,map_mul]
    exact sum_congr rfl fun d _ => by ac_rfl
  rw [eq]
  change D (fun i => ∑ d, l i d • t d) = _
  rw [MultilinearMap.map_sum (α := fun _ => Fin K) D (fun i d => l i d • t d)]
  apply sum_congr rfl
  intro p _
  rw [MultilinearMap.map_smul_univ D (fun i => l i (p i)) (fun i => t (p i))]
  simp only [l, RingHom.id_apply, smul_eq_mul,prod_mul_distrib,← map_prod,
    prod_pow_eq_pow_sum,weight,map_mul]
  rw [RingHom.map_det]
  change _ * _ * (C.mapMatrix (Matrix.of fun i j => u (p i) j)).det = _
  rw [map_prod]
  ac_rfl

theorem by_rows (g : F) (v : Fin r → Fin K → F) :
    wronskian g v = ∑ p : Fin r → Fin K, C ((∏ i, v i (p i)) *
      (Matrix.vandermonde (fun i => g ^ (p i).val)).det) * X^weight p := by
  exact expand_rows v (fun d j => (g ^ d.val)^j.val)

theorem by_minors (g : F) (v : Fin r → Fin K → F) :
    wronskian g v = ∑ p : Fin r → Fin K, C ((∏ j, (g^(p j).val)^j.val) *
      minor v p) * X^weight p := by
  unfold wronskian
  rw [← Matrix.det_transpose]
  have e : (columns (shifted g) v).transpose =
      Matrix.of fun j i => ∑ d, C ((g ^ d.val)^j.val * v i d) * X^d.val := by
    apply Matrix.ext
    intro i j
    simp [columns,shifted,mul_comm]
  rw [e,expand_rows (fun j d => (g ^ d.val)^j.val) (fun d i => v i d)]
  refine sum_congr rfl fun p _ => ?_
  unfold minor
  rw [← Matrix.det_transpose (Matrix.of fun i j => v i (p j))]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateDesign
