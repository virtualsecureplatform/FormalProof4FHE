module
public import FormalProof4FHE.HasteBoots.HayateDesignChart
public import FormalProof4FHE.HasteBoots.HayateDesignAlgebraicDegree

@[expose] public section
/-! Homogeneous specialization of the integral degree bound to linear combinations of maximal minors. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module MvPolynomial
open scoped Classical
noncomputable section

variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {K r : ℕ}

def combination (f : F →+* R) (c : (Fin r → Fin K) → F) (v : Fin r → Fin K → R) :=
  ∑ p, f (c p) * minor v p

theorem map_combination (f : F →+* R) (c : (Fin r → Fin K) → F) (v : Fin r → Fin K → R)
    (φ : R →+* S) : φ (combination f c v) =
      combination (φ.comp f) c (fun i j => φ (v i j)) := by
  simp only [combination,map_sum,map_mul,map_minor,RingHom.comp_apply]

abbrev ChartRing (K r : ℕ) (F : Type) [Field F] := MvPolynomial (Parameters K r) F

theorem homogeneous_minor (e : Split K r) (p : Fin r → Fin K) :
    (minor (chart e (X : _ → ChartRing K r F)) p).IsHomogeneous r := by
  rw [minor,Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  let v := chart e (X : _ → ChartRing K r F)
  have hom (i j) : (v i j).IsHomogeneous 1 := by
    unfold v chart
    split
    · split
      · exact isHomogeneous_X _ _
      · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_X _ _
  have prod := IsHomogeneous.prod univ (fun i => v (σ i) (p i)) (fun _ => 1)
    (fun i _ => hom _ _)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at prod
  change (↑(Equiv.Perm.sign σ) * ∏ i, v (σ i) (p i)).IsHomogeneous r
  convert prod.C_mul (↑(Equiv.Perm.sign σ) : ℤ) using 2
  simp

theorem homogeneous_coordinate (g : F) (e : Split K r) (n : Slot K r) :
    (forms g e n).IsHomogeneous r := by
  apply IsHomogeneous.sum
  intro p _
  split
  · simp only [← map_pow,← map_prod]
    exact (homogeneous_minor e p).C_mul _
  · exact isHomogeneous_zero _ _ _

theorem combination_degree {g : F} (e : Split K r) (pos : 0 < r)
    (inj : Function.Injective (fun d : Fin K => g ^ d.val)) (c : (Fin r → Fin K) → F) :
    let A := Algebra.adjoin F (Set.range (forms g e))
    let z := combination C c (chart e X)
    IsIntegral A z ∧ (minpoly A z).natDegree ≤ r^(r*(K-r)) := by
  let A := Algebra.adjoin F (Set.range (forms g e))
  let z := combination C c (chart e X)
  have iz : IsIntegral A z := by
    apply IsIntegral.sum
    intro p _
    have ic : IsIntegral A (C (c p)) :=
      show IsIntegral A (algebraMap A (ChartRing K r F) ⟨C (c p),A.algebraMap_mem _⟩) from
        isIntegral_algebraMap
    exact ic.mul (integral_minor A inj _ (fun n => Algebra.subset_adjoin ⟨n,rfl⟩) p)
  have h : z.IsHomogeneous r :=
    IsHomogeneous.sum _ _ _ fun p _ => (homogeneous_minor e p).C_mul _
  exact ⟨iz,degree_bound (by simp [Slot]) (by simp [Parameters])
    (forms_independent e pos inj) (homogeneous_coordinate g e) h iz⟩

end
end FormalProof4FHE.HasteBoots.HayateDesign
