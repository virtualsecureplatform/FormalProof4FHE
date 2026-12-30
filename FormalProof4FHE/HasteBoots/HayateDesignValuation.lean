module
public import FormalProof4FHE.HasteBoots.HayateDesignCoordinates
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section
/-! A valuation criterion for integrality of all Plücker coordinates over the reduced Wronskian coefficients. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F L : Type} [Field F] [Field L] {K r : ℕ}

/-- Dividing by a largest minor gives an integral matrix with a unit pivot.
Its residue has full row rank, so a Wronskian coefficient survives. -/
theorem minor_mem (A : ValuationSubring L) (f : F →+* A) {g : F}
    (inj : Function.Injective (fun d : Fin K => g ^ d.val))
    (v : Fin r → Fin K → L)
    (hc : ∀ n, coordinate (A.subtype (f g)) v n ∈ A)
    (q : Fin r → Fin K) : minor v q ∈ A := by
  by_contra out
  have large : 1 < A.valuation (minor v q) :=
    lt_of_not_ge (fun le => out ((A.valuation_le_one_iff _).mp le))
  obtain ⟨p,_,maximal⟩ := exists_max_image univ (fun p => A.valuation (minor v p))
    ⟨q,mem_univ _⟩
  have big := large.trans_le (maximal q (mem_univ _))
  have hp : minor v p ≠ 0 := by
    intro eq
    rw [eq,map_zero] at big
    exact not_lt_of_ge zero_le_one big
  have inside (i j) : normalizeRows v p i j ∈ A := by
    obtain ⟨z,hz⟩ := (A.valuation_le_iff ..).mp (maximal (Function.update p i j) (mem_univ _))
    have eq : normalizeRows v p i j = z :=
      mul_right_cancel₀ hp ((normalized_entry hp i j).trans hz.symm)
    rw [eq]
    exact z.property
  let w := fun i j => (⟨normalizeRows v p i j,inside i j⟩ : A)
  have unit : minor w p = 1 := by
    apply Subtype.ext
    change A.subtype (minor w p) = A.subtype 1
    rw [map_minor,map_one]
    exact (normalized_minor v p p).trans (inv_mul_cancel₀ hp)
  let ρ := IsLocalRing.residue A
  have hi : Function.Injective (fun d : Fin K => (ρ (f g)) ^ d.val) := by
    intro i j h
    apply inj
    apply (ρ.comp f).injective
    simpa only [map_pow,RingHom.comp_apply] using h
  have nz : minor (fun i j => ρ (w i j)) p ≠ 0 := by rw [← map_minor,unit,map_one]; exact one_ne_zero
  obtain ⟨n,hn⟩ := has_coordinate hi nz
  rw [← map_coordinate] at hn
  apply hn
  apply (IsLocalRing.residue_eq_zero_iff _).mpr
  apply (A.valuation_lt_one_iff _).mpr
  have eq : A.subtype (coordinate (f g) w n) =
      (minor v p)⁻¹ * coordinate (A.subtype (f g)) v n := by
    rw [map_coordinate]
    exact factor_coordinate _ _ _ _ (normalized_minor v p) n
  change A.valuation (A.subtype _) < 1
  rw [eq,map_mul,map_inv₀]
  exact (mul_le_of_le_one_right' ((A.valuation_le_one_iff _).mpr (hc n))).trans_lt
    (inv_lt_one_of_one_lt₀ big)

variable [Algebra F L]

theorem integral_minor_field (B : Type) [CommRing B] [Algebra B L]
    (constants : ∀ a, ∃ b : B, algebraMap B L b = algebraMap F L a) {g : F}
    (inj : Function.Injective (fun d : Fin K => g ^ d.val))
    (v : Fin r → Fin K → L)
    (hc : ∀ n, ∃ b : B, algebraMap B L b = coordinate (algebraMap F L g) v n)
    (q : Fin r → Fin K) : IsIntegral B (minor v q) := by
  change minor v q ∈ (integralClosure B L).toSubring
  by_contra out
  obtain ⟨A,sub,miss⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn out
  have le : ∀ x : L, (∃ b, algebraMap B L b = x) → x ∈ A := by
    rintro _ ⟨b,rfl⟩
    exact sub (show IsIntegral B (algebraMap B L b) from isIntegral_algebraMap)
  let f := (algebraMap F L).codRestrict A fun a => le _ (constants a)
  exact miss (minor_mem A f inj v (fun n => le _ (hc n)) q)

theorem integral_minor {R : Type} [CommRing R] [IsDomain R] [Algebra F R]
    (B : Subalgebra F R) {g : F} (inj : Function.Injective (fun d : Fin K => g ^ d.val))
    (v : Fin r → Fin K → R)
    (hc : ∀ n, coordinate (algebraMap F R g) v n ∈ B)
    (q : Fin r → Fin K) : IsIntegral B (minor v q) := by
  let L := FractionRing R
  apply (isIntegral_algebraMap_iff (B := L)).mp
  rw [map_minor]
  refine integral_minor_field (F := F) B (fun a => ⟨algebraMap F B a,?_⟩) inj _ ?_ q
  · exact (IsScalarTower.algebraMap_apply F B L a).symm
  intro n
  refine ⟨⟨_,hc n⟩,?_⟩
  rw [IsScalarTower.algebraMap_apply B R L]
  change algebraMap R L (coordinate (algebraMap F R g) v n) = _
  rw [map_coordinate,← IsScalarTower.algebraMap_apply F R L]

end
end FormalProof4FHE.HasteBoots.HayateDesign
