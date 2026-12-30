module
public import FormalProof4FHE.HasteBoots.HayateDesignForms
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section
/-! Specialization of a monic polynomial relation on a chart to arbitrary matrices, including those on the chart boundary. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module MvPolynomial
open scoped Classical
noncomputable section

variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {K r : ℕ}

abbrev Relation (K r : ℕ) (F : Type) [Field F] :=
  Polynomial (MvPolynomial (Slot K r) F)

def specialize (f : F →+* R) (g : F) (c : (Fin r → Fin K) → F)
    (v : Fin r → Fin K → R) (P : Relation K r F) :=
  Polynomial.eval₂ (eval₂Hom f (coordinate (f g) v)) (combination f c v) P

theorem eval_specialize {σ : Type} (g : F) (c : (Fin r → Fin K) → F)
    (v : Fin r → Fin K → MvPolynomial σ F) (P : Relation K r F) (x : σ → F) :
    eval x (specialize C g c v P) =
      specialize (RingHom.id F) g c (fun i j => eval x (v i j)) P := by
  unfold specialize
  rw [Polynomial.hom_eval₂,map_combination]
  have h : (eval x).comp (C : F →+* MvPolynomial σ F) = RingHom.id F := by
    ext a
    simp
  rw [h]
  congr 1
  apply RingHom.ext
  intro p
  rw [RingHom.comp_apply,map_eval₂Hom,h]
  simp only [map_coordinate,eval_C,RingHom.id_apply]

theorem chart_relation {g : F} (e : Split K r) (pos : 0 < r)
    (inj : Function.Injective (fun d : Fin K => g ^ d.val)) (c : (Fin r → Fin K) → F) :
    ∃ P : Relation K r F, P.Monic ∧ P.natDegree ≤ r^(r*(K-r)) ∧
      ∀ x, specialize (RingHom.id F) g c (chart e x) P = 0 := by
  let A := Algebra.adjoin F (Set.range (forms g e))
  let z := combination C c (chart e X)
  let b := (forms_independent e pos inj).aevalEquiv
  obtain ⟨iz,deg⟩ := combination_degree e pos inj c
  let P := (minpoly A z).map b.symm.toRingHom
  refine ⟨P,(minpoly.monic iz).map _,(Polynomial.natDegree_map_le).trans deg,?_⟩
  have zero : specialize C g c (chart e X) P = 0 := by
    unfold specialize P
    rw [Polynomial.eval₂_map]
    have coeff : (eval₂Hom C (forms g e)).comp b.symm.toRingHom =
        algebraMap A (ChartRing K r F) := by
      apply RingHom.ext
      intro y
      change (aeval (forms g e)) (b.symm y) = y.val
      rw [← (forms_independent e pos inj).aevalEquiv_apply_coe]
      exact congrArg Subtype.val (b.apply_symm_apply y)
    exact (congrArg (fun f => Polynomial.eval₂ f z (minpoly A z)) coeff).trans
      (minpoly.aeval A z)
  intro x
  have h := congrArg (eval x) zero
  rw [eval_specialize,chart_map,map_zero] at h
  simpa only [eval_X] using h

theorem minor_scale (t : F) (v : Fin r → Fin K → F) (p : Fin r → Fin K) :
    minor (fun i j => t * v i j) p = t^r * minor v p := by
  have h := Matrix.det_smul (pivotMatrix v p) t
  rw [Fintype.card_fin] at h
  exact h

theorem chart_represents [IsAlgClosed F] (e : Split K r) (pos : 0 < r)
    (v : Fin r → Fin K → F) (good : minor v (pivot e) ≠ 0) :
    ∃ x, ∀ p, minor (chart e x) p = minor v p := by
  let p := pivot e
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (minor v p) pos
  let w := normalizeRows v p
  let x : Parameters K r → F
    | none => t
    | some (i,j) => t * w i (e (.inr j))
  have unit : pivotMatrix w p = 1 :=
    Matrix.nonsing_inv_mul (pivotMatrix v p) good.isUnit
  have eq : chart e x = fun i j => t * w i j := by
    funext i j
    obtain ⟨a,rfl⟩ := e.surjective j
    cases a with
    | inl k =>
      have h : w i (e (.inl k)) = (1 : Matrix (Fin r) (Fin r) F) i k :=
        congrArg (fun B => B i k) unit
      simp [chart,h,Matrix.one_apply,x]
    | inr k => simp [chart,x]
  refine ⟨x,fun q => ?_⟩
  rw [eq,minor_scale,ht,show w = normalizeRows v p from rfl,normalized_minor,
    ← mul_assoc,mul_inv_cancel₀ good,one_mul]

/-- Multiplying by the pivot minor makes the identity hold on the complement
of the chart as well. Polynomial identity and cancellation then remove it. -/
theorem global_relation [IsAlgClosed F] [Infinite F] {g : F} (e : Split K r) (pos : 0 < r)
    (inj : Function.Injective (fun d : Fin K => g ^ d.val)) (c : (Fin r → Fin K) → F) :
    ∃ P : Relation K r F, P.Monic ∧ P.natDegree ≤ r^(r*(K-r)) ∧
      ∀ v, specialize (RingHom.id F) g c v P = 0 := by
  obtain ⟨P,monic,deg,h⟩ := chart_relation e pos inj c
  let Z := fun (i : Fin r) (j : Fin K) => (X (i,j) : MvPolynomial (Fin r × Fin K) F)
  have nz : minor Z (pivot e) ≠ 0 := by
    intro zero
    let v := chart e (fun _ => (1 : F))
    have hv := congrArg (eval (fun ij => v ij.1 ij.2)) zero
    rw [map_minor,map_zero] at hv
    simp only [Z,eval_X,v,chart_minor,one_pow] at hv
    exact one_ne_zero hv
  have vanish : minor Z (pivot e) * specialize C g c Z P = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul,map_minor,eval_specialize,map_zero]
    let v := fun (i : Fin r) (j : Fin K) => x (i,j)
    simp only [Z,eval_X]
    by_cases hp : minor v (pivot e) = 0
    · exact mul_eq_zero_of_left hp _
    obtain ⟨y,hy⟩ := chart_represents e pos v hp
    apply mul_eq_zero_of_right
    have same := h y
    unfold specialize combination coordinate at same
    simp only [hy] at same
    exact same
  refine ⟨P,monic,deg,fun v => ?_⟩
  have ev := congrArg (eval (fun ij => v ij.1 ij.2)) ((mul_eq_zero.mp vanish).resolve_left nz)
  rw [eval_specialize,map_zero] at ev
  simpa only [Z,eval_X] using ev

end
end FormalProof4FHE.HasteBoots.HayateDesign
