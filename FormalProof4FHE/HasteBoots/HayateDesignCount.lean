module
public import FormalProof4FHE.HasteBoots.HayateDesignFiber
public import FormalProof4FHE.HasteBoots.HayateDesignRecovery

@[expose] public section
/-! Count the polynomials with a prescribed divisor, then count scaled subspaces over each polynomial. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {K N r : ℕ}

variable [Fintype F]

theorem multiples {D : ℕ} (P : F[X]) (nz : P ≠ 0) (T : Finset F[X])
    (shape : ∀ f ∈ T, f ≠ 0 ∧ f.natDegree ≤ D ∧ P ∣ f) :
    T.card * Fintype.card F ^ P.natDegree ≤ Fintype.card F ^ (D+1) := by
  by_cases empty : T = ∅
  · simp [empty]
  choose q eq using fun f : ↥T => (shape f.val f.property).2.2
  have size (f : ↥T) : P.natDegree + (q f).natDegree ≤ D := by
    obtain ⟨ne,le,_⟩ := shape f.val f.property
    have good : q f ≠ 0 := fun e => ne (by rw [eq f,e,mul_zero])
    rw [eq f,natDegree_mul nz good] at le
    exact le
  let read := fun (f : ↥T) (i : Fin (D+1-P.natDegree)) => (q f).coeff i.val
  have inj : Function.Injective read := by
    intro f g e
    apply Subtype.ext
    rw [eq f,eq g]
    congr 1
    ext n
    by_cases h : n < D+1-P.natDegree
    · exact congrFun e ⟨n,h⟩
    have hf := size f
    have hg := size g
    rw [coeff_eq_zero_of_natDegree_lt (p := q f) (by omega),
      coeff_eq_zero_of_natDegree_lt (p := q g) (by omega)]
  have bound := Fintype.card_le_of_injective read inj
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at bound
  obtain ⟨f,hf⟩ := nonempty_iff_ne_empty.mpr empty
  have le := size ⟨f,hf⟩
  refine (Nat.mul_le_mul_right _ bound).trans ?_
  rw [← pow_add,Nat.sub_add_cancel (by omega)]

omit [Fintype F] in
theorem scaled_count {I : Type} [Fintype I] {g : F} (pos : 0 < r) (rk : r ≤ K)
    (inj : Function.Injective (fun d : Fin K => g ^ d.val))
    (v : I → Fin r → Fin K → F) (a : I → F)
    (distinct : Function.Injective (fun i p => a i * minor (v i) p)) :
    Fintype.card I ≤ (univ.image (fun i => C (a i) * reduced g (v i))).card * r^(r*(K-r)) := by
  let f := fun i => C (a i) * reduced g (v i)
  have eq := sum_fiberwise_of_maps_to (s := univ) (g := f) (t := univ.image f)
    (fun i hi => mem_image_of_mem f hi) (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_univ] at eq
  rw [← eq,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y _
  let B := univ.filter fun i => f i = y
  rw [← Fintype.card_coe]
  apply scaled_fiber pos rk inj (fun i : ↥B => v i.val) (fun i => a i.val)
    (fun _ _ h => Subtype.ext (distinct h)) (fun n => y.coeff n.val)
  intro i n
  rw [coord_eq,← coeff_C_mul]
  exact congrArg (fun p : F[X] => p.coeff n.val) (mem_filter.mp i.property).2

theorem subspace_count {I : Type} [Fintype I] {g : F} (pos : 0 < r) (rk : r ≤ K)
    (inj : Function.Injective (fun d : Fin K => g ^ d.val))
    {U : I → Submodule F (Fin K → F)} (dist : Function.Injective U)
    (b : ∀ i, Basis (Fin r) F (U i)) (P : F[X]) (nz : P ≠ 0)
    (vanish : ∀ i, P ∣ reduced g ((U i).subtype ∘ b i)) :
    Fintype.card I * Fintype.card F ^ P.natDegree ≤
      2 * r^(r*(K-r)) * Fintype.card F ^ (r*(K-r)) := by
  let v := fun i => (U i).subtype ∘ b i
  have li (i) : LinearIndependent F (v i) :=
    (b i).linearIndependent.map' _ (Submodule.ker_subtype _)
  let J := I × Fˣ
  let f := fun z : J => C z.2.val * reduced g (v z.1)
  have one : Function.Injective (fun z : J => fun p => z.2.val * minor (v z.1) p) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have h := dist (recover_subspace (b i) (b j) x.ne_zero (b := y.val) (congrFun eq))
    subst j
    obtain ⟨p,hp⟩ := has_minor (li i)
    exact Prod.ext rfl (Units.ext (mul_right_cancel₀ hp (congrFun eq p)))
  have upper := scaled_count pos rk inj (fun z : J => v z.1) (fun z => z.2.val) one
  have many := multiples (D := r*(K-r)) P nz (univ.image f) (by
    intro p hp
    obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp hp
    exact ⟨mul_ne_zero (C_ne_zero.mpr x.ne_zero) (reduced_nonzero inj (li i)),
      (natDegree_C_mul_le _ _).trans (reduced_degree _ _),
      dvd_mul_of_dvd_right (vanish i) _⟩)
  let q := Fintype.card F
  let d := r*(K-r)
  have posq : 1 < q := Fintype.one_lt_card
  have hj : Fintype.card I * (q-1) ≤ (univ.image f).card * r^d := by
    rw [show Fintype.card I * (q-1) = Fintype.card J by
      rw [Fintype.card_prod,Fintype.card_units]]
    exact upper
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q by omega)
  calc
    _ ≤ Fintype.card I * q^P.natDegree * (2*(q-1)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = 2*(Fintype.card I * (q-1))*q^P.natDegree := by ac_rfl
    _ ≤ 2*((univ.image f).card * r^d)*q^P.natDegree :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj)
    _ = 2*r^d*((univ.image f).card * q^P.natDegree) := by ac_rfl
    _ ≤ 2*r^d*q^(d+1) := Nat.mul_le_mul_left _ many
    _ = _ := by rw [pow_succ,← mul_assoc]

end
end FormalProof4FHE.HasteBoots.HayateDesign
