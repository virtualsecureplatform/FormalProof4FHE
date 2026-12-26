module
public import FormalProof4FHE.HasteBoots.WhirNativeAddressCoverage

@[expose] public section
/-! Collapse duplicated and zero-padded cells of the registered lookup sum. -/
namespace FormalProof4FHE.HasteBoots.WhirWeightedLookup
open NativeFields (Goldilocks)
noncomputable section

abbrev Rot := (Fin 2 × Fin 9) × (Fin 2 × Fin 1024 × Fin 1024)
abbrev Sw := Fin 13 × Fin 2 × Fin 1024

private theorem blocks (m n : ℕ) (f : ℕ → Goldilocks) :
    ∑ i ∈ Finset.range (m*n), f i = ∑ r : Fin m, ∑ j : Fin n, f (j.val + n*r.val) := by
  rw [← Fin.sum_univ_eq_sum_range,← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ (by
    intro i
    obtain ⟨⟨r,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    rw [Equiv.symm_apply_apply]
    rfl)

theorem switchingSum (step : ℕ → Goldilocks) (g : Sw → Goldilocks)
    (eq : ∀ (l : Fin 13) (j : Fin 1024) (k : Fin 2),
      step (l.val + 13*j.val) = 2 * g (l,k,j)) :
    ∑ i ∈ Finset.range 13312, step i = ∑ c, g c := by
  rw [blocks 1024 13 step,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type,Finset.sum_comm (s := Finset.univ (α := Fin 2))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]
  have a := eq l j 0
  have b := eq l j 1
  have same := mul_left_cancel₀ (by decide : (2:Goldilocks) ≠ 0) (a.symm.trans b)
  rw [← same,← two_mul,a]

abbrev Row := Fin 2 × Fin 1024 × Fin 9

def flat (r : ℕ) (h : Fin 2) (j : Fin 1024) (l : Fin 9) :=
  l.val + 9*j.val + 9216*h.val + 18432*r

private def order : (Fin 1024 × Row × Fin 2) ≃ Rot where
  toFun := fun (r,(h,j,l),k) => ((h,l),k,r,j)
  invFun := fun ((h,l),k,r,j) => (r,(h,j,l),k)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem rowSum (step : ℕ → Goldilocks) (r : ℕ) :
    ∑ z : Fin 18432, step (z.val + 18432*r) =
      ∑ w : Row, step (flat r w.1 w.2.1 w.2.2) := by
  let e : Row ≃ Fin 18432 :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  symm
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem rotationSum (step : ℕ → Goldilocks) (g : Rot → Goldilocks) (pad : Fin 9 → Goldilocks)
    (active : ∀ (r : Fin 728) (h : Fin 2) (j : Fin 1024) (l : Fin 9),
      step (flat r.val h j l) =
        g ((h,l),0,⟨r.val,by omega⟩,j) + g ((h,l),1,⟨r.val,by omega⟩,j))
    (zero : ∀ (r : Fin 1024) (_ : 728 ≤ r.val) (h : Fin 2) (j : Fin 1024) (l : Fin 9)
      (k : Fin 2), g ((h,l),k,r,j) = pad l)
    (last : ∀ l : Fin 9, step (13418496+l.val) = 1212416 * pad l) :
    ∑ i ∈ Finset.range 13418505, step i = ∑ c, g c := by
  have regroup : ∑ c, g c =
      ∑ r : Fin 1024, ∑ w : Row, ∑ k : Fin 2, g ((w.1,w.2.2),k,r,w.2.1) := by
    have e := Fintype.sum_equiv order (fun z => g (order z)) g (fun _ => rfl)
    rw [Fintype.sum_prod_type] at e
    rw [← e]
    exact Finset.sum_congr rfl (fun _ _ => Fintype.sum_prod_type _)
  rw [regroup,show 13418505 = 13418496+9 by rfl,Finset.sum_range_add,
    blocks 728 18432 step,Fin.sum_univ_add (a := 728) (b := 296)]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [rowSum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fin.sum_univ_two]
    exact active r w.1 w.2.1 w.2.2
  · rw [← Fin.sum_univ_eq_sum_range]
    have high (r : Fin 296) : 728 ≤ (Fin.natAdd 728 r).val := by simp
    simp only [last,Row,Fintype.sum_prod_type,zero _ (high _),Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    ring

end
end FormalProof4FHE.HasteBoots.WhirWeightedLookup
