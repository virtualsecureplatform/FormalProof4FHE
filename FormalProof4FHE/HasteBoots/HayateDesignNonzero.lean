module
public import FormalProof4FHE.HasteBoots.HayateDesignPivot

@[expose] public section
/-! Nonvanishing by eliminating duplicate leading exponents and extracting a Vandermonde determinant. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {K N r : ℕ}


def leaders (v : Fin r → Fin K → F) (d : Fin r → Fin K) :=
  ∀ i, v i (d i) ≠ 0 ∧ ∀ j, v i j ≠ 0 → j ≤ d i

theorem leaders_exist {v : Fin r → Fin K → F} {p : Fin r → Fin K}
    (hp : minor v p ≠ 0) : ∃ d, leaders v d := by
  have ex (i) : ∃ d, v i d ≠ 0 ∧ ∀ j, v i j ≠ 0 → j ≤ d := by
    obtain ⟨j,hj⟩ := pivot_row hp i
    let s := univ.filter fun k => v i k ≠ 0
    have hs : s.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    exact ⟨s.max' hs,(mem_filter.mp (max'_mem s hs)).2,fun k hk =>
      le_max' s k (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩
  choose d hd using ex
  exact ⟨d,hd⟩

theorem distinct_leaders (g : F) {v : Fin r → Fin K → F} {p : Fin r → Fin K}
    (hp : minor v p ≠ 0) :
    ∃ (w : Fin r → Fin K → F), ∃ d, wronskian g w = wronskian g v ∧ leaders w d ∧ Function.Injective d := by
  let P := fun n => ∃ (w : Fin r → Fin K → F), ∃ d, wronskian g w = wronskian g v ∧ minor w p ≠ 0 ∧
    leaders w d ∧ weight d = n
  obtain ⟨d,hd⟩ := leaders_exist hp
  have ex : ∃ n, P n := ⟨_,v,d,rfl,hp,hd,rfl⟩
  obtain ⟨w,t,eq,hm,lead,tw⟩ := Nat.find_spec ex
  refine ⟨w,t,eq,lead,?_⟩
  intro i j same
  by_contra ne
  let a := -(w i (t i) / w j (t i))
  let w' := eliminate w i j a
  have vanish : w' i (t i) = 0 := by
    have nz := (lead j).1
    rw [← same] at nz
    simp [w',eliminate,a,div_mul_cancel₀ _ nz]
  have newMinor : minor w' p ≠ 0 := by rw [eliminate_minor w p ne]; exact hm
  obtain ⟨s,hs⟩ := leaders_exist newMinor
  have le (k) : s k ≤ t k := by
    have nz := (hs k).1
    by_cases h : k = i
    · subst k
      by_contra! lt
      have z1 : w i (s i) = 0 := Classical.byContradiction fun h => lt.not_ge ((lead i).2 _ h)
      have z2 : w j (s i) = 0 := Classical.byContradiction fun h =>
        lt.not_ge (((lead j).2 _ h).trans same.ge)
      exact nz (by simp [w',eliminate,z1,z2])
    · exact (lead k).2 _ (by simpa [w',eliminate,h] using nz)
  have strict : s i < t i := lt_of_le_of_ne (le i) fun h => (hs i).1 (h.symm ▸ vanish)
  have lower : weight s < weight t :=
    sum_lt_sum (fun k _ => le k) ⟨i,mem_univ _,strict⟩
  apply lower.not_ge
  rw [tw]
  exact Nat.find_min' ex ⟨w',s,(eliminate_wronskian g w ne a).trans eq,newMinor,hs,rfl⟩

theorem wronskian_ne_zero {g : F} (inj : Function.Injective (fun d : Fin K => g ^ d.val))
    {v : Fin r → Fin K → F} {p : Fin r → Fin K} (hp : minor v p ≠ 0) :
    wronskian g v ≠ 0 := by
  obtain ⟨w,d,eq,h,hd⟩ := distinct_leaders g hp
  rw [← eq]
  suffices (wronskian g w).coeff (weight d) ≠ 0 from fun z => this (by rw [z,coeff_zero])
  rw [by_rows,finsetSum_coeff,sum_eq_single d]
  · simp only [coeff_C_mul_X_pow,ite_true]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => (h i).1)
      (Matrix.det_vandermonde_ne_zero_iff.mpr (inj.comp hd))
  · intro f _ ne
    rw [coeff_C_mul_X_pow]
    split
    next e =>
      by_cases z : ∏ i, w i (f i) = 0
      · rw [z,zero_mul]
      have le (i) := (h i).2 (f i) (prod_ne_zero_iff.mp z i (mem_univ _))
      obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
      have lt : weight f < weight d :=
        sum_lt_sum (fun k _ => le k) ⟨i,mem_univ _,Fin.lt_def.mp (lt_of_le_of_ne (le i) hi)⟩
      exact (lt.ne e.symm).elim
    · rfl
  · simp

end
end FormalProof4FHE.HasteBoots.HayateDesign
