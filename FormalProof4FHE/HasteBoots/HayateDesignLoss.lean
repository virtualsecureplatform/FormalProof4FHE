module
public import FormalProof4FHE.HasteBoots.HayateDesignDegree

@[expose] public section
/-! The multiplicative orbit bound on total window loss, including cyclic wraparound. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {K N r : ℕ}
variable {W : ℕ} {g : F}

theorem inject_powers (root : IsPrimitiveRoot g N) (kn : K ≤ N) :
    Function.Injective (fun d : Fin K => g ^ d.val) :=
  fun d e h => Fin.ext (root.pow_inj (d.isLt.trans_le kn) (e.isLt.trans_le kn) h)

theorem reduced_nonzero (inj : Function.Injective (fun d : Fin K => g ^ d.val))
    {v : Fin r → Fin K → F} (li : LinearIndependent F v) :
    reduced g v ≠ 0 := by
  obtain ⟨p,hp⟩ := has_minor li
  exact fun h => wronskian_ne_zero inj hp (by rw [remove_power,h,zero_mul])

def divisor (g : F) (s : Fin N → ℕ) :=
  ∏ i : Fin N, (X - C (g ^ i.val))^s i

theorem divisor_degree (g : F) (s : Fin N → ℕ) :
    (divisor g s).natDegree = ∑ i, s i := by
  rw [divisor,natDegree_prod]
  · simp only [natDegree_pow,natDegree_X_sub_C,mul_one]
  · exact fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _)

theorem divisor_ne_zero (g : F) (s : Fin N → ℕ) : divisor g s ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _)

theorem reduced_dvd (root : IsPrimitiveRoot g N) (width : r ≤ W+1)
    {U : Submodule F (Fin K → F)} (b : Basis (Fin r) F U) :
    divisor g (profile (first (N := N) g) (tailRows (W := W) g) U) ∣
      reduced g (U.subtype ∘ b) := by
  have d := cyclic_product root width b
  rw [remove_power] at d
  refine IsCoprime.dvd_of_dvd_mul_right ?_ d
  apply IsCoprime.prod_left
  intro i _
  have h : IsCoprime (X - C (g ^ i.val)) (X : F[X]) := by
    have ne := pow_ne_zero i.val (root.ne_zero (Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt)))
    simpa using isCoprime_X_sub_C_of_isUnit_sub
      (a := g ^ i.val) (b := 0) (by rw [sub_zero]; exact ne.isUnit)
  exact h.pow

/-- A folded Wronskian of degree at most r(k-r) accounts for all windows
of a full-rank subspace, using a different adapted basis at each window. -/
theorem total_loss_le (root : IsPrimitiveRoot g N) (kn : K ≤ N)
    (U : Submodule F (Fin K → F)) (width : finrank F U ≤ W + 1) :
    totalLoss (first (N := N) g) (tailRows (W := W) g) U ≤
      finrank F U * (K - finrank F U) := by
  let b := finBasis F U
  have li := b.linearIndependent.map' U.subtype (Submodule.ker_subtype _)
  have d := natDegree_le_of_dvd (reduced_dvd root width b)
    (reduced_nonzero (inject_powers root kn) li)
  rw [divisor_degree] at d
  exact d.trans (reduced_degree _ _)

end
end FormalProof4FHE.HasteBoots.HayateDesign
