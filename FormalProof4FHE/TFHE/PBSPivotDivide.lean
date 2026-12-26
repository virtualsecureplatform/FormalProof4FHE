module
public import FormalProof4FHE.TFHE.PBSSmoothSource
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pivot
open Double Triple.Dormant Fiber

/-- Divisibility is a total preorder over the actual switching ring.
The proof strips common powers of two and permits a zero column. -/
theorem odd_unit (k : ℕ) (hk : ¬ 2 ∣ k) : IsUnit (k:Z) := by
  apply red_unit
  exact fun h => hk ((ZMod.natCast_eq_zero_iff _ _).mp ((map_natCast red k).symm.trans h))

theorem divides (a b : ℕ) : (a:Z) ∣ (b:Z) ∨ (b:Z) ∣ (a:Z) := by
  by_cases ha : 2 ∣ a
  · by_cases hb : 2 ∣ b
    · by_cases hz : a = 0
      · exact .inr (by simp [hz])
      obtain ⟨i,rfl⟩ := ha
      obtain ⟨j,rfl⟩ := hb
      rw [Nat.cast_mul,Nat.cast_mul]
      exact (divides i j).imp (mul_dvd_mul_left _) (mul_dvd_mul_left _)
    exact .inr ((odd_unit b hb).dvd)
  exact .inl ((odd_unit a ha).dvd)
termination_by a
decreasing_by omega

theorem order (a b : Z) : a ∣ b ∨ b ∣ a := by
  have h (v : Z) : ((v.val:ℕ):Z) = v := Fin.ext (by
    rw [Fin.val_natCast,Nat.mod_eq_of_lt v.isLt])
  simpa only [h] using divides a.val b.val

theorem least {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → Z) :
    ∃ i, ∀ j, ∃ a : Z, v j = a * v i := by
  classical
  let d := fun i => Finset.univ.filter (fun j => v i ∣ v j)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => (d i).card)
    Finset.univ_nonempty
  refine ⟨i,fun j => ?_⟩
  have h : v i ∣ v j := by
    rcases order (v i) (v j) with h|h
    · exact h
    have hd : d i ⊆ d j := fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,dvd_trans h (Finset.mem_filter.mp hk).2⟩
    have he := Finset.eq_of_subset_of_card_le hd (hi j (Finset.mem_univ j))
    exact (Finset.mem_filter.mp (show j ∈ d i by rw [he];simp [d])).2
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.trans (mul_comm _ _)⟩

end Circuit.Pivot
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
