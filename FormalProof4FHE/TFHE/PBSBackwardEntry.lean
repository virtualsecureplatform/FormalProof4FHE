module
public import FormalProof4FHE.TFHE.PBSBackwardVisit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Backward
open Triple.Dormant
open Merge (Key Frame state advanceState intended good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d e : ℕ}
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

theorem density (k : Key) (z : Frame) :
    (ν).real {x | state t b 0 k x = z} ≤ 2786 / Fintype.card Frame := by
  refine (Merge.atom t b rows k z).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Merge.size

theorem section_bound (k : Key) (S : Frame → Prop) :
    (ν).real {x | S (state t b 0 k x)} ≤ 2786 * (𝔼 z, flag (S z)) := by
  rw [Transport.partition ν (fun x => S (state t b 0 k x)) (state t b 0 k),
    Fintype.expect_eq_sum_div_card,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h : S z
  · rw [flag_true h,←mul_div_assoc,mul_one]
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (density rows t b k z)
    exact fun _ hx => hx.2
  have he : {x | S (state t b 0 k x) ∧ state t b 0 k x = z} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => h (hx.2 ▸ hx.1)
  rw [Transport.mass,he,measureReal_empty,flag_false h,zero_div,mul_zero]

theorem source (S : Key → Frame → Prop) :
    ((μ).prod ν).real {w | S w.1 (state t b 0 w.1 w.2)} ≤ 2786 * mass μ S := by
  rw [Merge.split μ ν (fun k x => S k (state t b 0 k x)),mass,average,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (section_bound rows t b k (S k)) measureReal_nonneg

theorem initial (hd : 42 ≤ d) (hu : d ≤ 55) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      Overflow.entry + 2786 * mass μ (danger t d g) := by
  rw [Merge.experiment]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add (Overflow.inactive rows) (Merge.head rows t b hd hu)))
      (source rows t b (danger t d g))))
  intro w hw
  refine or_iff_not_imp_left.mpr fun he => ?_
  obtain ⟨ha,h₀⟩ := not_or.mp he
  exact (exact_chain t b hd w.1 w.2 (not_not.mp ha) g (not_not.mp h₀)).mp hw
end Circuit.Backward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
