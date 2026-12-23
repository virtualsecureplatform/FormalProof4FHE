module
public import FormalProof4FHE.TFHE.PBSEdgeLaw
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Edge
open Triple.Dormant Double Fiber
set_option exponentiation.threshold 18000
open Merge (Key state)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

theorem second :
    ((μ).prod ((ν).prod ν)).real {w | state t b 1 w.1 w.2.1 = state t b 1 w.1 w.2.2} ≤
      (3*2^315+1)/2^7245 := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (separate_bound rows t b) (linked t b rows)).trans ?_))
  · exact fun w hw => classification t b w hw
  norm_num

theorem count : Fintype.card Merge.Frame * (3*2^315+1) ≤ 8357 * 2^7245 := by
  simp only [Merge.Frame,Transport.Angles,RoundIdx,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin]
  decide +kernel

theorem mass (P : Key → Inputs 1 → Prop) :
    Merge.moment μ ν P (state t b 1) ≤ 8357 := by
  unfold Merge.moment
  refine le_trans (mul_le_mul_of_nonneg_left
    ((measureReal_mono ?_).trans (second rows t b)) (by positivity)) ?_
  · exact fun _ hw => hw.2.2
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact_mod_cast count

theorem first_gain (d : ℕ) : Merge.added rows t b d 0 ≤ 8357 := by
  have he := Merge.step μ ν (Merge.keep t b d 1)
    (state t b 0) (state t b 1) (Merge.stable t b 0)
  have ht := mass rows t b (Merge.keep t b d 1)
  rw [he] at ht
  exact (le_add_of_nonneg_left (Merge.moment_nonneg _ _ _ _)).trans ht
end Circuit.Edge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
