module
public import FormalProof4FHE.TFHE.PBSCompensatedJensen
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
def centerEnergy : ℝ := 2113200
def surplus (a : AddressData stock) (j : RoundIdx) (old : Stored) :=
  digitSize a j old - centerEnergy

variable (p : Trial) (j : RoundIdx)

theorem row_mean (u : Stored) :
    digitSize p.addr j u / 147456 =
      𝔼 r : Row stock, Fine.value p r.1 r.2 j u := by
  rw [Fintype.expect_eq_sum_div_card,show Fintype.card (Row stock) = 6 by
    norm_num [Row,stock,tfhepp]]
  unfold Fine.value
  rw [← Finset.sum_div]
  change _ = digitSize p.addr j u / 24576 / (↑(6:ℕ):ℝ)
  push_cast
  ring

theorem after (ha : ActiveKey p.s) (i : RoundIdx) (u : Stored) (hl : Live p.addr i u) :
    (𝔼 W, Real.exp (surplus p.addr j (p.step i u W) / 147456)) ≤ 1 := by
  let _ : Nonempty (Row stock) := ⟨(false,⟨0,by decide⟩)⟩
  have hp : (𝔼 W, Real.exp (digitSize p.addr j (p.step i u W) / 147456)) ≤
      Real.exp (14331/1000) := by
    simp only [row_mean p j]
    refine (Finset.expect_le_expect fun W _ => jensen (fun r : Row stock =>
      Fine.value p r.1 r.2 j (p.step i u W))).trans ?_
    rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun r _ =>
      (Fine.value_test p r.1 r.2 ha j).after i u hl
  simp only [surplus,sub_div,Real.exp_sub,← Finset.expect_div]
  exact (div_le_one (Real.exp_pos _)).mpr (hp.trans
    (Real.exp_le_exp.mpr (by norm_num [centerEnergy])))

theorem light (ha : ActiveKey p.s) (i : RoundIdx) (u : Stored) (hl : Live p.addr i u)
    (c : ℝ) (hc : 0 ≤ c) (he : c ≤ 1/147456) :
    (𝔼 W, Real.exp (c * surplus p.addr j (p.step i u W))) ≤ 1 := by
  have h := subunit (c*147456) (by positivity) (by linarith only [he])
    (after p j ha i u hl)
  simpa only [mul_assoc,mul_div_cancel₀ _ (by norm_num : (147456:ℝ) ≠ 0)] using h
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
