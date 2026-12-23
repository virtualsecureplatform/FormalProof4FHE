module
public import FormalProof4FHE.TFHE.PBSFiveGap
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Five
open Double Four Triple.Dormant

theorem combo_sum {ι : Type} [Fintype ι] (q : Choice) (a b c d : ι → ℤ) :
    combo q (∑ i, a i) (∑ i, b i) (∑ i, c i) (∑ i, d i) =
      ∑ i, combo q (a i) (b i) (c i) (d i) := by
  simp only [combo,Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem combo_map (q : Choice) (a b c d u : Poly) (j : Index) :
    combo q (mulPoly a u j) (mulPoly b u j) (mulPoly c u j) (mulPoly d u j) =
      mulPoly (mix q a b c d) u j := by
  simp only [mulPoly_apply,convolution,combo_sum,combo_mul,mix]

variable (q : Choice) (p₁ p₂ p₃ p₄ : Trial)
variable (i : RoundIdx) (x y z w : Stored)
local notation "A" => p₁.addr
local notation "B" => p₂.addr
local notation "C" => p₃.addr
local notation "D" => p₄.addr

def combined (l : Row stock) : Poly :=
  mix q (digits A i x l) (digits B i y l) (digits C i z l) (digits D i w l)

def vanishes := ∀ l, combined q p₁ p₂ p₃ p₄ i x y z w l = 0

def moved (W : Block) :=
  mix q (p₁.step i x W false) (p₂.step i y W false)
    (p₃.step i z W false) (p₄.step i w W false)

def exactMove (W : Block) :=
  mix q (ideal A i x W) (ideal B i y W) (ideal C i z W) (ideal D i w W)

theorem move_error (W : Block) (j : Index) :
    ∃ δ : ℤ, |δ| ≤ 204 ∧ moved q p₁ p₂ p₃ p₄ i x y z w W j ≡
      exactMove q p₁ p₂ p₃ p₄ i x y z w W j + δ [ZMOD 2^32] := by
  obtain ⟨a,ha,ea⟩ := advance_mask p₁.t p₁.s p₁.x A i x W
  obtain ⟨b,hb,eb⟩ := advance_mask p₂.t p₂.s p₂.x B i y W
  obtain ⟨c,hc,ec⟩ := advance_mask p₃.t p₃.s p₃.x C i z W
  obtain ⟨d,hd,ed⟩ := advance_mask p₄.t p₄.s p₄.x D i w W
  refine ⟨_,combo_bound q (ha j) (hb j) (hc j) (hd j),?_⟩
  refine (combo_mod q (ea j) (eb j) (ec j) (ed j)).trans ?_
  simp only [Pi.add_apply,combo_linear,exactMove,mix]
  exact Int.ModEq.refl _

theorem spread (h : ¬ vanishes q p₁ p₂ p₃ p₄ i x y z w) :
    Spreads (moved q p₁ p₂ p₃ p₄ i x y z w) 512 204 := by
  have he : ∃ l j, combined q p₁ p₂ p₃ p₄ i x y z w l j ≠ 0 := by
    by_contra! hn
    exact h (fun l => funext (hn l))
  obtain ⟨l,j,hj⟩ := he
  have bound (a : AddressData stock) (old : Stored) : |digits a i old l j| ≤ 32 := by
    have hu := digits_small a i old l j
    rw [show maxDigit stock = 32 by decide +kernel] at hu
    exact_mod_cast hu
  have hb : |combined q p₁ p₂ p₃ p₄ i x y z w l j| ≤ 12*32 :=
    combo_bound q (bound A x) (bound B y) (bound C z) (bound D w)
  refine ⟨exactMove q p₁ p₂ p₃ p₄ i x y z w,fun target => ?_⟩
  obtain ⟨u,hu⟩ := coefficient_image _ j (show (512:ℤ) ∣ 2^32 by decide)
    (show combined q p₁ p₂ p₃ p₄ i x y z w l j % 512 ≠ 0 from by
      rw [abs_le] at hb; omega) target
  refine ⟨moveRow l u,fun W k => ?_⟩
  obtain ⟨δ,hδ,eq⟩ := move_error q p₁ p₂ p₃ p₄ i x y z w (moveRow l u W) k
  refine ⟨δ,hδ,eq.trans (Int.ModEq.add_right _ ?_)⟩
  refine (combo_mod q (move_ideal A i x l u W k) (move_ideal B i y l u W k)
    (move_ideal C i z l u W k) (move_ideal D i w l u W k)).trans ?_
  simp only [Pi.add_apply,combo_linear,combo_map]
  exact (hu k).add_left _

end Circuit.Five
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
