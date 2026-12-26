module
public import FormalProof4FHE.TFHE.PBSCompensatedLimit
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
open Margin (mask_column)
def digitSize (a : AddressData stock) (i : RoundIdx) (old : Stored) :=
  size (digits a i old)
def span (a : AddressData stock) (i : RoundIdx) (old : Stored) : ℤ :=
  2 * (envelope (digits a i old):ℤ)

theorem adapt (t : Twiddles) (s : Setup stock) (x : Errors stock)
    (a : AddressData stock) (i : RoundIdx) (old : Stored) (W : Block)
    (h : ¬large (Margin.delta a i) W) (j : Index) :
    |(Precise.numerical t s).cmux i a old
      ((Precise.numerical t s).generated i (blockAt s x i W)) false j| ≤
      (envelope (digits a i old):ℤ) := by
  have he := Spectral.cmux t i a old ((Precise.numerical t s).generated i (blockAt s x i W)) j
  rw [mask_column] at he
  exact Compensated.bound _ _ (le_of_not_gt h) _ he

private theorem product_mask (s : Setup stock) (x : Errors stock)
    (a : AddressData stock) (i : RoundIdx) (old : Stored) (W : Block) (j : Index) :
    product (decompose stock.bgBits stock.levels (difference a i old))
      (fun b r => Words.extend (blockAt s x i W b r)) false j.val =
      ∑ z, mulPoly (digits a i old z) (rowMask W z) j := by
  rw [Fintype.sum_prod_type]
  simp only [mulPoly_apply, convolution, value, digits, rowMask, product, Words.extend,
    blockAt, encryptZero, Bool.false_eq_true, ite_false]

theorem advance_mask (t : Twiddles) (s : Setup stock) (x : Errors stock)
    (a : AddressData stock) (i : RoundIdx) (old : Stored) (W : Block)
    (h : ¬large (Margin.delta a i) W) :
    ∃ e : Poly, (∀ j, |e j| ≤ (envelope (digits a i old):ℤ)) ∧
      Congr (advance t s x a i old W false) (Primitive.ideal a i old W + e) := by
  let n := Precise.numerical t s
  let rows := blockAt s x i W
  refine ⟨n.cmux i a old (n.generated i rows) false, fun j => ?_, ?_⟩
  · exact adapt t s x a i old W h j
  · intro j
    have he : backend t s i a old (blockAt s x i W) false j =
        n.cmux i a old (n.generated i rows) false j := by
      change n.backend _ _ _ _ _ _ = _
      simp [Numerical.backend, Words.contribution, product, Words.extend, bodies]
      rfl
    unfold advance cmuxStep
    simp only [store, update, product_add, Pi.add_apply, extend_at, product_mask,
      he, Primitive.ideal]
    exact Int.emod_emod _ _
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
