module
public import FormalProof4FHE.TFHE.PBSThirdChain
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Four
open Double
open Triple.Dormant

abbrev Pack := Fin 16384
abbrev RowNo := Fin 7

/-- The seven base-four fields in the shifted 14-bit word. -/
def fieldsOf (z : Pack) (r : RowNo) : Fin 4 :=
  ⟨z.val / 4^r.val % 4,by omega⟩

theorem fields_bijective : Function.Bijective fieldsOf := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y he
    have h (r : RowNo) : x.val / 4^r.val % 4 = y.val / 4^r.val % 4 :=
      congrArg Fin.val (congrFun he r)
    apply Fin.ext
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have h6 := h 6
    norm_num [RowNo] at h0 h1 h2 h3 h4 h5 h6
    omega
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  decide

def fieldsEq : Pack ≃ (RowNo → Fin 4) := Equiv.ofBijective fieldsOf fields_bijective

def zeroAt (d : Fin 4) : ℕ := if d = 2 then 1 else 0

def zeros (z : Pack) : ℕ := ∑ r, zeroAt (fieldsOf z r)

def weight (z : Pack) : ℝ := (3/2:ℝ) ^ zeros z

theorem weight_nonneg (z : Pack) : 0 ≤ weight z := by unfold weight; positivity

theorem product_mean {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (f : ι → α → ℝ) :
    (𝔼 y : ι → α, ∏ i, f i (y i)) = ∏ i, 𝔼 u, f i u := by
  simp only [Fintype.expect_eq_sum_div_card,Finset.prod_div_distrib,Fintype.prod_sum,
    Finset.prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow]

theorem mean_weight : (𝔼 z, weight z) = (9/8:ℝ)^7 := by
  let f := fun (_ : RowNo) (d : Fin 4) => (3/2:ℝ)^zeroAt d
  have h (i : RowNo) : (𝔼 d, f i d) = 9/8 := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
    norm_num [Fin.sum_univ_succ,f,zeroAt]
  refine (Fintype.expect_equiv fieldsEq weight
    (fun u => ∏ i, f i (u i)) ?_).trans ?_
  · intro z
    simp only [weight,zeros,f,Finset.prod_pow_eq_pow_sum]
    rfl
  rw [product_mean]
  simp only [h,Finset.prod_const,Finset.card_univ,RowNo,Fintype.card_fin]

def bucket (w : ℤ) : Pack :=
  ⟨(((w + 262144 * Tail.offset 2 7 + 131072) % 4294967296) / 262144).toNat,by omega⟩
def zeroDigit (c : Cipher) (i : Suffix) (r : RowNo) : ℕ :=
  if Direct.digit i r c = 0 then 1 else 0
def zeroCount (c : Cipher) := ∑ i, ∑ r, zeroDigit c i r

theorem field_eq (w : ℤ) (r : RowNo) :
    ksDigit stock w r = ((fieldsOf (bucket w) r).val:ℤ) - 2 := by
  simp only [ksDigit,signedDigit,Tail.digit,
    show stock.ksBits = 2 by rfl,show stock.ksRows = 7 by rfl,fieldsOf,bucket]
  fin_cases r <;> norm_num [halfStep] <;> omega

theorem zero_eq (c : Cipher) (i : Suffix) (r : RowNo) :
    zeroDigit c i r = zeroAt (fieldsOf (bucket (c (some (rear i))).toNat) r) := by
  erw [zeroDigit,Direct.digit,field_eq,zeroAt]
  split_ifs <;> first | rfl | omega

theorem count_weight (c : Cipher) :
    (3/2:ℝ) ^ zeroCount c = ∏ i : Suffix, weight (bucket (c (some (rear i))).toNat) := by
  simp only [zeroCount,zero_eq,weight,zeros,Finset.prod_pow_eq_pow_sum]

end Circuit.Four
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
