module
public import FormalProof4FHE.TFHE.PBSFourGrid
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

/-- All 394 suffix coordinates of a negacyclic extraction. -/
def idx (i : Suffix) : Index :=
  ⟨394-i.val,by have : i.val < 394 := i.isLt; omega⟩

def offsetsFor (u : Suffix → ShiftIndex) : Poly :=
  fun j => amount (u ⟨(394-j.val)%394,by change _ < 394; omega⟩)

theorem offsets_at (u : Suffix → ShiftIndex) (i : Suffix) :
    offsetsFor u (idx i) = amount (u i) := by
  have hi : i.val < 394 := i.isLt
  have he : (⟨(394-(idx i).val)%394,by change _ < 394;omega⟩ : Suffix) = i := by
    apply Fin.ext
    simp only [idx,Fin.val_mk]
    omega
  rw [offsetsFor,he]

theorem extracted (x : Stored) (i : Suffix) :
    ((doubled x (some (rear i))).toNat:ℤ) ≡ 2*x false (idx i) [ZMOD 2^32] := by
  have hr : extractCipher x (some (rear i)) = BitVec.ofInt 32 (-x false (idx i)) := by
    rw [extractCipher,extract_eq,extractMask]
    have h : (rear i).val = 630 + i.val := rfl
    rw [dite_eq_right (show (rear i).val ≠ 0 by omega)]
    congr 3
    apply Fin.ext
    simp only [idx,Fin.val_mk,h]
    omega
  have hm := combine_eq .nand (extractCipher x) (extractCipher x) (some (rear i))
  change ((doubled x (some (rear i))).toNat:ℤ) ≡ _ [ZMOD 2^32] at hm
  rw [hr,Native.unsigned] at hm
  norm_num [Gate.form,Int.ModEq] at hm ⊢
  omega

def sparse (c : Cipher) := 920 ≤ zeroCount c

theorem sparse_bound {α : Type} [Fintype α] [Nonempty α] {f : α → Stored}
    (h : Spreads (fun x => f x false)) :
    (𝔼 a, flag (sparse (doubled (f a)))) ≤ 1/2^68 := by
  obtain ⟨g,hg⟩ := h
  choose e he using fun u => hg (offsetsFor u)
  apply perm_bound _ e
  intro a
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (3/2:ℝ)^920)
  rw [Finset.mul_expect]
  refine le_trans (b := 𝔼 y : Suffix → ShiftIndex,
    ∏ i, shiftedWeight (g a (idx i)) (y i)) ?_ ?_
  · apply Finset.expect_le_expect
    intro y _
    let c := doubled (f (e y a))
    refine le_trans (b := (3/2:ℝ)^zeroCount c) ?_ ?_
    · by_cases hs : sparse c
      · rw [flag_true hs,mul_one]
        exact pow_le_pow_right₀ (by norm_num) hs
      rw [flag_false hs,mul_zero]
      positivity
    rw [count_weight]
    apply Finset.prod_le_prod₀ (fun i _ => weight_nonneg _)
    intro i _
    obtain ⟨δ,hδ,hv⟩ := he y a (idx i)
    rw [offsets_at] at hv
    exact robust _ _ _ _ (y i).1 (y i).2 hδ hv (extracted _ i)
  rw [product_mean (fun i : Suffix => shiftedWeight (g a (idx i)))]
  refine le_trans ?_ check_tail
  refine (Finset.prod_le_prod₀ ?_ (fun i _ => weight_mean (g a (idx i)))).trans ?_
  · intro i _
    exact Finset.expect_nonneg fun _ _ => add_nonneg (weight_nonneg _)
      (mul_nonneg (flag_nonneg _) (weight_nonneg _))
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact le_rfl

variable (p : Trial)

theorem step_spread (i : RoundIdx) (x : Stored) (h : Live p.addr i x) :
    Spreads (fun W => p.step i x W false) := by
  obtain ⟨z,j,hj⟩ := h
  have hb : |digits p.addr i x z j| ≤ 64 := by
    have hu := digits_small p.addr i x z j
    rw [show maxDigit stock = 32 by decide +kernel] at hu
    exact (show |digits p.addr i x z j| ≤ 32 by exact_mod_cast hu).trans (by decide)
  refine ⟨ideal p.addr i x,fun target => ?_⟩
  obtain ⟨u,hu⟩ := pair_image _ _ hj hb target
  refine ⟨moveRow z u,fun W k => ?_⟩
  obtain ⟨e,he,ce⟩ := advance_mask p.t p.s p.x p.addr i x (moveRow z u W)
  refine ⟨e k,(he k).trans (by decide),(ce k).trans ?_⟩
  simp only [Pi.add_apply]
  apply Int.ModEq.add_right
  exact (move_ideal p.addr i x z u W k).trans ((hu k).add_left _)

end Circuit.Four
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
