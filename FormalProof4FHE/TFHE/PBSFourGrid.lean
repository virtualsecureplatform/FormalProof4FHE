module
public import FormalProof4FHE.TFHE.PBSFourDigits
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

abbrev FineIndex := Fin 1024
abbrev ShiftIndex := FineIndex × Pack

def start (x : ℤ) (l : FineIndex) : ℤ :=
  2*x + 256*l.val + 262144 * Tail.offset 2 7 + 131072 - 68

def tie (x : ℤ) (l : FineIndex) := 262008 ≤ start x l % 262144

theorem tie_unique (x : ℤ) (l k : FineIndex) (hl : tie x l) (hk : tie x k) : l = k := by
  apply Fin.ext
  unfold tie start at hl hk
  omega

theorem tie_mean (x : ℤ) : (𝔼 l, flag (tie x l)) ≤ 1/1024 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  have h : (∑ l, flag (tie x l)) ≤ 1 := by
    by_cases ht : ∃ l, tie x l
    · obtain ⟨l,hl⟩ := ht
      rw [Finset.sum_eq_single l,flag_true hl]
      · intro k _ hk
        exact flag_false fun h => hk (tie_unique _ _ _ h hl)
      simp
    simp [not_exists.mp ht]
  exact (div_le_div_of_nonneg_right h (by positivity)).trans (by norm_num)

def pushCell (a : ℤ) : Equiv.Perm Pack := Equiv.addLeft (a : Pack)

theorem cell_val (a : ℤ) (z : Pack) :
    ((pushCell a z).val:ℤ) = (a + z.val)%16384 := by
  change (((((a : Pack) + z).val : ℕ) : ℤ)) = _
  rw [Fin.val_add,Fin.val_intCast,Int.natCast_emod,Int.natCast_add,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  norm_num [Int.add_emod]

def shiftedWeight (x : ℤ) (u : ShiftIndex) :=
  weight (pushCell (start x u.1 / 262144) u.2) +
    flag (tie x u.1) * weight (pushCell (start x u.1 / 262144 + 1) u.2)

theorem weight_mean (x : ℤ) :
    (𝔼 u, shiftedWeight x u) ≤ (9/8:ℝ)^7 * (1025/1024) := by
  have he (a : ℤ) : (𝔼 z, weight (pushCell a z)) = (9/8:ℝ)^7 :=
    (Fintype.expect_equiv (pushCell a) _ weight (fun _ => rfl)).trans mean_weight
  rw [← Finset.univ_product_univ,Finset.expect_product]
  simp only [shiftedWeight,Finset.expect_add_distrib,← Finset.mul_expect,he,Fintype.expect_const,
    ← Finset.expect_mul]
  linarith [tie_mean x]

def amount (u : ShiftIndex) : ℤ := u.1.val + 1024*(u.2.val:ℤ)

theorem robust (x v w δ : ℤ) (l : FineIndex) (z : Pack) (hd : |δ| ≤ 34)
    (hv : v ≡ x + 128*amount (l,z) + δ [ZMOD 2^32])
    (hw : w ≡ 2*v [ZMOD 2^32]) :
    weight (bucket w) ≤ shiftedWeight x (l,z) := by
  have h : bucket w = pushCell (start x l / 262144) z ∨
      (tie x l ∧ bucket w = pushCell (start x l / 262144 + 1) z) := by
    have ha := cell_val (start x l / 262144) z
    have hb := cell_val (start x l / 262144 + 1) z
    rw [abs_le] at hd
    simp only [tie,start,Fin.ext_iff,bucket] at ha hb ⊢
    norm_num [Int.ModEq,amount] at hv hw
    omega
  simp only [shiftedWeight]
  rcases h with h|⟨ht,h⟩
  · rw [h]
    exact le_add_of_nonneg_right (mul_nonneg (flag_nonneg _) (weight_nonneg _))
  rw [h,flag_true ht,one_mul]
  exact le_add_of_nonneg_left (weight_nonneg _)

theorem check_tail :
    (((9/8:ℝ)^7 * (1025/1024))^394) ≤ (3/2:ℝ)^920 * (1/2^68) := by
  have h : ((9/8:ℚ)^7 * (1025/1024))^394 ≤ (3/2:ℚ)^920 * (1/2^68) := by decide +kernel
  have hh := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hh
  exact hh

end Circuit.Four
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
