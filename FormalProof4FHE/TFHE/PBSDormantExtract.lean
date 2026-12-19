module
public import FormalProof4FHE.TFHE.PBSDormantRotate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
namespace Dormant

def suffix (i : Fin 8) : Suffix := ⟨393-i.val,by change _ < 394; omega⟩

theorem rear_extract (x : Stored) (i : Fin 8) :
    extractCipher x (some (rear (suffix i))) = BitVec.ofInt 32 (-x false (coord i)) := by
  rw [extractCipher,extract_eq,extractMask]
  have hr : (rear (suffix i)).val = 630 + (393-i.val) := rfl
  rw [dite_eq_right (show (rear (suffix i)).val ≠ 0 by omega)]
  congr 3
  apply Fin.ext
  simp only [coord,Fin.val_mk,hr]
  omega

def inactivePair (x y : Stored) := ¬ active (Native.combine .nand (extractCipher x) (extractCipher y))

theorem extracted_box (x y : Stored) (h : inactivePair x y) :
    box (160000 - 34*(stock.n:ℤ)) (x false + y false) := by
  intro i
  let c := Native.combine .nand (extractCipher x) (extractCipher y)
  let v := c (some (rear (suffix i)))
  have hr : v.toNat < 131072 ∨ 4294836224 ≤ v.toNat := inactive_range _ h (suffix i)
  have hv : v.toNat < 4294967296 := v.isLt
  have hm := combine_eq .nand (extractCipher x) (extractCipher y) (some (rear (suffix i)))
  change (v.toNat:ℤ) ≡ _ [ZMOD 2^32] at hm
  rw [rear_extract,rear_extract,Native.unsigned,Native.unsigned] at hm
  have he : (x false + y false) (coord i) ≡ (v.toNat:ℤ) [ZMOD 2^32] := by
    rw [Pi.add_apply]
    norm_num [Gate.form, Int.ModEq] at hm ⊢
    omega
  have hn : stock.n = 630 := rfl
  rcases hr with hr | hr
  · exact ⟨v.toNat,by rw [abs_le]; omega,he⟩
  · exact ⟨(v.toNat:ℤ) - 2^32,by rw [abs_le]; omega,he.trans (by rw [Int.ModEq]; omega)⟩

variable (p q : Trial)

def loses (R : RingTape) := inactivePair (p.state R stock.n) (q.state R stock.n)

theorem fixed_bound (hk : p.addr.key = q.addr.key)
    (h : (p = q ∧ p.started stock.n) ∨ ∃ k : RoundIdx, p.started k.val ∧ mismatch p q k) :
    (𝔼 R, flag (loses p q R)) ≤ 1/2^69 := by
  have ha : (𝔼 R, flag (allCancel p q R stock.n)) ≤ 1/2^70 := by
    rcases h with ⟨rfl,hs⟩|⟨k,hs,hm⟩
    · simp only [flag_false (self_impossible p _ hs),Fintype.expect_const]
      norm_num
    exact all_bound p q hk k hs hm
  have hh := add_le_add (hit_bound p q) ha
  rw [← Finset.expect_add_distrib] at hh
  refine le_trans ?_ (hh.trans (by norm_num))
  apply Finset.expect_le_expect
  intro R _
  apply flag_union
  intro hl
  exact or_iff_not_imp_left.mpr fun hn => rewind p q R hk hn stock.n le_rfl (extracted_box (p.state R stock.n) (q.state R stock.n) hl)

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (c : Child) (u : Prefix)
  (W : SwitchMasks)
def branchTrial := trial s t r (input s c u) W

theorem fixed_output (R : RingTape) :
    out (withRing s R) c u t r W =
    extractCipher ((branchTrial s t r c u W).state R stock.n) := by
  rw [extract_child]
  rfl
end Dormant
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
