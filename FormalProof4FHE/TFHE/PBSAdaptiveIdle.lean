module
public import FormalProof4FHE.TFHE.PBSAdaptiveMargin
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
variable (t : Twiddles) (reuse i j k l : Bool) (v : Sample)

theorem inactive_zero (s : Setup stock) (c : Cipher) (h : ¬ active c)
    (x : Tape stock) (hx : x none = 0) : ksValue s c x = 0 := by
  let z := loaded s c 0
  have hz (i : ℕ) (hi : i < ksTerms stock) : z.switchDigit i = 0 := by
    rw [Setup.switchDigit,dite_eq_left hi]
    let u := (finProdFinEquiv (m := switched stock) (n := stock.ksRows)).symm ⟨i,hi⟩
    exact of_not_not fun hn => h ⟨u.1,u.2,hn⟩
  unfold ksValue running rowSum
  rw [Finset.sum_eq_zero]
  · change quantize 32 (x none) + 0 = 0
    simp [hx,quantize]
  intro i hi
  change -(digitSign (z.switchDigit i):ℝ) * _ = 0
  rw [hz i (Finset.mem_range.mp hi)]
  simp [digitSign]

def liftRows (r : RowWords) : Tape stock
  | none => 0
  | some u => (((r u).val:ℤ):ℝ) / 2^(precision stock (some u))

theorem liftRows_eq (r : RowWords) : raw (liftRows r) = r := by
  funext i
  simp only [raw,liftRows,grid_word]
  apply Fin.ext
  apply Int.ofNat_injective
  exact (Native.unsigned _ _).trans (Int.emod_eq_of_lt (by omega) (by exact_mod_cast (r i).isLt))

theorem no_idle_ks (h : ¬ enabled t reuse i j k l v) : ¬ ksLarge t reuse i j k l v := by
  rintro ⟨hk,hb⟩
  let y := wires t reuse i j k l v
  have he := hb (liftRows v.2.1) rfl (liftRows_eq _)
  change 1/8 - (Wide.budget stock:ℝ) ≤
    |ksValue (setup v.1.1) (Native.combine .nand y.1 y.2) (liftRows v.2.1)| at he
  rw [inactive_zero _ (Native.combine .nand y.1 y.2) h (liftRows v.2.1) rfl,abs_zero] at he
  have hd : Wide.budget stock < 1/8 := by decide +kernel
  have ht := (Rat.cast_lt (K := ℝ)).mpr hd
  push_cast at ht
  exact (not_lt_of_ge he) (sub_pos.mpr ht)

end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
