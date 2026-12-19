module
public import FormalProof4FHE.TFHE.PBSDirectRow
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
variable (s : Setup stock)
def liftAt (v : Vector) : Option RoundIdx → ℤ
  | some i => (v i).val
  | none => ∑ i, selector (s.key i) * ((v i).val:ℤ)

theorem castLift (v : Vector) (k : Option RoundIdx) :
    (liftAt s v k : Z) = changeAt s v k := by
  have cast (z : Z) : ((z.val:ℤ):Z) = z := by
    apply Fin.ext
    rw [Fin.val_intCast,Int.emod_eq_of_lt (by omega) (by exact_mod_cast z.isLt),Int.toNat_natCast]
  cases k <;> simp only [liftAt,changeAt,Int.cast_sum,Int.cast_mul,cast]

theorem narrow_shift {a b z : ℤ} (h : b ≡ a + 65536*z [ZMOD 2^32]) :
    (nearest b 16 : Z) = (nearest a 16 : Z) + z := by
  rw [← Int.cast_add]
  apply Fin.ext
  rw [Fin.val_intCast,Fin.val_intCast]
  norm_num [nearest,halfStep,Int.ModEq] at h ⊢
  omega

structure Shift (a b : Cipher) (v : Vector) : Prop where
  rear_eq : ∀ i : Suffix, b (some (rear i)) = a (some (rear i))
  phase_eq : Native.phase s b ≡ Native.phase s a [ZMOD 2^32]
  front_eq : ∀ i : RoundIdx, ((b (some (front admissible i))).toNat:ℤ) ≡
    (a (some (front admissible i))).toNat + 65536 * ((v i).val:ℤ) [ZMOD 2^32]

variable {s} {a b : Cipher} {v : Vector} (h : Shift s a b v)
include h
theorem Shift.low (x : Errors stock) (W : SwitchMasks) (k : Option RoundIdx) :
    (lowInput ((loaded s b W).input (Native.phase s b) x) k : Z) =
    (lowInput ((loaded s a W).input (Native.phase s a) x) k : Z) + changeAt s v k := by
  rw [← castLift]
  cases k with
  | some i =>
    simp only [lowInput,dite_eq_left (show i.val < copied stock from i.isLt), Setup.input]
    exact narrow_shift (h.front_eq i)
  | none =>
    rw [lowInput,lowInput]
    apply narrow_shift
    simp only [Setup.input,loaded,loadCipher,key,h.rear_eq,liftAt]
    have hf : (∑ i : RoundIdx, selector (s.key i) * ((b (some (front admissible i))).toNat:ℤ)) ≡
        (∑ i : RoundIdx, selector (s.key i) * ((a (some (front admissible i))).toNat:ℤ)) +
        65536 * ∑ i, selector (s.key i) * ((v i).val:ℤ) [ZMOD 2^32] := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply sum_modEq
      intro i
      rw [mul_left_comm 65536,← mul_add]
      exact (h.front_eq i).mul_left _
    refine (Int.ModEq.trans (Int.emod_emod _ _) ?_).trans
      (Int.ModEq.add_right _ (Int.emod_emod _ _)).symm
    rw [add_assoc _ _ (65536 * _)]
    exact (((h.phase_eq.add_right _).add_right _).add hf)

theorem Shift.addr_shift (x : Errors stock) (W : SwitchMasks) (k : Option RoundIdx) :
    (addressWords (addr s x b W) k : Z) =
      (addressWords (addr s x a W) k : Z) + changeAt s v k := by
  rw [unfolded,unfolded,h.low]
  simp only [h.rear_eq,add_sub_right_comm]

theorem Shift.cancel (x : Errors stock) (W : SwitchMasks) (d : Direction) (u : Vector)
    (hv : v = fun i => -(coeff a d * u i)) :
    addr s x b (W + move d u) = addr s x a W := by
  have he (k : Option RoundIdx) : addressWords (addr s x b (W + move d u)) k =
      addressWords (addr s x a W) k := by
    have hc : changeAt s v k = -(coeff a d * changeAt s u k) := by
      rw [hv]
      cases k with
      | some => rfl
      | none => simp only [changeAt,Finset.mul_sum,mul_neg,Finset.sum_neg_distrib,
          mul_left_comm (coeff a d)]
    rw [← addr_val s x b (W + move d u),h.addr_shift,delta,hc,add_neg_cancel_right,addr_val]
  have hm : (addr s x b (W + move d u)).mask = (addr s x a W).mask :=
    funext fun i => he (some i)
  have hb : (addr s x b (W + move d u)).body = (addr s x a W).body := he none
  exact congrArg₂ (fun m b => AddressData.mk m s.key b) hm hb
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
