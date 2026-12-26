module
public import FormalProof4FHE.TFHE.PBSAddressPhase
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Address
open Triple.Dormant
/-- The last body rounding and integer division cost at most 16.5
units. The two incoming phases are each inside a radius of 1/d. -/
def level (d : ℕ) : ℝ := 1/8 - (16+1/2)/65536 - 2/d

def alert (d : ℕ) (y : Signal) :=
  ∀ j : ℤ, level d ≤ |read y.1 + decodeSum y.2 / 4096 + j|

def signal (s : Setup stock) (ct : Cipher) (W : SwitchMasks)
    (r : RowWords) (v : LowFields) : Signal :=
  (code (addr s (keyErrors r) ct W) (Native.phase s ct), encodeSum s.key v)

theorem contribution (s : Setup stock) :
    signedSum s.key (lowField s) = (∑ i, (s.address 0 0).term i) * 4096 := by
  rw [signedSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cost,z,field_eq,AddressData.term, show stock.lowBits = 16 by rfl,
    show (s.address 0 0).key = s.key by rfl]
  cases s.key i <;> norm_num <;> ring

theorem exact_terms (s : Setup stock) (ct : Cipher) (W : SwitchMasks) (r : RowWords) :
    decodeSum (signal s ct W r (fields (mask s (keyErrors r) ct W))).2 / 4096 =
      ∑ i, (addr s (keyErrors r) ct W).term i := by
  rw [signal,fields_eq]
  simp only [decode]
  change signedSum (loaded s ct W).key (lowField (loaded s ct W)) / 4096 = _
  rw [contribution,mul_div_cancel_right₀ _ (by norm_num)]
  simp only [addr,AddressData.term,AddressData.res,fixed_mask]
  rfl

theorem window {d : ℕ} (a : AddressData stock) (c : ℤ) (i j : Bool) (u : Fin 20161)
    (hc : Within c (Gate.nand.center i j) (2/d))
    (hu : decodeSum u / 4096 = ∑ m, a.term m)
    (ha : ¬ alert d (code a c,u)) : Near i j a.index := by
  obtain ⟨e,hm,he⟩ := hc
  obtain ⟨k,hk⟩ := word_phase a c
  obtain ⟨l,hl⟩ := Int.modEq_iff_add_fac.mp hm
  have hl' := congrArg (fun n : ℤ => (n:ℝ)) hl
  push_cast at hl'
  obtain ⟨z,hz⟩ := not_forall.mp ha
  change ¬ level d ≤ |read (code a c) + decodeSum u / 4096 + z| at hz
  rw [hu,not_le,level,abs_lt] at hz
  have ht : |modSwitchError a - ∑ m, a.term m| ≤ (16+1/2)/65536 := by
    simpa only [show stock.lowBits = 16 by rfl,show halfStep (16-11) = 16 by rfl,
      Nat.cast_ofNat,show (2:ℝ)^16 = 65536 by norm_num] using modSwitch_remainder a
  rw [abs_le] at ht
  rw [abs_lt] at he
  have hi := index_phase a (by decide +kernel)
  refine ⟨z+l-k,?_⟩
  rw [abs_lt]
  exact_mod_cast (show -((2:ℝ)^29) < (((a.index:ℝ) + 2048*((z:ℝ)+l-k))*2^21 - Gate.nand.center i j) ∧
    ((a.index:ℝ) + 2048*((z:ℝ)+l-k))*2^21 - Gate.nand.center i j < 2^29 by
    constructor <;> linarith only [hz,he,ht,hl',hk,hi])
end Circuit.Address
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
