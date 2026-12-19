module
public import FormalProof4FHE.TFHE.PBSTripleBudget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory

/-- Reference execution for a fixed low mask and initial rotation. This
setup is only used in the probability proof, never in the circuit. -/
def pilot (s : Setup stock) (v : Vector) : Setup stock :=
  {s with prefixMask := fun i => 65536 * lift v i, suffixMask := fun _ => 0}

def adjustBody (v : Vector) := (∑ i : RoundIdx, roundingError (lift v i) 5 : ℤ).tdiv 2

def center (s : Setup stock) (v : Vector) (j : Fin 2048) :=
  65536 * (adjustBody v - 32 * (j.val:ℤ)) -
    ∑ i, (pilot s v).prefixKey i * (pilot s v).prefixMask i

variable (s : Setup stock) (v : Vector) (j : Fin 2048) (x : Errors stock)

theorem unchanged (k : Option RoundIdx) (n : ℕ) (hn : n ≤ switched stock) :
    (pilot s v).switchedState (center s v j) x n k % 65536 =
      lowInput ((pilot s v).input (center s v j) x) k % 65536 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : n < switched stock := hn
    have hz : ∀ r, ksDigit stock 0 r = 0 := by decide +kernel
    unfold Setup.switchedState at *
    rw [states,dite_eq_left h,switchUpdate,show stock.lowBits = 16 by rfl]
    simp only [show ∀ i, (pilot s v).suffixMask i = 0 from fun _ => rfl,hz,
      show digitSign 0 = 0 by rfl,zero_mul,Finset.sum_const_zero,sub_zero,
      show (2:ℤ)^16 = 65536 by rfl,Int.emod_emod]
    exact ih h.le

theorem initial (k : Option RoundIdx) :
    addressWords ((pilot s v).address (center s v j) x) k =
      lowInput ((pilot s v).input (center s v j) x) k % 65536 := by
  refine Eq.trans ?_ (unchanged s v j x k _ le_rfl)
  have ha : addressWords ((pilot s v).address (center s v j) x) k =
      (pilot s v).switchedState (center s v j) x (switched stock) k := by cases k <;> rfl
  rw [ha]
  have hs : switched stock = 393+1 := by rfl
  rw [hs]
  unfold Setup.switchedState
  rw [states,dite_eq_left (show 393 < switched stock by decide +kernel)]
  exact (Int.emod_emod _ _).symm

theorem pilot_mask : ((pilot s v).address (center s v j) x).mask = lift v := by
  funext i
  have h := initial s v j x (some i)
  rw [lowInput,dite_eq_left (show i.val < copied stock from i.isLt)] at h
  refine h.trans ?_
  change nearest (65536 * ((v i).val:ℤ)) 16 % 65536 = ((v i).val:ℤ)
  norm_num [nearest,halfStep]
  omega

def reference (t : Twiddles) : Trial := ⟨t,pilot s v,center s v j,x,positive⟩

theorem pilot_cell (t : Twiddles) (hx : x none = 0) : cell (reference s v j x t) = j := by
  have hb : ((pilot s v).address (center s v j) x).body =
      (adjustBody v - 32 * (j.val:ℤ)) % 65536 := by
    refine (initial s v j x none).trans ?_
    simp only [lowInput,Setup.input,hx,center,show ∀ i, (pilot s v).suffixMask i = 0 from fun _ => rfl,
      mul_zero,Finset.sum_const_zero,add_zero,sub_add_cancel,show 32-stock.lowBits = 16 by rfl]
    norm_num [nearest,halfStep]
    omega
  have hc : ((pilot s v).address (center s v j) x).correction.tdiv 2 = adjustBody v := by
    simp only [AddressData.correction,AddressData.res,pilot_mask,adjustBody,show stock.lowBits-11 = 5 by rfl]
  apply Fin.ext
  simp only [cell,reference,Trial.addr,hb,hc,Fin.val_intCast]
  norm_num [nearest,halfStep]
  omega
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
