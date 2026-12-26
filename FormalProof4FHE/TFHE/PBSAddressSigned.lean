module
public import FormalProof4FHE.TFHE.PBSAddressWeight
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Address
open Triple.Dormant
variable (t : Twiddles) (k : Secret) (R : RingTape) (ct : Cipher)
    (W : SwitchMasks) (x : Tape stock)
local notation "S" => withRing (secret k) R

include t in
/-- For every lift of the actual row words the phase code is the
key-switch error plus the signed deterministic residual modulo one. -/
theorem row_phase (hx : x none = 0) :
    SamePhase (ksValue S ct x +
        switchError ((loaded S ct W).input (Native.phase S ct) (words x)))
      (read (code (addr S (keyErrors (raw x)) ct W) (Native.phase S ct))) := by
  let z := loaded S ct W
  let m := z.run (backend t z) (Native.phase S ct) positive (Native.fixedInput admissible)
    admissible (bounded t z)
  obtain ⟨i,hi⟩ := (m.toLookup admissible).index admissible x
  rw [← index_phase _ (enoughBits admissible),NoiseModel.addressError] at hi
  rw [raw_eq x hx]
  refine SamePhase.trans ?_ (word_phase (m.noise.addr x) (Native.phase S ct))
  refine ⟨i,?_⟩
  change m.noise.ks.partialSum (ksTerms stock) x + switchError (m.noise.iks x) = _
  linarith only [hi]

variable (d : ℕ) (v : LowFields)
def cutoff := level d - radius k
def large (x : Tape stock) :=
  cutoff k d ≤ |ksValue S ct x + signedSum k.1 v / 4096|

include t in
theorem needed (hx : x none = 0)
    (ha : alert d (signal S ct W (raw x) v)) : large k R ct d v x := by
  obtain ⟨i,hi⟩ := row_phase t k R ct W x hx
  have hv := ha i
  simp only [signal,decode] at hv
  have hs := switch_le k ((loaded S ct W).input (Native.phase S ct) (words x))
    (fun _ => rfl) (fun _ => rfl)
  change level d ≤ |read (code (addr S (keyErrors (raw x)) ct W) (Native.phase S ct)) +
      signedSum k.1 v / 4096 + i| at hv
  rw [large,cutoff,sub_le_iff_le_add]
  refine hv.trans (le_trans ?_ (add_le_add le_rfl hs))
  rw [add_right_comm,← hi,add_right_comm]
  exact abs_add_le _ _
end Circuit.Address
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
