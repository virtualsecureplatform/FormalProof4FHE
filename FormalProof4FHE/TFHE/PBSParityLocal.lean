module
public import FormalProof4FHE.TFHE.PBSParityDigit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Pivot (Site Col Slot col parts total_size)
open Signed (marks Fingerprint)

theorem parity (s : Finset Slot) (d e : ℤ) (hd : -2 ≤ d ∧ d < 2)
    (he : -2 ≤ e ∧ e < 2) (h : code s d = code s e) (k : Slot) (hk : k ∈ s) :
    bit d k = bit e k := by
  have hn : s.Nonempty := ⟨k,hk⟩
  rw [code,code,dite_eq_left hn,dite_eq_left hn] at h
  split at h
  next hc =>
    have hf : hn.choose = k := Finset.card_le_one.mp hc.le _ hn.choose_spec _ hk
    rw [hf] at h
    have hu (a : ℤ) : (bit a k).val < 4 := (bit a k).val_lt
    have hv (a : ℤ) : (bit a k).val % 2 = 0 :=
      (by decide +kernel : ∀ a : Signed.Residue, (2*a).val % 2 = 0) _
    have hh := hu d
    have he' := hu e
    have hd₀ := hv d
    have he₀ := hv e
    split_ifs at h
    · rw [show d = e by omega]
    all_goals
      apply ZMod.val_injective
      omega
  rw [show d = e by omega]

theorem sign (s : Finset Slot) (d e : ℤ) (hd : -2 ≤ d ∧ d < 2)
    (he : -2 ≤ e ∧ e < 2) (h : code s d = code s e) : d = 1 ↔ e = 1 := by
  unfold code at h
  split at h
  next hs =>
    have hx : (bit d hs.choose).val < 4 := (bit d hs.choose).val_lt
    have hy : (bit e hs.choose).val < 4 := (bit e hs.choose).val_lt
    split_ifs at h <;> omega
  split_ifs at h <;> omega
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
