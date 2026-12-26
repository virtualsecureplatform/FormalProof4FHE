module
public import FormalProof4FHE.TFHE.PBSTransportPairs
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Address
open Triple.Dormant
abbrev Residue := Fin (2^32)
abbrev LowFields := RoundIdx → Fin 32
abbrev Signal := Residue × Fin 20161

/-- Phase change in key switching, represented by one high word.
This includes narrowing, the actual digit choices and signed row errors. -/
def delta (a : AddressData stock) (c : ℤ) : ℤ :=
  (a.body - ∑ i, (if a.key i then (1:ℤ) else 0) * a.mask i) * 65536 - c

def code (a : AddressData stock) (c : ℤ) : Residue := (delta a c:ℤ)
def read (u : Residue) : ℝ := (u.val:ℝ)/2^32

theorem word_phase (a : AddressData stock) (c : ℤ) :
    SamePhase (a.phase - (c:ℝ)/2^32) (read (code a c)) := by
  have he : a.phase - (c:ℝ)/2^32 = (delta a c:ℝ)/2^32 := by
    unfold AddressData.phase delta
    rw [show stock.lowBits = 16 by rfl]
    push_cast
    ring
  rw [he]
  generalize hd : delta a c = z
  rw [code,hd,read]
  refine ⟨z / 2^32,?_⟩
  have hv : (((z:Residue).val):ℤ) = z % 2^32 := by
    rw [Fin.val_intCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    norm_num
  have ht := congrArg (fun w : ℤ => (w:ℝ)) (Int.emod_add_mul_ediv z ((2:ℤ)^32))
  rw [← hv] at ht
  push_cast at ht
  linarith only [ht]

/-- Retain the signed sum of the five discarded bits including every tie. -/
def total (k : BinaryKey) (v : LowFields) := ∑ i, z (k i) (v i)
def encodeSum (k : BinaryKey) (v : LowFields) : Fin 20161 := (total k v + 10080 : ℤ)
def decodeSum (u : Fin 20161) : ℝ := ((u.val:ℝ) - 10080) / 32

theorem small (b : Bool) (j : Fin 32) : |z b j| ≤ 16 := by
  unfold z
  split <;> norm_num [roundingError,halfStep,abs_le] <;> omega

theorem decode (k : BinaryKey) (v : LowFields) :
    decodeSum (encodeSum k v) = signedSum k v := by
  have h : |total k v| ≤ 10080 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => small (k i) (v i)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,show stock.n = 630 by rfl]
    norm_num
  rw [abs_le] at h
  have he : ((encodeSum k v).val:ℤ) = total k v + 10080 := by
    rw [encodeSum,Fin.val_intCast,Int.emod_eq_of_lt (by omega) (by norm_num;omega),
      Int.toNat_of_nonneg (by omega)]
  have ht := congrArg (fun z : ℤ => (z:ℝ)) he
  push_cast at ht
  simp only [decodeSum,ht,add_sub_cancel_right,total,Int.cast_sum,signedSum,cost,
    Finset.sum_div]
end Circuit.Address
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
