module
public import FormalProof4FHE.HasteBoots.WhirPacketMass

@[expose] public section
/-! An integer test for a finite sum of shared oracle log weights.
Scale by the largest footprint, including the empty family case. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLogCount
open InputIndexedOracle NativeTranscript ObservationReplay
open WhirPacketMass (weight)
noncomputable section

variable (s : Finset (List Observation))

def width := s.sup (fun t => (footprint t).card)
def count : ℕ := ∑ t ∈ s, 256 ^ (width s - (footprint t).card)

theorem scaled :
    (∑ t ∈ s, weight t) * (256 : ENNReal) ^ width s = (count s : ENNReal) := by
  rw [Finset.sum_mul,count,Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro t ht
  have le : (footprint t).card ≤ width s :=
    Finset.le_sup (f := fun l => (footprint l).card) ht
  have split : (256 : ENNReal) ^ width s =
      256 ^ (footprint t).card * 256 ^ (width s - (footprint t).card) := by
    rw [← pow_add,Nat.add_sub_of_le le]
  rw [split,weight,← mul_assoc,← mul_pow,ENNReal.inv_mul_cancel (by norm_num) (by finiteness),
    one_pow,one_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem threshold (bits : ℕ) :
    (∑ t ∈ s, weight t) ≤ 1 / (2 : ENNReal)^bits ↔ count s * 2^bits ≤ 256 ^ width s := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)),
    ← ENNReal.mul_le_mul_iff_left (by positivity : (256 : ENNReal) ^ width s ≠ 0)
      (by finiteness),mul_right_comm,scaled,one_mul]
  norm_cast

end
end FormalProof4FHE.HasteBoots.WhirHonestLogCount
