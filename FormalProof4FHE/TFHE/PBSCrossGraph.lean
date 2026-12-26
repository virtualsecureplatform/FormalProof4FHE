module
public import FormalProof4FHE.TFHE.PBSCrossSpan
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cross
open Double Triple.Dormant Fiber Slide

set_option exponentiation.threshold 4096
variable {n : ℕ}

def bad (es : List (Edge n)) (m : MasksIn n) :=
  ∃ s ⊆ es.toFinset, s.Nonempty ∧ vanishes s 7 m

theorem bad_bound (es : List (Edge n)) (hs : sorted es.toFinset) :
    (𝔼 m, flag (bad es m)) ≤ 2^es.toFinset.card / 2^1144 := by
  let T := es.toFinset.powerset
  let P := fun (i : ↥T) (m : MasksIn n) => i.val.Nonempty ∧ vanishes i.val 7 m
  have hp (i : ↥T) : (𝔼 m, flag (P i m)) ≤ 1/2^1144 := by
    have he : i.val ⊆ es.toFinset := Finset.mem_powerset.mp i.property
    by_cases hn : i.val.Nonempty
    · exact (Finset.expect_le_expect fun m _ => monoFlag (fun h => h.2)).trans
        (one_relation _ (fun x h => hs x (he h)) hn)
    simp [P,hn]
  refine le_trans ?_ ((Four.sum_bound P hp).trans ?_)
  · apply Finset.expect_le_expect
    intro m _
    apply monoFlag
    rintro ⟨s,h₁,h₂,h₃⟩
    exact ⟨⟨s,Finset.mem_powerset.mpr h₁⟩,h₂,h₃⟩
  rw [Fintype.card_coe,show T.card = 2^es.toFinset.card from Finset.card_powerset _,
    Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem bound (es : List (Edge n)) (hs : sorted es.toFinset) (hn : es.length ≤ 1094) :
    (𝔼 m, flag (bad es m)) ≤ 1/2^50 := by
  refine (bad_bound es hs).trans ?_
  have hh := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
    ((List.toFinset_card_le es).trans hn)
  exact (div_le_div_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2^1144)).trans (by norm_num)

variable (s : Setup stock) (bits : Fin n → Bool) (e : Fin n → Word) (m : MasksIn n)

theorem actual (p : Edge n) (i : Suffix) (r : Fin 7) :
    bitRow (Layer.first s bits e p m) (lowSlot i r) = sampleBit r (col m i) p := by
  have he : Layer.rearWord (Layer.first s bits e p m) i ≡ valAt (col m i) p [ZMOD 2^32] :=
    (Layer.entry_nand _ _ _).trans (((Layer.entry_leaf s bits e p.1 m i).neg).sub
      (Layer.entry_leaf s bits e p.2 m i))
  refine Eq.trans ?_ (digit_congr r he)
  apply ZMod.val_injective
  apply Int.ofNat_inj.mp
  exact (slot_bit _ i r).trans (bit_val _ _).symm

theorem detect (es : List (Edge n)) (hn : es.Nodup)
    (h : ¬ History.independent (es.map fun p => Layer.first s bits e p m)) : bad es m := by
  obtain ⟨T,ht,he,hf⟩ := dependent _ _ hn h
  refine ⟨T,ht,he,fun r _ i => ?_⟩
  simpa only [actual,relation] using hf (lowSlot i r)

end Circuit.Cross
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
