module
public import FormalProof4FHE.TFHE.PBSStarExtend
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Star
open Double Triple.Dormant Fiber Slide Cross
variable {n : ℕ}
set_option exponentiation.threshold 4096

def bad (es : List (Edge (n+1))) (m : MasksIn (n+1)) :=
  ∃ s ⊆ es.toFinset, touches s ∧ vanishes s 7 m

theorem bad_bound (x : RightMask) (es : List (Edge (n+1))) (hs : sorted es.toFinset)
    (hn : es.length ≤ 1083) : (𝔼 m, flag (bad es (prepend x m))) ≤ 1/2^61 := by
  let T := es.toFinset.powerset
  let P := fun (i : ↥T) (m : MasksIn n) => touches i.val ∧ vanishes i.val 7 (prepend x m)
  have hp (i : ↥T) : (𝔼 m, flag (P i m)) ≤ 1/2^1144 := by
    have he : i.val ⊆ es.toFinset := Finset.mem_powerset.mp i.property
    by_cases ht : touches i.val
    · exact (Finset.expect_le_expect fun m _ => monoFlag (fun h => h.2)).trans
        (Star.one_relation x _ (fun a h => hs a (he h)) ht)
    simp [P,ht]
  refine le_trans ?_ ((Four.sum_bound P hp).trans ?_)
  · apply Finset.expect_le_expect
    intro m _
    apply monoFlag
    rintro ⟨s,h₁,h₂,h₃⟩
    exact ⟨⟨s,Finset.mem_powerset.mpr h₁⟩,h₂,h₃⟩
  rw [Fintype.card_coe,show T.card = 2^es.toFinset.card from Finset.card_powerset _,
    Nat.cast_pow,Nat.cast_ofNat]
  have hh := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
    ((List.toFinset_card_le es).trans hn)
  exact (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 1/2^1144)).trans (by norm_num)

def extra (x : Cipher) : RightMask := (0,fun i => (x (some (rear i))).toFin)

variable (s : Setup stock) (bits : Fin n → Bool) (e : Fin n → Word) (x : Cipher) (m : MasksIn n)
def vertex : Fin (n+1) → Cipher := Fin.cons x (fun a => Layer.leaf s bits e a m)

def pair (p : Edge (n+1)) := Native.combine .nand (vertex s bits e x m p.1) (vertex s bits e x m p.2)

theorem entry (a : Fin (n+1)) (i : Suffix) :
    Layer.rearWord (vertex s bits e x m a) i ≡ col (prepend (extra x) m) i a [ZMOD 2^32] := by
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [vertex,col,prepend,Fin.cons_zero]
    exact Int.ModEq.refl _
  simp only [vertex,col,prepend,Fin.cons_succ]
  exact Layer.entry_leaf _ _ _ _ _ _

theorem actual (p : Edge (n+1)) (i : Suffix) (r : Fin 7) :
    bitRow (pair s bits e x m p) (lowSlot i r) = sampleBit r (col (prepend (extra x) m) i) p := by
  have he : Layer.rearWord (pair s bits e x m p) i ≡ valAt (col (prepend (extra x) m) i) p [ZMOD 2^32] :=
    (Layer.entry_nand _ _ _).trans (((entry s bits e x m p.1 i).neg).sub (entry s bits e x m p.2 i))
  refine Eq.trans ?_ (Cross.digit_congr r he)
  apply ZMod.val_injective
  apply Int.ofNat_inj.mp
  exact (slot_bit _ i r).trans (bit_val _ _).symm
end Circuit.Star
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
