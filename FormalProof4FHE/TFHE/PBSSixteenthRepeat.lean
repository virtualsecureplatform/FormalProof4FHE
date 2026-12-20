module
public import FormalProof4FHE.TFHE.PBSSixteenthSize
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sixteenth
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Quarter (low gain scale)
variable {n : ℕ}
set_option exponentiation.threshold 18000

variable (cs : Fin n → Cipher) (q : Tuple n)

theorem repeated (d : ℕ) (hd : d ≤ 4)
    (h : 923 ≤ (Eighth.activeSet q).card) (hg : Quarter.grid d q) : OctSum.repeated q := by
  let b := fun i => Quarter.index d (q i)
  let B := fun u => (Eighth.activeSet q).filter fun i => b i = u
  by_contra hn
  have hc (u : Fin (2^d)) : (B u).card ≤ 30 := by
    rcases (B u).eq_empty_or_nonempty with he|⟨i,hi⟩
    · simp [he]
    have hi' := Finset.mem_filter.mp hi
    have hu : B u ⊆ Letters.places q (q i) := by
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Quarter.recover d _ _ (hg j) (hg i) (hj'.2.trans hi'.2.symm)⟩
    refine (Finset.card_le_card hu).trans (Nat.le_of_not_gt ?_)
    exact fun hv => hn ⟨q i,(Finset.mem_filter.mp hi'.1).2,hv⟩
  have he : (Eighth.activeSet q).card = ∑ u, (B u).card := by
    have hh := Finset.sum_fiberwise (Eighth.activeSet q) b (fun _ => (1:ℕ))
    simpa only [Finset.sum_const,smul_eq_mul,mul_one,B] using hh.symm
  have hh := he.trans_le (Finset.sum_le_sum fun u _ => hc u)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hh
  have hu := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hd
  omega
end Circuit.Sixteenth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
