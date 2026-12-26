module
public import FormalProof4FHE.TFHE.PBSGreedyPick
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Greedy
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
variable {n : ℕ} (cs : Fin n → Cipher) (j : Fin n)
set_option exponentiation.threshold 18000

variable (I : Finset (Fin n)) (m : ℕ)

variable (k l : Tuple n)

theorem same (hk : k ∈ Harmonic.residual (requests cs)) (hl : l ∈ Harmonic.residual (requests cs))
    (hm : m ≤ n) (h : ∀ i ∉ picked cs m, k i = l i) : k = l := by
  induction m with
  | zero => exact funext fun i => h i (by simp [picked])
  | succ m ih =>
    have hn : m < n := hm
    rw [succ cs m hn] at h
    split at h
    · rename_i hu
      let j : Fin n := ⟨m,hn⟩
      obtain ⟨d,hd,hi⟩ := hu
      have hz : Harmonic.dot (k-l) (requests cs d) = 0 := by
        rw [Harmonic.swap,Harmonic.diff,Harmonic.swap _ k,Harmonic.swap _ l,
          ((Harmonic.mem _ _).mp hk).2 d,((Harmonic.mem _ _).mp hl).2 d,sub_zero]
      have hj : k j = l j := by
        rw [Harmonic.dot,Finset.sum_eq_single j] at hz
        · rw [Pi.sub_apply,requests,hi,mul_one] at hz
          exact sub_eq_zero.mp hz
        · intro i _ hne
          by_cases hx : i ∈ picked cs m
          · rw [requests,hd _ (entry _ _ hx),mul_zero]
          rw [Pi.sub_apply,h i (by simpa only [Finset.mem_insert,not_or] using And.intro hne hx),
            sub_self,zero_mul]
        simp
      refine ih hn.le fun i hx => ?_
      by_cases he : i = j
      · rw [he,hj]
      exact h i (by simpa only [Finset.mem_insert,not_or] using And.intro he hx)
    exact ih hn.le h

def count (cs : Fin n → Cipher) := (picked cs n).card
def gaps (cs : Fin n → Cipher) := n - count cs

theorem outside : ((picked cs n)ᶜ : Finset (Fin n)).card = gaps cs := by
  rw [Finset.card_compl,Fintype.card_fin]
  rfl
end Circuit.Greedy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
