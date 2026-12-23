module
public import FormalProof4FHE.TFHE.PBSSieveReserve
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.AngleCount
open Triple.Dormant Double Fiber
/-- In a common execution, equal local digits from the same input
accumulator determine the entire next stored word. -/
theorem same_step (p q : Trial) (hc : Common p q) (k : RoundIdx)
    (x : Stored) (h : equalDigits p q k x x) (W : Block) :
    p.step k x W = q.step k x W := by
  funext b j
  have hd := exact_difference p q hc k x x h W b j
  rw [sub_self] at hd
  have hp : p.step k x W b j % 2^32 = p.step k x W b j := by
    rw [Trial.step,Primitive.advance,cmuxStep,store,Int.emod_emod]
  have hq : q.step k x W b j % 2^32 = q.step k x W b j := by
    rw [Trial.step,Primitive.advance,cmuxStep,store,Int.emod_emod]
  unfold Int.ModEq at hd
  omega

variable (s : Setup stock) (t : Twiddles) (r : RowWords)
    (i : Fin 2048) (q : Trial) (R : RingTape) (k : RoundIdx) (u : Vector)
local notation "p" => (fun v => refTrial s t r v i)
local notation "P" => (p u)

/-- All previous steps, including the initial cell, are unchanged
when the reference angle vector is varied from position n onwards. -/
theorem past (v : Vector) (n : ℕ) (hn : n ≤ stock.n)
    (h : ∀ a : RoundIdx, a.val < n → u a = v a) :
    (P).state R n = (p v).state R n := by
  induction n with
  | zero =>
    rw [Trial.state_zero,Trial.state_zero]
    exact start_eq _ _ rfl ((pilot_cell _ _ _ _ _ rfl).trans (pilot_cell _ _ _ _ _ rfl).symm)
  | succ n ih =>
    let a : RoundIdx := ⟨n,hn⟩
    have he : (P).state R a.val = (p v).state R a.val :=
      ih (by omega) (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rw [Trial.state_step _ _ a,Trial.state_step _ _ a,he]
    apply same_step _ _ (common_ref _ _ _ _ _ _ _)
    have hm : (P).addr.mask a = (p v).addr.mask a := by
      rw [show (P).addr.mask = lift u from pilot_mask s u i _,
        show (p v).addr.mask = lift v from pilot_mask s v i _]
      simp only [lift,h a (Nat.lt_succ_self n)]
    intro z
    simp only [digits,difference,hm]

end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
