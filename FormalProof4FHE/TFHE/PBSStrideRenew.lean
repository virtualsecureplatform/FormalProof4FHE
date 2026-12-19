module
public import FormalProof4FHE.TFHE.PBSStrideKS
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Stride
open Triple.Dormant

variable (s : Setup stock) (t : Twiddles) (R : RingTape) (r : RowWords)
  (a : Tree) (i : Bool) (W : SwitchMasks)
local notation "S" => withRing s R

def tested :=
  Shiftable (record S t r a a W) ∧
    (inWindow s t R r a a i i W ∨ rootOK s t r R a W)

def miss := Aggregate.close s 48 (run S t r W a) i ∧
  ¬ Aggregate.close s 48 (run S t r W (.gate a a)) (Gate.nand.truth i i)

variable (c : Aggregate.Certificate)

theorem classify (hk : FitsKey joint s) (hd : c.limits.d = 48)
    (hm : miss s t R r a i W) (ht : tested s t R r a i W) :
    (Shiftable (record S t r a a W) ∧ roundingHere c s t a a i i R r W) ∨
      tails s t R r a i c W := by
  by_cases hr : roundingHere c s t a a i i R r W
  · exact Or.inl ⟨ht.1,hr⟩
  obtain ⟨hs,hg⟩ := not_or.mp hr
  right
  by_cases hn : inWindow s t R r a a i i W
  · have hi := Aggregate.weaken s hm.1
    have hm' : Aggregate.misses s t R r a a i i W c.limits.d := by
      rw [hd]
      exact ⟨hi,hi,hm.2⟩
    exact Or.inl ⟨ht.1,Aggregate.rotate s t R r a a i i W c hk hm'
      (fun he => hg ⟨hn,he⟩) hn⟩
  exact Or.inr ⟨ht.2.resolve_left hn,outside s t R r a i W hk hm.1 hs hn⟩

def paid (w : Sample) :=
  miss s t w.1 w.2.2 a i w.2.1 ∧ tested s t w.1 w.2.2 a i w.2.1

variable (rows : RowLaws stock)
theorem charge :
    1/2^45 + 511*(2/2^c.projectionBits + 9/2^63) +
      (511*(1/2^(c.rowBits+1)) + 1/2^43) ≤ 9*c.probability := by
  have h₁ : (0:ℝ) ≤ 2/2^c.projectionBits := by positivity
  have h₂ : (0:ℝ) ≤ 1/2^(c.rowBits+1) := by positivity
  unfold Aggregate.Certificate.probability
  linarith

theorem local_bound (hc : c.accepts) (hd : c.limits.d = 48) (hl : FitsKey c.limits s)
    (hk : FitsKey joint s) (ha : ActiveKey s) :
    (law rows).real (Set.ofPred (paid s t a i)) ≤ 9*c.probability := by
  have ht : (law rows).real {w | tails s t w.1 w.2.2 a i c w.2.1} ≤
      511*(1/2^(c.rowBits+1)) + 1/2^43 := by
    apply Gates.average _ _ (by positivity)
    exact fun U => tails_bound s t U a i rows c hc
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (rounding_free c s t a a i i rows hl ha) ht).trans (charge c)))
  exact fun w h => classify s t w.1 w.2.2 a i w.2.1 c hk hd h.1 h.2

end Stride
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
