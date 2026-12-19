module
public import FormalProof4FHE.TFHE.PBSMergeRotation
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
variable (rows : RowLaws stock) (t : Twiddles) (z : Frame)
    (i : Bool) (d : ℕ)

def silent (a : Key) := ¬ active (follow t z a.1 a.2.1 a.2.2.2)

def alert (a : Key) :=
  ¬exceptional a.1 ∧ Aggregate.close (secret a.1) d (result t a z) i ∧
    ¬Aggregate.close (secret a.1) d (result t a (advanceState t a z)) (Gate.nand.truth i i)

theorem detect (hd : 42 ≤ d) (a : Key) (h : alert t z i d a) :
    silent t z a ∨ raised t z d a ∨ rotated t z i d a := by
  let s := secret a.1
  let R := a.2.1
  let W := a.2.2.1
  let r := a.2.2.2
  let S := withRing s R
  let c := result t a z
  let l := Tree.leaf c
  let x := Native.combine .nand c c
  by_cases ha : active x
  · right
    by_cases hw : inWindow s t R r l l i i W
    · right
      have hc : inside s c i := Radius.shrink (by decide : 0 < 42) hd h.2.1
      have hm : Aggregate.misses s t R r l l i i W d := by
        refine ⟨hc,hc,fun hg => h.2.2 ?_⟩
        rw [advanceState,← reconstruct]
        rw [run,nand_eq] at hg
        exact hg
      exact ⟨h.1,available x ha,hw,Coupled.rotate s t R r l l i i W d
        (not_not.mp (not_or.mp h.1).1) hm hw⟩
    left
    refine ⟨ha,?_⟩
    by_contra hn
    have he := Native.gate_margin (d := d) .nand h.2.1 h.2.1
    rw [show Gate.nand.weight = 2 by rfl,Nat.cast_ofNat] at he
    exact hw (Address.window (addr S (keyErrors r) x W) (Native.phase S x) i i _
      he (Address.exact_terms S x W r) hn)
  exact Or.inl ha

def base (d : ℕ) := Address.bill d + Dense.bill d

theorem active_bound (hd : 42 ≤ d) :
    (keys rows).real (Set.ofPred (alert t z i d)) ≤
      (keys rows).real (Set.ofPred (silent t z)) + base d := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl
      ((measureReal_union_le _ _).trans (add_le_add (address rows t z d) (rotation rows t z i d)))))
  exact fun a h => detect t z i d hd a h
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
