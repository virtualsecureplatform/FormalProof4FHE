module
public import FormalProof4FHE.TFHE.PBSStrideBR
public import FormalProof4FHE.TFHE.PBSStrideGadget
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

def ks :=
  rootOK s t r R a W ∧ exceeds s (query S t r a a W) (budget stock) r

theorem outside (hk : FitsKey joint s) (hi : Aggregate.close s 48 (run S t r W a) i)
    (hs : ¬ large S t r a a W)
    (hn : ¬ inWindow s t R r a a i i W) :
    exceeds s (query S t r a a W) (budget stock) r := by
  let m := program s t R W hk (query S t r a a W)
  have h : Within (Native.phase s (query S t r a a W)) (Gate.nand.center i i) (2/48) := by
    have he := Native.gate_margin (d := 48) .nand hi hi
    rw [show Gate.nand.weight = 2 by rfl,Nat.cast_ofNat,Nat.cast_ofNat] at he
    exact he
  intro x hx hr
  apply le_of_not_gt
  intro he
  apply hn
  have ht : |∑ u, (current s t r a a R W).addr.term u| ≤ 1560/65536 := not_not.mp hs
  unfold inWindow
  rw [addr_eq s t R r a a W hk x hx hr] at ht ⊢
  exact address_near _ _ (m.toLookup admissible) admissible x h he ht

variable (rows : RowLaws stock)

theorem ks_bound :
    (dist rows).real {w | ks s t R w.2 a w.1} ≤ 1/2^43 := by
  let g := fun w : Vector × RowWords =>
    ∃ z, exceeds s (possibilities s t R w.2 a a true (w.1,w.1) z) (budget stock) w.2
  refine (compare_draw (rowDist rows) _ g ?_).trans ?_
  · intro x
    let P := fun y => exceeds s (Native.combine .nand y y) (budget stock) x
    refine (prev_bound s t x R a P).trans ?_
    apply Finset.expect_le_expect
    intro v _
    apply monoFlag
    rintro ⟨k,hk⟩
    exact ⟨(k,k),hk⟩
  apply Gates.average _ _ (by norm_num)
  intro v
  exact (Density.single_bound s t R a a true rows (by simp [Density.single])
    (v,v) budget_ok).trans (by norm_num)

variable (c : Aggregate.Certificate)
def tails (V : SwitchMasks) :=
  rotation s t R r a a i i c.reserve V ∨ ks s t R r a V

theorem tails_bound (hc : c.accepts) :
    (dist rows).real {w | tails s t R w.2 a i c w.1} ≤
      511*(1/2^(c.rowBits+1)) + 1/2^43 := by
  exact (measureReal_union_le _ _).trans (add_le_add (br_bound s t R a a i i c.reserve rows
    (bits := c.rowBits) hc) (ks_bound s t R a rows))

end Stride
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
