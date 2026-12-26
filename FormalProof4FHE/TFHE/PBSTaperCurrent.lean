module
public import FormalProof4FHE.TFHE.PBSTaperDebit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Taper
open Double Triple.Dormant Fiber Priority
variable (a k : ℕ) (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (r : RowWords)
    (R : RingTape)
open Cascade (route stall)
local notation "C" => fun W => prior s t input (R,W,r)
open Cascade (shrink)
variable {b : ℝ} (hb : 0 < b) (hu : b ≤ 1)
open scoped Classical
open Signed (nudge shiftPerm)
variable (os : List Op) (p o : Op) (w : Sample)
local notation "N" => (p::os)
local notation "M" => (os.length+1)
local notation "F" => Priority.rate s t r (Priority.reuse o) (spanSize (k+1) M)
local notation "P" => potential k s t input

include hb hu in
theorem current (hk : k < 2662) (h : readsLast o) (W : SwitchMasks) :
    (𝔼 u, (P (o::N)) b (nudge s t input os p (R,W,r) (Stride.coarse u))) ≤
      (P N) (nextShare b) (R,W,r) + perStep b (F R) := by
  let w : Sample := (R,W,r)
  let j := height (prior s t input w N)
  by_cases he : Signed.clear t s input w N ∧ k+1 ≤ j
  · have hh := Cascade.current (k+1) s t input r R os p o hk h W
    have hf : Cascade.factor (k+1) s t input N (R,W,r) = shrink (k+1) j := by
      rw [Cascade.factor,flag_true he.1,one_mul]
    rw [hf] at hh
    have hg : (P N) (nextShare b) (R,W,r) = cap k (nextShare b) j :=
      ite_eq_left he.1
    rw [hg]
    refine le_trans ?_ ((add_le_add le_rfl hh).trans (debit k hb j he.2 _))
    rw [←Fintype.expect_const (ι:=Vector) (cap k b j),←Finset.expect_add_distrib]
    apply Finset.expect_le_expect
    intro u _
    have hm := Priority.frozen s t input os p w (Stride.coarse u)
    have hz := Cascade.preserved s t input N hm.symm he.1
    have hl := advance k s t input hb hu N o _ hz (by rw [hm];exact he.2)
    rwa [hm] at hl
  have hg : (P N) (nextShare b) (R,W,r) = 1 := by
    unfold potential
    split
    · rename_i hc
      exact ite_eq_left (Nat.le_of_not_gt fun hh => he ⟨hc,hh⟩)
    rfl
  rw [hg]
  exact Finset.expect_le Finset.univ_nonempty fun _ _ =>
    (upper _ _ _ _ hb hu _ _).trans (le_add_of_nonneg_right (step_nn hb _))
end Circuit.Taper
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
