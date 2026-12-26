module
public import FormalProof4FHE.TFHE.PBSTaperExpectation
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
variable (us ys : List Op)

def missed (os : List Op) :=
  𝔼 R, 𝔼 W, flag (¬Signed.clear t s input (R,W,r) os)

def bill (a k l : ℕ) := setupCost a k l + rest k

include hb in
theorem begin_bound (ha : 1 ≤ a) (hk : k < 2662) (hl : 2662+a+2 ≤ os.length)
    (hs : route a os) :
    estimate k s t input r os b ≤ missed s t input r os + bill a k os.length := by
  refine (Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun W _ =>
    initial k s t input hb os (R,W,r) hk).trans ?_
  simp only [Finset.expect_add_distrib,Fintype.expect_const]
  rw [add_assoc]
  exact add_le_add le_rfl (add_le_add (opening a k s t input r os ha (by omega) hl hs) le_rfl)

include hb hu in
theorem follow (ha : 1 ≤ a) (hk : k < 2662) (hl : 2662+a+2 ≤ us.length)
    (hs : route a (ys++us)) :
    estimate k s t input r (ys++us) b ≤
      missed s t input r us + bill a k us.length + tailCost k (ys++us).length b := by
  induction ys generalizing b with
  | nil =>
    refine (begin_bound a k s t input r hb us ha hk hl hs).trans ?_
    exact le_add_of_nonneg_right (tail_nn _ hb _)
  | cons o ys ih =>
    have hx : 1 ≤ (ys++us).length := by rw [List.length_append];omega
    have hz : readsLast o := hs.2.resolve_left (by change ¬(ys++us).length < a; rw [List.length_append];omega)
    have ht := ih (positive hb) (small hu) hs.1
    rw [List.cons_append,List.length_cons,←combine k hb _ hx,←add_assoc]
    refine le_trans ?_ (add_le_add ht le_rfl)
    generalize he : ys++us = l at hx ⊢
    cases l with
    | nil => simp at hx
    | cons p os => exact step k s t input r hb hu os p o hk hz
end Circuit.Taper
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
