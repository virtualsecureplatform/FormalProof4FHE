module
public import FormalProof4FHE.TFHE.PBSTaperScale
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
open Signed (nudge shiftPerm)
variable (os : List Op) (p o : Op)
local notation "N" => (p::os)
local notation "M" => (os.length+1)

def add (cs : List Cipher) (x : Cipher) :=
  Real.sqrt (weight k (height cs)) *
    flag (a ≤ cs.length ∧ Priority.ready cs ∧ stall 2662 cs x)

theorem add_nn (cs : List Cipher) (x : Cipher) : 0 ≤ add a k cs x :=
  mul_nonneg (Real.sqrt_nonneg _) (flag_nonneg _)

def term (os : List Op) (o : Op) (w : Sample) :=
  add a k (prior s t input w os) (request s t input w os o)

theorem local_bound (h : readsLast o) (W : SwitchMasks) :
    (𝔼 u, term a k s t input N o (nudge s t input os p (R,W,r) (Stride.coarse u))) ≤
      Cascade.fee k s t r R M o := by
  let e := height ((C) W N)
  have he : e ≤ M := by
    have ht : (height ((C) W N)) ≤ ((C) W N).length := by
      rw [←(Priority.valid _).2.1]
      exact Nat.le_add_right _ _
    exact ht.trans_eq (prior_length s t input (R,W,r) N)
  simp only [term,add,Priority.frozen]
  rw [←Finset.mul_expect]
  by_cases hh : e ≤ 2662
  · refine le_trans ?_ (normalize k s t r R o he hh)
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (Bundle.per_table s t input os p o r R e h W))
      (Real.sqrt_nonneg _)
    apply Finset.expect_le_expect
    intro u _
    rw [Priority.fires,Priority.frozen]
    exact monoFlag fun h' => ⟨h'.2.1,le_rfl,h'.2.2.2⟩
  simp only [stall,show ¬height ((C) W N) ≤ 2662 from hh,false_and,and_false,
    flag_false not_false,Fintype.expect_const,mul_zero]
  exact Cascade.fee_nn _ _ _ _ _ _ _
end Circuit.Taper
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
