module
public import FormalProof4FHE.TFHE.PBSEdgeSignal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Edge
open Triple.Dormant Double Fiber
def start (a : AddressData stock) := -nearest (a.body - a.correction.tdiv 2) (stock.lowBits-11)

theorem form (a : AddressData stock) (i : RoundIdx) (j : Index) :
    difference a i (firstAcc positive a) true j ≡
      delta (start a) (angle a i) j.val * 2^29 [ZMOD 2^32] := by
  have he : Congr (firstAcc positive a true) (rot (start a) (table positive true)) :=
    fun _ => Int.emod_emod _ _
  rw [diff_eq]
  refine (Int.ModEq.trans (Int.emod_emod _ _) (he.shifted _ j)).trans ?_
  rw [shiftDiff_apply,rot_rot,Pi.sub_apply,rot_apply,rot_apply,delta]
  simp only [value,table,positive,encodeWord,ite_true,sub_mul]
  exact Int.ModEq.refl _

theorem small_delta (r m j : ℤ) : |delta r m j| ≤ 2 := by
  unfold delta sign
  rw [abs_le]
  split_ifs <;> omega

theorem unambiguous {x y a c : ℤ} (ha : |a| ≤ 2) (hc : |c| ≤ 2)
    (hx : x ≡ a * 2^29 [ZMOD 2^32]) (hy : y ≡ c * 2^29 [ZMOD 2^32])
    (h : expandedWord x 6 3 = expandedWord y 6 3) : a = c := by
  have ht := (round_small x).add (round_small y).neg
  rw [h,←sub_eq_add_neg,sub_sub_sub_cancel_right] at ht
  obtain ⟨u,hu,he⟩ := ht
  have hs := (hx.sub hy).symm.trans he
  norm_num [Int.ModEq,abs_le] at ha hc hu hs
  omega

theorem first_digits (p q : Trial) (i : RoundIdx)
    (h : equalDigits p q i (firstAcc positive p.addr) (firstAcc positive q.addr)) :
    angle p.addr i % 1024 = 0 ∨ (angle p.addr i - angle q.addr i) % 1024 = 0 ∨
      (angle p.addr i + angle q.addr i) % 1024 = 0 := by
  apply orientation (r := start p.addr) (s := start q.addr)
  intro j
  refine unambiguous (small_delta _ _ _) (small_delta _ _ _) (form p.addr i j) (form q.addr i j) ?_
  rw [←signedDigit_sum,←signedDigit_sum]
  refine Finset.sum_congr rfl fun r _ => congrArg (· * Words.gadget 6 3 r) ?_
  exact congrFun (h (true,r)) j
end Circuit.Edge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
