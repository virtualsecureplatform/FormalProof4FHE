module
public import FormalProof4FHE.TFHE.PBSHistoryCounts
public import FormalProof4FHE.TFHE.PBSHistoryFinal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit

variable (s : Setup stock) (t : Twiddles) (p : ℕ → Bool) (f : ℕ → Cipher)

def counted (os : List Op) (o : Op) (w : Sample) :=
  let u := ordered o
  Density.admits s t w.1 w.2.2 (tree f os u.1) (tree f os u.2)
    (logic p os u.1) (logic p os u.2) (decide (u.1 = u.2)) w.2.1

def additional : List Op → Sample → Prop
  | [], _ => False
  | o::os,w => additional os w ∨
      (¬ direct os o ∧ localFail s t p f os o w ∧ counted s t p f os o w)

def feedbackCount : List Op → ℕ
  | [] => 0
  | o::os => if os.length ≤ o.1 ∧ os.length ≤ o.2 then feedbackCount os else feedbackCount os + 1

theorem count_le (os : List Op) : feedbackCount os ≤ os.length := by
  induction os with
  | nil => exact le_rfl
  | cons o os ih => rw [feedbackCount,List.length_cons]; split <;> omega

theorem additional_bound (rows : RowLaws stock) (hk : FitsKey joint s) (ha : ActiveKey s)
    (os : List Op) :
    (law rows).real (Set.ofPred (additional s t p f os)) ≤ feedbackCount os * (4921/2^53) := by
  induction os with
  | nil => simp [additional,feedbackCount]
  | cons o os ih =>
    rw [feedbackCount]
    split
    · rename_i hd
      refine (measureReal_mono ?_).trans ih
      intro w hw
      rw [Set.mem_ofPred_eq,additional] at hw
      exact hw.resolve_right fun h => h.1 hd
    let u := ordered o
    have hh := Density.loss_bound s t (tree f os u.1) (tree f os u.2)
      (logic p os u.1) (logic p os u.2) (decide (u.1 = u.2)) rows hk ha
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add ih hh).trans (by rw [Nat.cast_add,Nat.cast_one]; exact le_of_eq (by ring))))
    intro w hw
    rw [Set.mem_ofPred_eq,additional] at hw
    apply hw.imp_right
    rintro ⟨_,h,ht⟩
    refine ⟨?_,ht⟩
    have hb : second (decide (u.1 = u.2)) (tree f os u.1) (tree f os u.2) =
        tree f os u.2 := by by_cases he : u.1 = u.2 <;> simp [second,he]
    have hs : localFail s t p f os u w := sort_fail s t p f os o w h
    unfold localFail ok at hs
    rw [eval_tree,eval_tree,eval_tree] at hs
    rw [hb]
    exact hs

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (os : List Op)
def extra (w : Batch (n+1)) :=
  ¬ exceptional w.1 ∧
    additional (secret w.1) t (Shared.Circuit.source bits) (inputs bits w.1 w.2.1) os w.2.2

theorem extra_bound :
    (stockLaw rows (n+1)).real (Set.ofPred (extra t bits os)) ≤ feedbackCount os * (4921/2^53) := by
  have hn : (0:ℝ) ≤ feedbackCount os * (4921/2^53) := by positivity
  apply Gates.average _ _ hn
  intro k
  by_cases h : exceptional k
  · simpa only [extra,h,not_true,false_and,Set.ofPred_false,measureReal_empty] using hn
  simp only [extra,h,not_false_eq_true,true_and]
  apply Gates.average _ _ hn
  intro m
  exact additional_bound (secret k) t (Shared.Circuit.source bits) (inputs bits k m)
    rows (not_not.mp (not_or.mp h).1) (not_not.mp (not_or.mp h).2) os

def excess (w : Batch (n+1)) := remaining t bits os w ∧ ¬ extra t bits os w

theorem excess_bound (hg : 1 ≤ os.length) (hi : n+1 ≤ 2 * os.length) :
    (stockLaw rows (n+1)).real (Set.ofPred (failed t bits os)) ≤
      os.length * (2973/2^53) + feedbackCount os * (4921/2^53) +
      (stockLaw rows (n+1)).real (Set.ofPred (excess t bits os)) := by
  rw [add_assoc]
  refine (stock_bound t bits rows os hg hi).trans (add_le_add_right ?_ _)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (extra_bound t bits rows os) (le_refl _)))
  exact fun w h => or_iff_not_imp_left.mpr fun hn => ⟨h,hn⟩

theorem sufficient_density (hg : 1 ≤ os.length) (hi : n+1 ≤ 2 * os.length)
    (hr : (stockLaw rows (n+1)).real (Set.ofPred (excess t bits os)) ≤
      os.length * (298/2^53)) :
    (stockLaw rows (n+1)).real (Set.ofPred (failed t bits os)) ≤ os.length / 2^40 := by
  have h : (feedbackCount os : ℝ) ≤ os.length := by exact_mod_cast count_le os
  refine (excess_bound t bits rows os hg hi).trans ?_
  linarith

end Circuit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
