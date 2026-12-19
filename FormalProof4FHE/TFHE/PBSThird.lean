module
public import FormalProof4FHE.TFHE.PBSDoubleTest
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Density
variable (s : Setup stock) (t : Twiddles) (R : RingTape)
  (a : Tree) (i : Bool) (rows : RowLaws stock)
local notation "S" => withRing s R
local notation "T" => Tree.gate a a

def childTail (r : RowWords) (W : SwitchMasks) :=
  Free (record S t r a a W) ∧ exceeds s (query S t r T T W) (Wide.budget stock) r

theorem child_bound :
    (dist rows).real {w | childTail s t R a w.2 w.1} ≤ 4096/2^53 := by
  let g := fun w : Vector × RowWords => ∃ z,
    exceeds s (possibilities s t R w.2 T T true (w.1,0) z) (Wide.budget stock) w.2
  refine (scale_compare (rowDist rows) (fun w : Point => childTail s t R a w.2 w.1)
    g (by norm_num : (0:ℝ) ≤ 1) ?_).trans ?_
  · intro x
    rw [one_mul]
    refine le_trans ?_ (dominate S t x a a (fun v => flag (g (v,x))) (fun _ => flag_nonneg _))
    apply Finset.expect_le_expect
    intro W _
    by_cases hf : Free (record S t x a a W)
    · rw [flag_true hf,one_mul]
      apply Dormant.monoFlag
      rintro ⟨_,he⟩
      obtain ⟨z,hz⟩ := actual s t R x T T true W
      exact ⟨z,hz ▸ (show exceeds s (query S t x T (second true T T) W) _ x from he)⟩
    rw [flag_false hf,zero_mul,flag_false (fun h => hf h.1)]
  rw [one_mul]
  apply Gates.average _ _ (by norm_num)
  intro p
  have hok : fits 51 (Wide.budget stock) (addressProxy stock) = true := by decide +kernel
  exact (single_bound s t R T T true rows rfl (p,0) hok).trans (by norm_num)

def stepLoss (w : Sample) :=
  Free (record (withRing s w.1) t w.2.2 a a w.2.1) ∧
    parentPass s t w.1 w.2.2 T T i i true w.2.1

theorem step_bound (hk : FitsKey joint s) (ha : ActiveKey s) :
    (law rows).real (Set.ofPred (stepLoss s t a i)) ≤ 8697/2^53 := by
  have hc : (law rows).real {w | childTail s t w.1 a w.2.2 w.2.1} ≤ 4096/2^53 := by
    apply Gates.average _ _ (by norm_num)
    exact fun U => child_bound s t U a rows
  have hr : (law rows).real {w | rot s t w.1 w.2.2 T T i i true w.2.1} ≤ 1022/2^52 := by
    apply Gates.average _ _ (by norm_num)
    exact fun U => rot_bound s t U T T i i true rows
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (rounding_bound s t T T i i true rows hk)
      ((measureReal_union_le _ _).trans (add_le_add hr hc))).trans (by norm_num)))
  rintro ⟨U,V,x⟩ ⟨hf,ht⟩
  have hm : misses s t U x T T i i V := ht.1.2
  by_cases he : roundingHere s t U x T T i i V
  · exact Or.inl ⟨ht,he⟩
  obtain ⟨hs,hg⟩ := not_or.mp he
  right
  by_cases hn : inWindow s t U x T T i i V
  · exact Or.inl ⟨ht,rotate s t U x T T i i V hk ha hm (fun h => hg ⟨hn,h⟩) hn⟩
  right
  refine ⟨hf,?_⟩
  rcases outside s t U x T T i i V hk hm hs hn with hq | ⟨_,hq⟩
  · intro y hy hy'
    refine le_trans ?_ (hq y hy hy')
    unfold margin
    push_cast
    linarith
  exact hq
end Density

namespace Circuit.Double
open Density
variable (t : Twiddles) (bits : Fin 1 → Bool) (rows : RowLaws stock)
local notation "I" => logic (Shared.Circuit.source bits) (chain 2) 0

def charged (v : Batch 1) :=
  ¬ exceptional v.1 ∧ stepLoss (secret v.1) t
    (tree (inputs bits v.1 v.2.1) (chain 1) 0) I v.2.2

theorem charged_bound :
    (stockLaw rows 1).real (Set.ofPred (charged t bits)) ≤ 8697/2^53 := by
  apply Gates.average _ _ (by norm_num)
  intro k
  by_cases h : exceptional k
  · simp only [charged,h,not_true,false_and,Set.ofPred_false,measureReal_empty]
    norm_num
  simp only [charged,h,not_false_eq_true,true_and]
  apply Gates.average _ _ (by norm_num)
  intro m
  exact step_bound (secret k) t (tree (inputs bits k m) (chain 1) 0) I rows
    (not_not.mp (not_or.mp h).1) (not_not.mp (not_or.mp h).2)

def heavy (v : Batch 1) :=
  let s := secret v.1
  let w := v.2.2
  let a := tree (inputs bits v.1 v.2.1) (chain 2) 0
  let m := observed (withRing s w.1) t w.2.2 a a
  remaining t bits (chain 3) v ∧ ¬ blocked t bits v ∧
    ¬ light (leftOver s t w.1 w.2.2 a a I I true) m id 2 (m w.2.1)

theorem split_three (v : Batch 1) (h : remaining t bits (chain 3) v) :
    blocked t bits v ∨ charged t bits v ∨ heavy t bits v := by
  by_cases hb : blocked t bits v
  · exact Or.inl hb
  right
  have hp := h.2.2
  rw [show chain 3 = (0,0)::chain 2 by rfl,pending] at hp
  rcases hp with hp|⟨_,_,_,hf,ht⟩
  · exact (hb (remaining_blocked t bits v ⟨h.1,h.2.1,hp⟩)).elim
  apply or_iff_not_imp_left.mpr
  intro hn
  refine ⟨h,hb,fun hl => hn ?_⟩
  refine ⟨h.1,not_not.mp (not_or.mp hb).2,⟨ht,?_⟩,hl⟩
  unfold localFail ok at hf
  rw [eval_tree,eval_tree] at hf
  exact hf

theorem three :
    (stockLaw rows 1).real (Set.ofPred (failed t bits (chain 3))) ≤
      17616/2^53 + 1/2^55 + (stockLaw rows 1).real (Set.ofPred (heavy t bits)) := by
  refine (stock_bound t bits rows (chain 3) (by decide) (by decide)).trans
    ((add_le_add_right ((measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      (add_le_add (blocked_bound t bits rows) ((measureReal_union_le _ _).trans
        (add_le_add (charged_bound t bits rows) (le_refl ((stockLaw rows 1).real (Set.ofPred (heavy t bits))))))))) _).trans ?_)
  · exact fun v h => split_three t bits v h
  rw [chain,List.length_replicate]
  push_cast
  linarith

theorem three40 (h : (stockLaw rows 1).real (Set.ofPred (heavy t bits)) ≤ 27839/2^55) :
    (stockLaw rows 1).real (Set.ofPred (failed t bits (chain 3))) ≤ 3/2^40 := by
  exact (three t bits rows).trans ((add_le_add_right h _).trans (by norm_num))

end Circuit.Double
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
