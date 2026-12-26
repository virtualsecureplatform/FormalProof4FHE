module
public import FormalProof4FHE.TFHE.PBSTripleBound
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
variable (t : Twiddles) (reuse i j k l : Bool) (v : Sample)

/-- Every suffix digit is zero and some rounding check fails. -/
def silent :=
  let f := v.1.1
  let R := v.1.2.1
  let w := v.1.2.2
  let s := setup f
  let z := withRing s R
  let a := branch f v.2 false i j
  let b := branch f v.2 true k l
  ¬ live z t v.2.1 a b reuse w ∧
    (switchBad z t v.2.1 a b reuse w ∨ issue (now s t v.2.1 a b reuse R w) R)

/-- The row threshold is exceeded for every real tape yielding the sampled words.
In particular it must be exceeded on the actual primitive draw. -/
def largeRows :=
  let f := v.1.1
  ∃ hk : FitsKey joint (setup f), ∀ x : Tape stock, x none = 0 → raw x = v.2.1 →
    rowTail (setup f) t x (branch f v.2 false i j) (branch f v.2 true k l)
      reuse v.1.2.1 v.1.2.2 hk

theorem outstanding (h : unaccounted t reuse i j k l v) :
    silent t reuse i j k l v ∨ largeRows t reuse i j k l v := by
  apply or_iff_not_imp_left.mpr
  intro hn
  refine ⟨h.2.1,fun x hx he => ?_⟩
  apply (pending t reuse i j k l v h x hx he).resolve_left
  rw [he]
  exact hn

variable (rows : RowLaws stock)
def unpaid :=
  (law rows).real (Set.ofPred (silent t reuse i j k l)) +
  (law rows).real (Set.ofPred (largeRows t reuse i j k l))

theorem parent_budget :
    (law rows).real (Set.ofPred (parentFail t reuse i j k l)) ≤
      5633/2^53 + unpaid t reuse i j k l rows := by
  exact (parent_bound t reuse i j k l rows).trans (add_le_add_right
    ((measureReal_mono (fun u h => outstanding t reuse i j k l u h)).trans
      (measureReal_union_le _ _)) _)

theorem reuse_bound :
    (law rows).real (Set.ofPred (anyFail t true i j k l)) ≤
      9729/2^53 + balance t true i j k l rows := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (child41 rows t false i j) (parent_bound t true i j k l rows)).trans
    (by rw [← add_assoc]; exact add_le_add_left (by norm_num) _)))
  intro u hu
  apply or_iff_not_imp_left.mpr
  intro h
  have hy := child_good t i j u false h
  have ho := (hu.resolve_left h).resolve_left (fun he => Bool.noConfusion he.1)
  change parentFail t true i j k l u
  unfold parentFail
  rw [wires_eq]
  exact ⟨hy,hy,ho⟩
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
