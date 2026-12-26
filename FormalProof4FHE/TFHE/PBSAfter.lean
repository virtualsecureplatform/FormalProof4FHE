module
public import FormalProof4FHE.TFHE.PBSFourChain
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.After
open Double
open Triple.Dormant

/- The circuit is stored in reverse order. The prefix has already been
evaluated under the same key as the instructions in the extension. -/
variable {n : ℕ} (t : Twiddles) (bits : Fin (n+1) → Bool) (rows : RowLaws stock)

def gap (os : List Op) (o : Op) (v : Batch (n+1)) :=
  let s := secret v.1
  let p := Shared.Circuit.source bits
  let f := inputs bits v.1 v.2.1
  ¬ exceptional v.1 ∧ ¬ large v.2.1 ∧
    unresolved s t v.2.2 p f os o

def countedHere (os : List Op) (o : Op) (v : Batch (n+1)) :=
  let s := secret v.1
  let p := Shared.Circuit.source bits
  let f := inputs bits v.1 v.2.1
  ¬ exceptional v.1 ∧ localFail s t p f os o v.2.2 ∧ counted s t p f os o v.2.2

theorem counted_bound (os : List Op) (o : Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (countedHere t bits os o)) ≤ 4921/2^53 := by
  apply Gates.average _ _ (by norm_num)
  intro k
  by_cases h : exceptional k
  · simp only [countedHere,h,not_true,false_and,Set.ofPred_false,measureReal_empty]
    norm_num
  simp only [countedHere,h,not_false_eq_true,true_and]
  apply Gates.average _ _ (by norm_num)
  intro m
  let u := ordered o
  let p := Shared.Circuit.source bits
  let f := inputs bits k m
  let s := secret k
  refine (measureReal_mono ?_).trans (Density.loss_bound s t (tree f os u.1) (tree f os u.2)
    (logic p os u.1) (logic p os u.2) (decide (u.1 = u.2)) rows
    (not_not.mp (not_or.mp h).1) (not_not.mp (not_or.mp h).2))
  rintro w ⟨hf,hc⟩
  refine ⟨?_,hc⟩
  have hb : second (decide (u.1 = u.2)) (tree f os u.1) (tree f os u.2) =
      tree f os u.2 := by by_cases he : u.1 = u.2 <;> simp [second,he]
  have hs : localFail s t p f os u w := sort_fail s t p f os o w hf
  unfold localFail ok at hs
  rw [eval_tree,eval_tree,eval_tree] at hs
  rw [hb]
  exact hs

theorem extend (os : List Op) (o : Op) (v : Batch (n+1))
    (h : remaining t bits (o::os) v) :
    remaining t bits os v ∨ (¬ direct os o ∧ (countedHere t bits os o v ∨ gap t bits os o v)) := by
  obtain ⟨hk,hi,hp⟩ := h
  rw [pending] at hp
  rcases hp with hp|⟨hd,_,hs,hf,ht⟩
  · exact Or.inl ⟨hk,hi,hp⟩
  right
  refine ⟨hd,?_⟩
  by_cases hc : counted (secret v.1) t (Shared.Circuit.source bits)
      (inputs bits v.1 v.2.1) os o v.2.2
  · exact Or.inl ⟨hk,hf,hc⟩
  exact Or.inr ⟨hk,hi,hd,hs,hf,ht,hc,new_code _ _ _ _ _ _ _ hs hf⟩

variable (pre : List Op)
def later (more : List Op) (v : Batch (n+1)) :=
  ∃ a o b, more = a ++ o::b ∧ gap t bits (b ++ pre) o v

def count : List Op → ℕ
  | [] => 0
  | o::os => if (os ++ pre).length ≤ o.1 ∧ (os ++ pre).length ≤ o.2
    then count os else count os + 1

theorem count_eq (more : List Op) :
    feedbackCount (more ++ pre) = feedbackCount pre + count pre more := by
  induction more with
  | nil => simp [count]
  | cons o os ih =>
    rw [List.cons_append,feedbackCount,ih,count]
    split <;> omega

theorem count_bound (more : List Op) : count pre more ≤ more.length := by
  induction more with
  | nil => exact le_rfl
  | cons o os ih => rw [count,List.length_cons]; split <;> omega

/-- The mass covered by the density argument is charged only on feedback
gates beyond the previously certified prefix. -/
theorem extension_bound (more : List Op) :
    (stockLaw rows (n+1)).real
      {v | remaining t bits (more ++ pre) v ∧ ¬ later t bits pre more v} ≤
    (stockLaw rows (n+1)).real (Set.ofPred (remaining t bits pre)) +
      count pre more * (4921/2^53) := by
  induction more with
  | nil =>
    rw [count,Nat.cast_zero,zero_mul,add_zero,List.nil_append]
    exact measureReal_mono (fun _ h => h.1)
  | cons o os ih =>
    have step (v : Batch (n+1)) (h : remaining t bits ((o::os) ++ pre) v ∧
        ¬ later t bits pre (o::os) v) :
        (remaining t bits (os ++ pre) v ∧ ¬ later t bits pre os v) ∨
        (¬ direct (os ++ pre) o ∧ countedHere t bits (os ++ pre) o v) := by
      rcases extend t bits _ o v h.1 with he|⟨hd,hc|hg⟩
      · refine Or.inl ⟨he,?_⟩
        rintro ⟨a,p,b,ha,hb⟩
        exact h.2 ⟨o::a,p,b,by rw [ha];rfl,hb⟩
      · exact Or.inr ⟨hd,hc⟩
      exact (h.2 ⟨[],o,os,rfl,hg⟩).elim
    rw [count]
    split
    · rename_i hd
      exact (measureReal_mono (fun v h => (step v h).resolve_right (fun a => a.1 hd))).trans ih
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add ih (counted_bound t bits rows (os ++ pre) o)).trans ?_))
    · exact fun v h => (step v h).imp_right And.right
    rw [Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

def baseCost (inputs gates : ℕ) : ℝ :=
  1/2^44 + 1/2^630 + inputs * (1/2^80) + gates * (4921/2^54) + gates * (1/2^80)

theorem with_prefix (more : List Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (failed t bits (more ++ pre))) ≤
    baseCost (n+1) (more ++ pre).length +
      (stockLaw rows (n+1)).real (Set.ofPred (remaining t bits pre)) +
      count pre more * (4921/2^53) +
      (stockLaw rows (n+1)).real (Set.ofPred (later t bits pre more)) := by
  have hh : (stockLaw rows (n+1)).real (Set.ofPred (remaining t bits (more ++ pre))) ≤
      (stockLaw rows (n+1)).real (Set.ofPred (remaining t bits pre)) + count pre more * (4921/2^53) +
      (stockLaw rows (n+1)).real (Set.ofPred (later t bits pre more)) := by
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      (add_le_add (extension_bound t bits rows pre more) (le_refl _)))
    exact fun v h => or_iff_not_imp_right.mpr (fun hn => ⟨h,hn⟩)
  refine (circuit_bound rows t bits (more ++ pre)).trans ((add_le_add_right
    ((residual_bound t bits rows _).trans (add_le_add_right hh _)) _).trans ?_)
  unfold baseCost
  exact le_of_eq (by ac_rfl)

end Circuit.After
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
