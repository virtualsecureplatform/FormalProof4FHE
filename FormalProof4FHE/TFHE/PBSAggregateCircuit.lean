module
public import FormalProof4FHE.TFHE.PBSAggregateMixture
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Aggregate
open Triple.Dormant Energy

open Circuit
variable (s : Setup stock) (t : Twiddles) (bits : ℕ → Bool) (input : ℕ → Cipher)

theorem weaken {ct : Cipher} {i : Bool} (h : close s 48 ct i) : inside s ct i := by
  obtain ⟨e,he,hr⟩ := h
  exact ⟨e,he,hr.trans_le (by norm_num)⟩

def good (os : List Op) (w : Sample) (i : ℕ) :=
  close s 48 (wires s t input os w i) (logic bits os i)

def fault (os : List Op) (o : Op) (w : Sample) :=
  ok s t bits input os w o.1 ∧ ok s t bits input os w o.2 ∧
    ¬ good s t bits input (o::os) w 0

theorem raw_eq48 (os : List Op) (o : Op) (w : Sample) :
    fault s t bits input os o w ∧ rawTest s t bits input os o w ↔
    paid s t (tree input os o.1) (tree input os o.2) (logic bits os o.1)
      (logic bits os o.2) (decide (o.1 = o.2)) 48 w := by
  have hb : second (decide (o.1 = o.2)) (tree input os o.1) (tree input os o.2) =
      tree input os o.2 := by by_cases h : o.1 = o.2 <;> simp [second,h]
  unfold fault ok good paid misses
  rw [eval_tree,eval_tree,eval_tree,hb]
  rfl

theorem swap_good (os : List Op) (o : Op) (w : Sample) :
    good s t bits input (o::os) w 0 ↔ good s t bits input (o.swap::os) w 0 := by
  have he (z : Op) : wires s t input (z::os) w 0 =
      nand (withRing s w.1) w.2.1 t w.2.2 (wires s t input os w z.1)
        (wires s t input os w z.2) := rfl
  have ht : logic bits (o::os) 0 = logic bits (o.swap::os) 0 := by
    change Gate.nand.truth (logic bits os o.1) (logic bits os o.2) =
      Gate.nand.truth (logic bits os o.2) (logic bits os o.1)
    simp [Gate.truth,Bool.and_comm]
  unfold good
  rw [he,he,ht,nand_eq,nand_eq]
  simp only [Prod.fst_swap,Prod.snd_swap,swap_query (wires s t input os w o.1)
    (wires s t input os w o.2)]

theorem sort_fault (os : List Op) (o : Op) (w : Sample)
    (h : fault s t bits input os o w) : fault s t bits input os (ordered o) w := by
  unfold ordered
  split
  · exact ⟨h.2.1,h.1,fun he => h.2.2 ((swap_good s t bits input os o w).mpr he)⟩
  exact h

def failure48 (os : List Op) (w : Sample) := ∃ i, ¬ good s t bits input os w i

/-- Only charge the first failing gate on each draw. -/
def untested : List Op → Sample → Prop
  | [], _ => False
  | o::os,w => untested os w ∨
      (¬ failure48 s t bits input os w ∧ fault s t bits input os o w ∧ ¬ test s t bits input os o w)

def covered : List Op → Sample → Prop
  | [], _ => False
  | o::os,w => covered os w ∨
    (fault s t bits input os o w ∧ test s t bits input os o w)

theorem partition (hi : ∀ i, close s 48 (input i) (bits i)) (os : List Op) (w : Sample)
    (h : failure48 s t bits input os w) :
    covered s t bits input os w ∨ untested s t bits input os w := by
  induction os with
  | nil => obtain ⟨i,hn⟩ := h; exact (hn (hi i)).elim
  | cons o os ih =>
    rw [covered,untested]
    by_cases hp : failure48 s t bits input os w
    · exact (ih hp).imp Or.inl Or.inl
    have hg (i : ℕ) : good s t bits input os w i := by
      by_contra hn
      exact hp ⟨i,hn⟩
    obtain ⟨i,hn⟩ := h
    cases i with
    | succ i => exact (hn (hg i)).elim
    | zero =>
      have hf : fault s t bits input os o w := ⟨weaken s (hg _),weaken s (hg _),hn⟩
      by_cases ht : test s t bits input os o w
      · exact Or.inl (Or.inr ⟨hf,ht⟩)
      exact Or.inr (Or.inr ⟨hp,hf,ht⟩)

theorem covered_bound (rows : RowLaws stock) (c : Certificate) (hc : c.accepts)
    (hd : c.limits.d = 48) (hl : FitsKey c.limits s) (hk : FitsKey joint s) (ha : ActiveKey s)
    (os : List Op) :
    (law rows).real (Set.ofPred (covered s t bits input os)) ≤ os.length * c.probability := by
  induction os with
  | nil => simp [covered]
  | cons o os ih =>
    let u := ordered o
    have hh := local_bound s t (tree input os u.1) (tree input os u.2)
      (logic bits os u.1) (logic bits os u.2) c (decide (u.1 = u.2)) rows hc hl hk ha
    rw [hd] at hh
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add ih hh).trans (by rw [List.length_cons,Nat.cast_succ]; exact le_of_eq (by ring))))
    intro w hw
    rw [Set.mem_ofPred_eq,covered] at hw
    exact hw.imp_right fun h => (raw_eq48 s t bits input os u w).mp
      ⟨sort_fault s t bits input os o w h.1,h.2⟩

end Aggregate
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
