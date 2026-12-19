module
public import FormalProof4FHE.TFHE.PBSHistoryRenew
public import FormalProof4FHE.TFHE.PBSMergeInput
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit
open Shared.Circuit (push)
abbrev Op := ℕ × ℕ

/-- Newest register first. The same ciphertext may be read any number of times. -/
def execute (t : Twiddles) (ek : EvalKey) (input : ℕ → Cipher) : List Op → ℕ → Cipher
  | [] => input
  | o::os =>
    let p := execute t ek input os
    push (evaluate t .nand ek (p o.1) (p o.2)) p

def logic (bits : ℕ → Bool) : List Op → ℕ → Bool
  | [] => bits
  | o::os =>
    let p := logic bits os
    push (Gate.nand.truth (p o.1) (p o.2)) p

def tree (input : ℕ → Cipher) : List Op → ℕ → Tree
  | [] => fun i => .leaf (input i)
  | o::os =>
    let p := tree input os
    push (.gate (p o.1) (p o.2)) p

variable (s : Setup stock) (t : Twiddles) (bits : ℕ → Bool) (input : ℕ → Cipher)
def wires (os : List Op) (w : Sample) :=
  execute t (prepare t (key (withRing s w.1) w.2.1) w.2.2) input os

theorem eval_tree (os : List Op) (w : Sample) (i : ℕ) :
    wires s t input os w i = run (withRing s w.1) t w.2.2 w.2.1 (tree input os i) := by
  induction os generalizing i with
  | nil => rfl
  | cons o os ih =>
    cases i with
    | zero =>
      change nand (withRing s w.1) w.2.1 t w.2.2 (wires s t input os w o.1)
        (wires s t input os w o.2) = run _ _ _ _ (.gate (tree input os o.1) (tree input os o.2))
      rw [run,ih,ih]
    | succ i => exact ih i

def ok (os : List Op) (w : Sample) (i : ℕ) :=
  inside s (wires s t input os w i) (logic bits os i)

def localFail (os : List Op) (o : Op) (w : Sample) :=
  ok s t bits input os w o.1 ∧ ok s t bits input os w o.2 ∧
    ¬ ok s t bits input (o::os) w 0

def rawTest (os : List Op) (o : Op) (w : Sample) :=
  tested s t w.1 w.2.2 (tree input os o.1) (tree input os o.2)
    (logic bits os o.1) (logic bits os o.2) w.2.1 (decide (o.1 = o.2))

theorem raw_test_eq (os : List Op) (o : Op) (w : Sample) :
    localFail s t bits input os o w ∧ rawTest s t bits input os o w ↔
    paid s t (tree input os o.1) (tree input os o.2) (logic bits os o.1)
      (logic bits os o.2) (decide (o.1 = o.2)) w := by
  have hb : second (decide (o.1 = o.2)) (tree input os o.1) (tree input os o.2) =
      tree input os o.2 := by by_cases h : o.1 = o.2 <;> simp [second,h]
  unfold localFail ok paid misses
  rw [eval_tree,eval_tree,eval_tree,hb]
  rfl

/-- Only the order in the proof changes. The older wire comes first,
so preserving its history never requires preserving a later gate. -/
def ordered (o : Op) : Op := if o.1 < o.2 then o.swap else o

def test (os : List Op) (o : Op) (w : Sample) := rawTest s t bits input os (ordered o) w

theorem swap_query (x y : Cipher) :
    Native.combine .nand x y = Native.combine .nand y x := by
  funext i
  unfold Native.combine
  rw [show Gate.nand.form.left = Gate.nand.form.right by rfl,BitVec.add_comm
    (BitVec.ofInt 32 Gate.nand.form.right * x i) (BitVec.ofInt 32 Gate.nand.form.right * y i)]

theorem swap_ok (os : List Op) (o : Op) (w : Sample) :
    ok s t bits input (o::os) w 0 ↔ ok s t bits input (o.swap::os) w 0 := by
  have he (z : Op) : wires s t input (z::os) w 0 =
      nand (withRing s w.1) w.2.1 t w.2.2 (wires s t input os w z.1)
        (wires s t input os w z.2) := rfl
  have ht : logic bits (o::os) 0 = logic bits (o.swap::os) 0 := by
    change Gate.nand.truth (logic bits os o.1) (logic bits os o.2) =
      Gate.nand.truth (logic bits os o.2) (logic bits os o.1)
    simp [Gate.truth,Bool.and_comm]
  unfold ok
  rw [he,he,ht,nand_eq,nand_eq]
  simp only [Prod.fst_swap,Prod.snd_swap,swap_query (wires s t input os w o.1)
    (wires s t input os w o.2)]

theorem sort_fail (os : List Op) (o : Op) (w : Sample)
    (h : localFail s t bits input os o w) : localFail s t bits input os (ordered o) w := by
  unfold ordered
  split
  · exact ⟨h.2.1,h.1,fun he => h.2.2 ((swap_ok s t bits input os o w).mpr he)⟩
  exact h

def fails (os : List Op) (w : Sample) := ∃ i, ¬ ok s t bits input os w i

/-- Only charge the first failing gate on each draw. -/
def uncovered : List Op → Sample → Prop
  | [], _ => False
  | o::os,w => uncovered os w ∨
      (¬ fails s t bits input os w ∧ localFail s t bits input os o w ∧ ¬ test s t bits input os o w)

def charged : List Op → Sample → Prop
  | [], _ => False
  | o::os,w => charged os w ∨
    (localFail s t bits input os o w ∧ test s t bits input os o w)

theorem cover (hi : ∀ i, inside s (input i) (bits i)) (os : List Op) (w : Sample)
    (h : fails s t bits input os w) :
    charged s t bits input os w ∨ uncovered s t bits input os w := by
  induction os with
  | nil => obtain ⟨i,hn⟩ := h; exact (hn (hi i)).elim
  | cons o os ih =>
    rw [charged,uncovered]
    by_cases hp : fails s t bits input os w
    · exact (ih hp).imp Or.inl Or.inl
    have hg (i : ℕ) : ok s t bits input os w i := by
      by_contra hn
      exact hp ⟨i,hn⟩
    obtain ⟨i,hn⟩ := h
    cases i with
    | succ i => exact (hn (hg i)).elim
    | zero =>
      have hf : localFail s t bits input os o w := ⟨hg _,hg _,hn⟩
      by_cases ht : test s t bits input os o w
      · exact Or.inl (Or.inr ⟨hf,ht⟩)
      exact Or.inr (Or.inr ⟨hp,hf,ht⟩)

theorem charged_bound (rows : RowLaws stock) (hk : FitsKey joint s) (ha : ActiveKey s)
    (os : List Op) :
    (law rows).real (Set.ofPred (charged s t bits input os)) ≤ os.length * (4921/2^54) := by
  induction os with
  | nil => simp [charged]
  | cons o os ih =>
    let u := ordered o
    have hh := local_bound s t (tree input os u.1) (tree input os u.2)
      (logic bits os u.1) (logic bits os u.2) (decide (u.1 = u.2)) rows hk ha
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add ih hh).trans (by rw [List.length_cons,Nat.cast_succ]; exact le_of_eq (by ring))))
    intro w hw
    rw [Set.mem_ofPred_eq,charged] at hw
    exact hw.imp_right fun h => (raw_test_eq s t bits input os u w).mp
      ⟨sort_fail s t bits input os o w h.1,h.2⟩

end Circuit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
