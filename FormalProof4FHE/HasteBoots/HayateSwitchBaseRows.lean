module
public import FormalProof4FHE.HasteBoots.HayateSwitchBaseColumn

@[expose] public section
/-! A complete row iteration executes all six columns and advances
by one or four rows according to the branch tested by Rust. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

namespace BaseDot
open Source.Code (Entry Path Total)

namespace Task
variable (t : Task) (i : ℕ) (s : State)

def next : State := fun d => t.advance i d (s d)
def updated (j : ℕ) : State := fun d => if d.val < j then t.next i s d else s d

theorem extend (d : Fin 6) :
    Function.update (t.updated i s d.val) d
      (t.advance i d (t.updated i s d.val d)) = t.updated i s (d.val+1) := by
  funext j
  by_cases eq : j = d
  · subst j
    simp [updated,next]
  · have ne : j.val ≠ d.val := fun e => eq (Fin.ext e)
    rw [Function.update_of_ne eq,updated,updated]
    simp only [show (j.val < d.val+1) = (j.val < d.val) from propext (by omega)]

theorem open_row (lt : i < t.len) (fit : t.len < 2^30) :
    Path rowVM rowBody (t.outer i s) 2 (t.inner i s 0) := by
  intro b
  let e := t.outer i s
  let m := e.before rowVM rowBody b 0
  have h : rowVM.run rowBody (e.start b) 1 =
      .atBlock (if decide (i < t.len) then 2 else 3) m := rfl
  rw [decide_eq_true lt] at h
  rw [show 2 = 1+1 from rfl,Machine.run_add,h]
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  change Cell.flag (X := Unit) (decide ((i+4)%2^64 ≤ t.len)) = .flag (t.wide i)
  rw [Nat.mod_eq_of_lt (by omega : i+4 < 2^64)]
  rfl

theorem close_row (lt : i < t.len) (fit : t.len < 2^30) :
    Path rowVM rowBody (t.inner i s 6) 4 (t.outer (i+t.stride i) s) := by
  intro b
  let e := t.inner i s 6
  let m := e.before rowVM rowBody b 1
  have h : rowVM.run rowBody (e.start b) 2 =
      .atBlock (if t.wide i then 9 else 10) m := rfl
  have small : i+t.stride i < 2^64 := by have := (t.progress i lt).2; omega
  rw [show 4 = 2+2 from rfl,Machine.run_add,h]
  cases eq : t.wide i <;> refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  · simp only [stride,eq,Bool.false_eq_true,ite_false] at small ⊢
    exact congrArg Cell.word (Nat.mod_eq_of_lt small)
  · simp only [stride,eq,ite_true] at small ⊢
    exact congrArg Cell.word (Nat.mod_eq_of_lt small)

attribute [local irreducible] Machine.run

theorem six (lt : i < t.len) (fit : t.len < 2^30) :
    Path rowVM rowBody (t.inner i s 0) 30 (t.inner i (t.next i s) 6) := by
  have go (d : Fin 6) : Path rowVM rowBody (t.inner i (t.updated i s d.val) d.val) 5
      (t.inner i (t.updated i s (d.val+1)) (d.val+1)) := by
    rw [← t.extend i s d]
    exact t.column_run _ _ _ lt fit
  have h := (((((go 0).trans (go 1)).trans (go 2)).trans (go 3)).trans (go 4)).trans (go 5)
  have init : t.updated i s 0 = s := by funext k; simp [updated]
  have done : t.updated i s 6 = t.next i s := by funext k; simp [updated,k.isLt]
  change Path rowVM rowBody (t.inner i (t.updated i s 0) 0) 30
      (t.inner i (t.updated i s 6) 6) at h
  rw [init,done] at h
  exact h

theorem iteration (lt : i < t.len) (fit : t.len < 2^30) :
    Path rowVM rowBody (t.outer i s) 36 (t.outer (i+t.stride i) (t.next i s)) :=
  ((t.open_row i s lt fit).trans (t.six i s lt fit)).trans (t.close_row _ _ lt fit)

end Task

end BaseDot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
