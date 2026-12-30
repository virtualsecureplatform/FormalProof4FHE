module
public import FormalProof4FHE.HasteBoots.HayateSwitchBaseStore

@[expose] public section
/-! One column of dot_rows_160 including the lookups and store on
opposite sides of the extracted call. -/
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
variable (t : Task) (i : ℕ) (s : State) (d : Fin 6)

def checkIndex : Entry Unit Unit :=
  ⟨5,(t.inner i s d.val).live,()⟩

def passing : Entry Unit Unit :=
  ⟨8,(20,t.weights)::(21,t.scalars)::(22,.word i)::(23,.word d.val)::
    (24,.flag (t.wide i))::(26,.word d.val)::(t.inner i s d.val).live,()⟩

def answered : Entry Unit Unit :=
  ⟨12,(19,pack (t.advance i d (s d)))::(t.inner i s d.val).live,()⟩

def storing : Entry Unit Unit :=
  ⟨15,(28,.word d.val)::(t.answered i s d).live,()⟩

theorem checks :
    Path rowVM rowBody (t.inner i s d.val) 2 (t.passing i s d) := by
  have h : Path rowVM rowBody (t.inner i s d.val) 1 (t.checkIndex i s d) := by
    intro b
    let m := (t.inner i s d.val).before rowVM rowBody b 0
    change Entry.has _ (.atBlock (if decide (d.val < 6) then 5 else 6) m)
    rw [decide_eq_true d.isLt]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  refine h.trans (k := 1) ?_
  intro b
  let m := (t.checkIndex i s d).before rowVM rowBody b 0
  change Entry.has _ (Dot.guard m (d.val < 6) 8)
  rw [Dot.guard_ok m d.isLt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem apply_step (lt : i < t.len) (fit : t.len < 2^30) :
    Path rowVM rowBody (t.passing i s d) 1 (t.answered i s d) := by
  intro b
  let m := (t.passing i s d).before rowVM rowBody b 0
  change Entry.has _ (Code.resume 19 12
    ((step [t.weights,t.scalars,.word i,.word d.val,.flag (t.wide i),get s d.val]).map (·,m)))
  rw [take]
  change Entry.has _ (Code.resume 19 12 ((step (t.args i d (t.wide i) (s d))).map (·,m)))
  rw [t.step_run i d (s d) lt fit]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem store_step :
    Path rowVM rowBody (t.answered i s d) 2
      (t.inner i (Function.update s d (t.advance i d (s d))) (d.val+1)) := by
  have h : Path rowVM rowBody (t.answered i s d) 1 (t.storing i s d) := by
    intro b
    let m := (t.answered i s d).before rowVM rowBody b 0
    change Entry.has _ (Dot.guard m (d.val < 6) 15)
    rw [Dot.guard_ok m d.isLt]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  refine h.trans (k := 1) ?_
  intro b
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl,rfl,?_,rfl,trivial⟩
  · exact congrArg Cell.word (Nat.mod_eq_of_lt (by have := d.isLt; omega : d.val+1 < 2^64))
  · exact store s d (t.advance i d (s d))

theorem column_run (lt : i < t.len) (fit : t.len < 2^30) :
    Path rowVM rowBody (t.inner i s d.val) 5
      (t.inner i (Function.update s d (t.advance i d (s d))) (d.val+1)) :=
  ((t.checks i s d).trans (t.apply_step i s d lt fit)).trans (t.store_step i s d)

end Task

end BaseDot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
