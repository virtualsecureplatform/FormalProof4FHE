module
public import FormalProof4FHE.HasteBoots.HayateSwitchBaseDispatch

@[expose] public section
/-! Follow each selected branch through the callback producing the
Option payload. Success includes both the discriminant and the actual
six-word array returned by the specialized helper. -/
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
variable (t : Task)

def Passed (v : V) (_ : Unit) :=
  ∃ (y : Sextic) (get : ℕ → V), v = .data 1 get ∧ get 0 = row y ∧ value y = t.total

def afterRows (pc k : ℕ) (v : V) : Entry Unit Unit := ⟨pc,[(k,v)],()⟩

theorem short (fit : t.len < 2^30) :
    Total selector program (t.branch 11) 4 t.Passed := by
  obtain ⟨s,h,ok⟩ := t.rows_run fit
  have start : Path selector program (t.branch 11) 2 (afterRows 24 67 (stack s)) := by
    intro b
    let m := (t.branch 11).before selector program b 1
    change Entry.has _ (Code.resume 67 24 ((rows t.weights t.scalars t.len).map (·,m)))
    rw [h]
    exact ⟨rfl,rfl,rfl,trivial⟩
  have fin : Path selector program (afterRows 24 67 (stack s)) 1
      (afterRows 30 71 (row (result s))) := by
    intro b
    let m := (afterRows 24 67 (stack s)).before selector program b 0
    change Entry.has _ (Code.resume 71 30 ((collect (entry (capture (stack s)))).map (·,m)))
    rw [finish_run]
    exact ⟨rfl,rfl,rfl,trivial⟩
  have exit : Total selector program (afterRows 30 71 (row (result s))) 1 t.Passed := by
    intro b
    let m := (afterRows 30 71 (row (result s))).before selector program b 0
    exact ⟨m.slots 0,(),rfl,result s,_,rfl,rfl,t.result_value s ok fit⟩
  exact exit.after (start.trans fin) le_rfl

theorem packed (fit : t.len < 2^30) :
    Total selector program (t.branch 50) 7 t.Passed := by
  have small : t.vector.limit < 2^34 := by change t.len < _; omega
  obtain ⟨y,h,ok⟩ := t.vector.run_value small
  have start : Path selector program (t.branch 50) 1 (afterRows 56 61 (row y)) := by
    intro b
    let m := (t.branch 50).before selector program b 0
    change Entry.has _ (Code.resume 61 56 ((kernels 535 t.inputs).map (·,m)))
    rw [vector_eq,h]
    exact ⟨rfl,rfl,rfl,trivial⟩
  have fin : Path selector program (afterRows 56 61 (row y)) 1
      (afterRows 59 64 (row y)) := by
    intro b
    let m := (afterRows 56 61 (row y)).before selector program b 0
    change Entry.has _ (Code.resume 64 59 ((collect (copy (capture (row y)))).map (·,m)))
    rw [view_run]
    exact ⟨rfl,rfl,rfl,trivial⟩
  have exit : Total selector program (afterRows 59 64 (row y)) 5 t.Passed := by
    intro b
    let m := (afterRows 59 64 (row y)).before selector program b 0
    exact ⟨m.slots 0,(),rfl,y,_,rfl,rfl,ok⟩
  exact exit.after (start.trans fin) le_rfl

attribute [local irreducible] Machine.run

theorem select_run (fit : t.len < 2^30) :
    ∃ y get, Code.evaluate selector program (5+18) t.inputs = some (.data 1 get) ∧
      get 0 = row y ∧ value y = t.total := by
  have branch := t.choose fit
  have exec : Total selector program
      (t.branch (if decide (t.len ≥ 32) then 10 else 11)) 18 t.Passed := by
    split
    · exact (t.packed fit).after t.sextic le_rfl
    · exact (t.short fit).weaken (by decide)
  obtain ⟨_,_,r,y,get,rfl,a,b⟩ := exec.use branch
  refine ⟨y,get,?_,a,b⟩
  rw [Code.evaluate,Code.eval,Code.invoke_add,r]
  rfl

end Task

end BaseDot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
