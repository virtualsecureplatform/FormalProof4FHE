module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedDot
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeWideDispatch

@[expose] public section
/-! The checked target has the three AVX-512 feature flags folded
to true. The Rust body still tests the minimum length against 32.
No service is provided for runtime feature queries, so success also
checks that those blocks are unreachable in this extraction. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Packed
open NativeFields NativeFieldRepresentation
open HayateGoldSix HayateGoldSix.Simd

open Wire (Sextic value)
namespace Tile
open Source.Code (Entry Path Total)

def kernels (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 322,[.vector n _] => some (.word n)
  | 323,[.word n,.word m] => some (.word (min n m))
  | 325,[.vector n a,.vector m b] => (tail n m (readRows a) (readRows b)).map row
  | 327,[.vector n a,.vector m b] => (Task.mk n m (readRows a) (readRows b)).run.map row
  | _,_ => none

namespace Task
variable (t : Task)
abbrev selector := Code.plain kernels
abbrev program := Code.selectDot

def choice := if 32 ≤ t.limit then t.run else tail t.n t.m t.a t.b

attribute [local irreducible] run tail

theorem choice_value (fit : t.limit ≤ 2^63) :
    ∃ y, t.choice = some y ∧ value y = t.upto t.limit := by
  rw [choice]
  split
  · exact t.run_value fit
  · exact tail_run t.n t.m t.a t.b fit

def branch (pc : ℕ) : Entry Reg Unit :=
  ⟨pc,[(1,rows t.n t.a),(2,rows t.m t.b)],()⟩

theorem choose :
    (t.branch (if decide (t.limit ≥ 32) then 7 else 8)).has
      (Code.invoke selector program 4 t.args ()) :=
  ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem long (y : Sextic) (r : t.run = some y) (b : Bank Reg) :
    selector.run program ((t.branch 7).start b) 5 = .returned (row y) () := by
  let e := t.branch 7
  let m := e.before selector program b 3
  have h : selector.run program (e.start b) 4 = Code.resume 0 23
      ((((Task.mk t.n t.m (readRows (fun i => row (t.a i)))
        (readRows (fun i => row (t.b i)))).run).map row).map (·,m)) := rfl
  rw [read_rows,read_rows,show Task.mk t.n t.m t.a t.b = t from rfl,r] at h
  rw [show 5 = 4+1 from rfl,Machine.run_add,h]
  rfl

theorem short (y : Sextic) (r : tail t.n t.m t.a t.b = some y) (b : Bank Reg) :
    selector.run program ((t.branch 8).start b) 5 = .returned (row y) () := by
  let e := t.branch 8
  let m := e.before selector program b 1
  have h : selector.run program (e.start b) 2 = Code.resume 0 17
      (((tail t.n t.m (readRows (fun i => row (t.a i)))
        (readRows (fun i => row (t.b i)))).map row).map (·,m)) := rfl
  rw [read_rows,read_rows,r] at h
  rw [show 5 = 2+3 from rfl,Machine.run_add,h]
  rfl

attribute [local irreducible] Machine.run

theorem select_run {y : Sextic} (h : t.choice = some y) :
    Code.evaluate selector program 9 t.args = some (row y) := by
  obtain ⟨b,r⟩ := Entry.restart t.choose
  rw [Code.evaluate,Code.eval,Code.invoke_add _ _ 4 5,r]
  rw [choice] at h
  split at h
  next ok =>
    rw [decide_eq_true ok,ite_eq_left (Eq.refl true),t.long y h]
    rfl
  next no =>
    rw [decide_eq_false no,ite_eq_right Bool.false_ne_true,t.short y h]
    rfl

end Task

end Tile

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
