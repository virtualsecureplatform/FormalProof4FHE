module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeBreadthStep

@[expose] public section
/-! Check the scalar exit and connect the two AVX2 tail loops
at the stopping test. Read the result at the actual return block. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

namespace Node
open NativeGoldNtt (stage breadth depthFirst)
variable (s : Node) (r : ℕ) (x : Row)

variable (wide : Bool)

def output (y : Row) := (unit,(kind wide).mem s.cap y)
def breadthRow := s.write x (breadth s.log s.depth s.half s.tw r (s.data x))

theorem after_update :
    s.breadthRow r (s.updated r x) = s.breadthRow (r+1) x := by
  have e : s.data (s.updated r x) = s.layer r x :=
    window_patch (NativeGoldNtt.stage_length ..)
  rw [breadthRow,e,updated,write,write,patch_twice,breadthRow,breadth]
  rfl

theorem bottom_scalar :
    DoneAt Loop.scalar.vm Loop.scalar.body (s.test 0 x false)
      (s.output false (s.breadthRow 0 x)) := by
  intro bank
  let l := Loop.scalar
  let m := (s.test 0 x false).before l.vm l.body bank 0
  have e : l.vm.run l.body ((s.test 0 x false).start bank) 1 =
      Progress.atBlock (if decide (s.scale 0 < s.n) then 12 else 13) m := rfl
  have z : s.breadthRow 0 x = x := patch_window _ _ _
  refine ⟨1,?_⟩
  rw [e,z,decide_eq_false (show ¬s.scale 0 < s.n by simp [scale,n])]
  rfl

theorem switch (h : s.Valid) :
    Loop.packed.Step (s.test 2 x true) 2
      (Tail.initial (s.pass 1 x) false (s.index 1)) := by
  intro bank
  let l := Loop.packed
  let m := (s.test 2 x true).before l.vm l.body bank 1
  have e : l.vm.run l.body ((s.test 2 x true).start bank) 2 =
      Progress.atBlock (if decide (s.count 1 < s.n/4) then 14 else 15) m := rfl
  rw [e,s.tail_count h,decide_eq_false (lt_irrefl _)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem bottom_four (h : s.Valid) :
    DoneAt Loop.packed.vm Loop.packed.body (s.test 2 x true)
      (s.output true (s.breadthRow 2 x)) := by
  have lo := h.min
  let y := s.updated 1 x
  let z := s.updated 0 y
  have one : Tail.Valid (s.pass 1 x) false :=
    ⟨s.valid 1 x h (by omega),rfl,s.groups8 h⟩
  have two : Tail.Valid (s.pass 0 y) true :=
    ⟨s.valid 0 y h (by omega),rfl,s.groups8 h⟩
  have e : s.breadthRow 2 x = z := by
    rw [← s.after_update 1 x,← s.after_update 0]
    exact patch_window _ _ _
  rw [e]
  have ret : DoneAt Tail.vm Tail.body (Tail.doneAt (s.pass 0 y) true)
      (s.output true z) := fun _ => ⟨0,rfl⟩
  have t := ret.after (Tail.run _ true (s.index 1) two (s.next_start 1 h (by omega)))
  exact (t.after (Tail.run _ false (s.index 1) one rfl)).after (s.switch x h)

end Node

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
