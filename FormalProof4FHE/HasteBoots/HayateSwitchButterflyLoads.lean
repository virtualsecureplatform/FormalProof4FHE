module
public import FormalProof4FHE.HasteBoots.HayateSwitchButterflyMachine

@[expose] public section
/-! Both loads read the unmodified input block. The induction
invariant keeps all earlier stores and the remaining input words. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Butterfly
open NativeFields NativeFieldRepresentation HayateGoldSix.Simd
open Packed (E V single)
open Native (Seq)
open Source.Code (Entry Path)
open Dif.Buffers (both start invoke)

namespace Task
variable (t : Task) (i : ℕ)

def indexed := t.frame i i (i+1) 21 [(23,.present (.word i))]
def first := t.frame i i (i+1) 29 [(27,.word i),(28,.custom (t.a i))]
def loaded := t.frame i i (i+1) 37
  [(27,.word i),(28,.custom (t.a i)),(33,.custom (t.b i))]

abbrev PathTo := Path vm body

theorem footprint (lt : i < t.count) : i*8+8 ≤ t.n := by
  unfold count at lt
  omega

theorem advance (lt : i < t.count) : PathTo (t.head i) 2 (t.indexed i) := by
  intro b
  let e := t.head i
  let m := e.before vm body b 0
  have step : vm.run body (e.start b) 1 =
      Code.resume 23 19 (if i < t.count then
        some (.present (.word i),m.write 22 (iter (i+1) t.count)) else some (.absent,m)) := rfl
  rw [show 2 = 1+1 from rfl,Machine.run_add,step,ite_eq_left lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem load_left (lt : i < t.count) : PathTo (t.indexed i) 2 (t.first i) := by
  intro b
  let m := (t.indexed i).before vm body b 1
  change Entry.has _ (Code.resume 28 29 ((load (t.left i) i).map (·,m)))
  rw [left,load_eq _ _ _ _ (t.footprint i lt)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem load_right (lt : i < t.count) : PathTo (t.first i) 2 (t.loaded i) := by
  intro b
  let m := (t.first i).before vm body b 1
  change Entry.has _ (Code.resume 33 37 ((load (t.right i) i).map (·,m)))
  rw [right,load_eq _ _ _ _ (t.footprint i lt)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem loads (lt : i < t.count) : PathTo (t.head i) 6 (t.loaded i) :=
  ((t.advance i lt).trans (t.load_left i lt)).trans (t.load_right i lt)

end Task

end Butterfly
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
