module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceForward

@[expose] public section
/-! For both projected forwarding methods, normal return with a given value and transcript record is equivalent to the same return from the inner method. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateSwitch.Source HayateRustUllbc
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace Caller
open NativeBatch.Engine
open NativeTranscript (Transcript)
open Wire.Replay (Cursor)
open HayateRustGroups (Packed)
namespace Raw
variable (sub : Backend) (a : Job Item) (s : Slot) (h : Record)
    (layouts : Option ArrayView)

theorem afterCall (b : Bank Item) {v : Slot} {h' : Record}
    (ok : sub.normal (inner a s h layouts) = some (v,h')) :
    (wrapper sub layouts).run (frame a s h layouts) b 2 = .returned v h' := by
  let c := wrapper sub layouts
  change c.vm.next c.body (c.run (frame a s h layouts) b 1) = _
  rw [operands,ok]
  cases layouts <;> cases h' <;> rfl

theorem forward (v : Slot) (h' : Record) :
    (wrapper sub layouts).agrees (frame a s h layouts) v h'
      (sub.attempts (inner a s h layouts) (fun _ => .empty) v h') := by
  intro b
  rw [← Code.normal_iff]
  cases eq : sub.normal (inner a s h layouts) with
  | none =>
    have stop := operands sub a s h layouts b
    rw [eq] at stop
    exact iff_of_false (Code.stopped stop) (by simp)
  | some r =>
    obtain ⟨z,new⟩ := r
    have e := Code.ends (c := wrapper sub layouts) (s := frame a s h layouts)
      (v := v) (h := h') 2 (fun b => afterCall sub a s h layouts b eq) b
    exact e.trans (by simp)

theorem parent_write (b : Bank Item) {v : Slot} {t : Cursor} {x y : Transcript}
    (ok : sub.normal (inner a s h layouts) = some (v,.returned t x y)) :
    let m := (wrapper sub layouts).atSite (frame a s h layouts) b 1
    m.slots 320 = .custom (.parent x) ∧ m.slots 0 = v ∧
      m.state = .returned t x y := by
  dsimp only [Code.atSite]
  rw [operands,ok]
  exact ⟨rfl,rfl,rfl⟩

end Raw

end Caller

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
