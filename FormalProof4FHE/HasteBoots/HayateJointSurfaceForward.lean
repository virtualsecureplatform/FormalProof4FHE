module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLift

@[expose] public section
/-! Call the nested verifier with all six operands. Keep the parent pointer in slot 320 across the reborrow and carry back both transcripts on success. -/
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
abbrev Backend := Code Item Record

def supplied : Option ArrayView → Slot
  | none => .absent
  | some layout => .present layout.cell

def frame (a : Job Item) (s : Slot) (h : Record) : Option ArrayView → Site Item Record
  | none => ⟨0,[(1,a.params),(2,.ptr 320),(3,a.roots.cell),(4,a.stages.cell),
                (5,a.proof),(320,s)],h⟩
  | some layout => ⟨0,(5,layout.cell)::a.main s,h⟩

def transfer (m : Locals Item Record) (r : Slot × Record) : Slot × Locals Item Record :=
  let mem := {m with state := r.2}
  match r.2 with
  | .returned _ parent _ => (r.1,mem.write 320 (.custom (.parent parent)))
  | _ => (r.1,mem)

def invoke (sub : Backend) (i : ℕ) (args : List Slot) (m : Locals Item Record) :
    Reply Item Record :=
  match i,args with
  | 454,[params,.ptr 320,roots,stages,layout,proof] =>
    let entry : Site Item Record := ⟨0,[(5,layout),(1,params),(2,.ptr 320),(3,roots),
      (4,stages),(6,proof),(320,m.slots 320)],m.state⟩
    (sub.normal entry).map (transfer m)
  | _,_ => none

def wrapper (sub : Backend) (layouts : Option ArrayView) : Backend :=
  ⟨if layouts.isSome then lift else plain,fun _ => .empty,invoke sub⟩

variable (sub : Backend) (a : Job Item) (s : Slot) (h : Record)
    (layouts : Option ArrayView)

def inner := ({a with supplied := supplied layouts}).entry s h
def beforeCall (b : Bank Item) :=
  (wrapper sub layouts).before (frame a s h layouts) b 0 0

theorem plain_layout (b : Bank Item) :
    (beforeCall sub a s h none b).slots 10 = .absent := by
  apply congrArg (Cell.data 0)
  funext j
  cases j <;> rfl

theorem lift_layout (b : Bank Item) (l : ArrayView) :
    (beforeCall sub a s h (some l) b).slots 11 = .present l.cell := by
  apply congrArg (Cell.data 1)
  funext j
  cases j <;> rfl

theorem operands (b : Bank Item) :
    (wrapper sub layouts).run (frame a s h layouts) b 1 =
      Source.resume 2 0 ((sub.normal (inner a s h layouts)).map
        (transfer (beforeCall sub a s h layouts b))) := by
  cases layouts with
  | none =>
    have eq : inner a s h none =
        ({a with supplied := (beforeCall sub a s h none b).slots 10}).entry s h := by
      rw [plain_layout]
      rfl
    rw [eq]
    rfl
  | some l =>
    have eq : inner a s h (some l) =
        ({a with supplied := (beforeCall sub a s h (some l) b).slots 11}).entry s h := by
      rw [lift_layout]
      rfl
    rw [eq]
    rfl

end Raw

end Caller

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
