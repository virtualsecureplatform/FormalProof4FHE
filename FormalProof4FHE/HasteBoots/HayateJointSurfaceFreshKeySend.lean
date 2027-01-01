module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKeySlots

@[expose] public section
/-! Transport the dimensions through both vector dereferences into the checker request. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Sends Before)
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
variable {α S : Type} {i j k n d fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post after taken middle : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {lift : Bool}
    {keep : List Nat} {ptr : Addr} {raw : Datum} {cells : PortCells}
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcRelocate (map_eq)
variable {ys : List Datum} {req : Request}
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (observedSlot Transition)
open Parents (apart reborrow)
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open Loop.Wiring.Prelude (keyConfig switchingConfig)
variable {src dst ty off : Nat} {place : Place}
variable {solo : Bool}
theorem KeyReady.borrowed (start : KeyReady solo k mem)
    (ad : Scheduling lib f)
    (path : (keySite solo).borrow.Trail lib mem m₁ m₂ after) :
    KeyWords solo k after := by
  obtain ⟨_,_,first⟩ := pure_step path.roots (ad.roots (keySite solo).borrow)
    (d := (keySite solo).borrow.path.view) (fn := 137) (by cases solo <;> decide +kernel)
  have init := start.copied first.ops
  have saved := first.arguments (keyCopies solo) (by cases solo <;> rfl)
  have one : KeyWords solo k m₁ := by
    rw [first.post]
    exact init.kept (saved.write _ (by cases solo <;> decide))
  obtain ⟨_,_,second⟩ := pure_step path.stages (ad.stages (keySite solo).borrow)
    (d := (keySite solo).stageView) (fn := 139) (by cases solo <;> decide +kernel)
  have two := one.kept (second.kept (by cases solo <;> rfl) (by cases solo <;> decide))
  rcases path.layouts with ⟨_,rfl⟩ | ⟨j,bad,_⟩
  · exact two
  cases solo <;> contradiction

structure KeyRequest (k : Nat) (xs : List Datum) : Prop where
  ring : xs[0]? = some (.bits 1024)
  lwe : xs[1]? = some (.bits 728)
  digits : xs[2]? = some (.bits 13)
  gates : xs[4]? = some (.bits k)

theorem KeyWords.sent (words : KeyWords solo k q.mem)
    (cert : (keySite solo).Checked lib f ps q e z rs ev)
    (run : Execution (handler lib fuel depth) lib.cleanup (keySite solo).path.method
      post y (some 0) mem x ps) : KeyRequest k e.request.values := by
  have held := cert.send.ops.kept (keep := keyCopies solo) (by cases solo <;> rfl)
  have live := words.kept held
  constructor
  · rw [cert.send.moved 0 (keyWord solo) (by cases solo <;> rfl),live.ring]
  · rw [cert.send.moved 1 (keyWord solo + 1) (by cases solo <;> rfl),live.lwe]
  · rw [cert.send.moved 2 (keyWord solo + 2) (by cases solo <;> rfl),live.digits]
  cases solo with
  | true =>
    rw [live.direct rfl]
    exact (cert.flags run).2.2.2.1 rfl
  | false => rw [cert.send.moved 4 533 rfl,live.batch rfl]

theorem key_input
    (cert : (keySite solo).Checked lib f ps q e z rs ev)
    (run : Execution (handler lib fuel depth) lib.cleanup (keySite solo).path.method
      post y (some 0) mem x ps) (ad : Scheduling lib f) :
    ∃ p, Occurs ps (keySite solo).borrow.path.borrow p ∧
      (∀ k, KeyReady solo k p.mem → KeyRequest k e.request.values) := by
  have method : (keySite solo).borrow.path.method = (keySite solo).path.method := by
    cases solo <;> rfl
  have pc : (keySite solo).borrow.path.consume = (keySite solo).path.check := by
    cases solo <;> rfl
  obtain ⟨p,found,_,path⟩ := (keySite solo).borrow.trail (p := q) (by rw [method]; exact run)
    (by rw [pc]; exact cert.seen)
  exact ⟨p,found,fun k ready => (ready.borrowed ad path).sent cert run⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
