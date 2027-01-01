module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshArgumentSource

@[expose] public section
/-! Prove the rotation, single-gate and prefix flags for every successful physical schedule call. -/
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
open HayateRustUllbc renaming Operand → ArgOp
open HayateRustUllbcHeap (operand)
open HayateRustUllbcMove (takeAll)
open Loop.Wiring.Scratch (allowed direct unchanged take_kept)
variable {args : List ArgOp} {op : ArgOp}
def ScheduleSite.rotation : ScheduleSite → Bool
  | .singleKey | .batchKey => false
  | _ => true

def ScheduleSite.single : ScheduleSite → Bool
  | .direct | .singleKey => true
  | _ => false

def ScheduleSite.prefixFlag : ScheduleSite → Bool
  | .prefixed => true
  | _ => false

theorem ScheduleSite.Checked.literal (cert : s.Checked lib f ps q e z rs ev)
    (run : Execution (handler lib fuel depth) lib.cleanup s.path.method post y (some 0) mem x ps)
    {lit : HayateRustUllbc.Literal} {ty : Nat}
    (arg : argumentAt s.path.method s.path.check n = some (.lit lit ty)) :
    e.request.values[n]? = some (HayateRustUllbcHeap.literal lit) := by
  obtain ⟨m,_,value⟩ := called_operand (cert.seen.valid run) cert.seen.pc cert.call.event
    (by cases s <;> rfl) arg
  exact value

theorem ScheduleSite.Checked.flags (cert : s.Checked lib f ps q e z rs ev)
    (run : Execution (handler lib fuel depth) lib.cleanup s.path.method post y (some 0) mem x ps) :
    e.request.values[5]? = some (.bits s.rotation.toNat) ∧
    e.request.values[6]? = some (.bits s.single.toNat) ∧
    e.request.values[7]? = some (.bits s.prefixFlag.toNat) ∧
    (s.single = true → e.request.values[4]? = some (.bits 1)) ∧
    (s.rotation = false → e.request.values[8]? = some (.bits 1)) := by
  refine ⟨cert.literal (lit := .bool s.rotation) (ty := 1848) run (by cases s <;> rfl),
    cert.literal (lit := .bool s.single) (ty := 1848) run (by cases s <;> rfl),
    cert.literal (lit := .bool s.prefixFlag) (ty := 1848) run (by cases s <;> rfl),?_,?_⟩
  · intro single
    exact cert.literal (lit := .uint .usize 1) (ty := 533) run
      (by cases s <;> cases single <;> rfl)
  intro switch
  exact cert.literal (lit := .uint .usize 1) (ty := 533) run
    (by cases s <;> cases switch <;> rfl)

theorem ScheduleSite.Checked.extension (cert : s.Checked lib f ps q e z rs ev)
    (run : Execution (handler lib fuel depth) lib.cleanup s.path.method post y (some 0) mem x ps) :
    e.request.values[3]? = (q.mem (.global 5)).present := by
  obtain ⟨m,kept,val⟩ := called_operand (cert.seen.valid run) cert.seen.pc cert.call.event
    (by cases s <;> rfl) (n := 3) (op := .copy (.global 5 533)) (by cases s <;> rfl)
  change _ = (m (.global 5)).present at val
  rw [val,kept.globals]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
