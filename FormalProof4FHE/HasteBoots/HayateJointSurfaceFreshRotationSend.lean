module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRotationCopy

@[expose] public section
/-! Follow the copied rotation sizes through all three slice loans into the schedule call. -/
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
open Parents (Nested ambient outer_push Foreign Existing walk_kept retain)
open Loop.Wiring.Prelude (Walk Other)
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {origin : Heap} {api : Surface} {ℓ : Nat} {num : Option Nat}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcStore (replace root_eq)
variable {src dst tmp off ty ty' : Nat} {place : Place}
open Loop.Wiring.Prelude (Radix GateSlice)
open Loop (indexAt countWith)
open Parents (Main rotation switching Front)
variable {solo : Bool} {packet : Datum} {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Prelude (mainConfig rotationConfig rotPath prePath rotPrior prePrior
  rotPath_ok prePath_ok rotEntryPCs preEntryPCs rotCfgPCs preCfgPCs rotEntry_ok preEntry_ok
  rotCfg_ok preCfg_ok)
variable {ad : StatementAdapters}
open Parents (Prepared)
open HayateRustUllbcStore (away)
theorem RotationBorrow.words (start : RotationBorrow v k mem) (adapters : Scheduling lib f)
    (path : (rootBorrow true v true).Trail lib mem m₁ m₂ after) : RotationWords v k after := by
  let bs := rootBorrow true v true
  obtain ⟨_,_,first⟩ := pure_step path.roots (adapters.roots bs)
    (d := bs.path.view) (fn := 137) (by cases v <;> rfl)
  have init := start.copied first.ops
  have saved := first.arguments (rCopies v) (by cases v <;> rfl)
  have one : RotationWords v k m₁ := by
    rw [first.post]
    exact init.kept (saved.write _ (by cases v <;> decide))
  obtain ⟨_,_,second⟩ := pure_step path.stages (adapters.stages bs)
    (d := bs.path.view+4) (fn := 139) (by cases v <;> rfl)
  have two := one.kept (second.kept (by cases v <;> rfl) (by cases v <;> decide))
  rcases path.layouts with ⟨bad,_⟩ | ⟨j,layout,step⟩
  · cases v <;> contradiction
  obtain ⟨_,_,last⟩ := pure_step step (adapters.layouts bs j layout)
    (d := bs.path.view+8) (fn := 141) (by cases v <;> cases layout <;> rfl)
  exact two.kept (last.kept (by cases v <;> cases layout <;> rfl) (by cases v <;> decide))

structure RotationRequest (k : Nat) (xs : List Datum) : Prop where
  ring : xs[0]? = some (.bits 1024)
  lwe : xs[1]? = some (.bits 728)
  digits : xs[2]? = some (.bits 8)
  gates : xs[4]? = some (.bits k)
  height : xs[8]? = some (.bits 8)

theorem RotationWords.sent (words : RotationWords v k q.mem)
    (cert : (collectorSite true v).Checked lib f ps q e z rs ev)
    (run : Execution (handler lib fuel depth) lib.cleanup (collectorSite true v).path.method
      post y (some 0) mem x ps) : RotationRequest k e.request.values := by
  have held := cert.send.ops.kept (keep := rCopies v) (by cases v <;> rfl)
  have live := words.kept held
  constructor
  · rw [cert.send.moved 0 (rWord v) (by cases v <;> rfl),live.ring]
  · rw [cert.send.moved 1 (rWord v+1) (by cases v <;> rfl),live.lwe]
  · rw [cert.send.moved 2 (rWord v+2) (by cases v <;> rfl),live.digits]
  · by_cases single : v = .direct16
    · subst v
      rw [live.single rfl]
      exact (cert.flags run).2.2.2.1 rfl
    rw [cert.send.moved 4 (rWord v+3) (by cases v <;> first | rfl | contradiction),live.gates single]
  rw [cert.send.moved 8 (rHeight v) (by cases v <;> rfl),live.height]

theorem RotationNumbers.request (nums : RotationNumbers lib pick entry k)
    (init : RotationOrigin lib entry (some 8)) (adapters : LayoutMethods lib)
    (safe : ReadOnly lib) (schedule : Scheduling lib f)
    (visit : VisitedFrame lib pick entry fuel depth (collectorSite true v).path.method
      x mem xs post ans y a ps)
    (cert : (collectorSite true v).Checked lib f ps q e z rs ev) :
    RotationRequest k e.request.values := by
  have run := visit.2.2.2
  have method : (rootBorrow true v true).path.method =
      (collectorSite true v).path.method := by cases v <;> rfl
  have pc : (rootBorrow true v true).path.consume =
      (collectorSite true v).path.check := by cases v <;> rfl
  obtain ⟨p,found,_,trail⟩ := (rootBorrow true v true).trail (p := q)
    (by rw [method]; exact run) (by rw [pc]; exact cert.seen)
  rw [collector_method] at visit
  have heights := nums.height init adapters safe visit found
  exact (heights.words schedule trail).sent cert run

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
