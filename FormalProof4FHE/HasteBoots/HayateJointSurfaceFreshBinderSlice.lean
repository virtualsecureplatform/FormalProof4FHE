module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBinderSetup

@[expose] public section
/-! Trace the submitted switching coefficients through vector dereference and argument relocation. -/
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
open Loop.Wiring.Prelude (okValue decomp)
open Loop.Wiring (Wired)
variable {u : Nat}
open Loop (signal unequal Word)
open Loop.Wiring (taken)
open HayateRustUllbcEval (vectorLen)
open Loop.Wiring.Prelude (keyConfig switchingConfig)
variable {l : Nat}
def BinderSlice (d n : Nat) (mem : Heap) : Prop :=
  ∃ p, mem (.localSlot d) = .pointer p (some n)

theorem binder_slice (std : PreludeMethods lib radix other)
    (step : Transition lib 19 28 mem after)
    (proof : KeyPacket api packet mem) (data : DirectRow false api packet n) :
    BinderSlice 47 n after := by
  obtain ⟨ℓ,_,cell,ref⟩ := proof
  obtain ⟨rows,loaded,rfl⟩ := data mem ℓ cell
  let p := ScheduleSite.singleKey.digitRef (Parents.switching api ℓ)
  obtain ⟨q,_,_,valid,here,rfl,rfl⟩ := step
  obtain ⟨e,event,name,result,_,slot⟩ := Loop.produced (d := 47) (fn := 97) (j := 28) rfl valid here
  obtain ⟨m,sent⟩ := prepared_at valid here event
  have borrowed : m (.localSlot 48) = .pointer p none := by
    refine sent.ops.extract (lo := 8) (len := 2) ref rfl ?_
    intro before live
    rw [←overwrite live]
    rfl
  have active := ((sent.saved [] rfl).load (a₀ := p) (packet_outer false api ℓ)).trans loaded
  have read : derefVec e.taken e.request.values = some e.answer.value :=
    std.value _ _ _ _ _ _ _ _ rfl name result
  have loan := (sent.moved 0 48 rfl).trans (congrArg some borrowed)
  obtain ⟨ys,stored,arg⟩ := vector_argument read loan
  cases Datum.vector.inj (Option.some.inj (stored.symm.trans active))
  exact ⟨p,slot.trans arg⟩

theorem binder_enter (std : PreludeMethods lib radix other)
    (step : Transition lib 19 28 mem after) (setup : BinderSetup 36 mem)
    (slice : BinderSlice 47 n after) (sent : PreparedAt 19 30 after middle ev)
    (size : ev.request.values.length = (sourceBody 58).arity) :
    BinderSetup 3 (enter 58 ev.taken ev.request.values) ∧
    BinderSlice 7 n (enter 58 ev.taken ev.request.values) := by
  obtain ⟨a,ref,out,load⟩ := setup
  obtain ⟨p,arg⟩ := slice
  have kept := step.kept (keep := [36]) std.safe (by decide +kernel)
  have live := sent.ops.kept (keep := [36]) (by decide +kernel)
  have key := (live.slot_eq (by decide)).trans ((kept.slot_eq (by decide)).trans ref)
  have move := (sent.moved 2 36 rfl).trans (congrArg some key)
  have copy : ambient 58 mem (enter 58 ev.taken ev.request.values) :=
    ⟨_,_,(step.kept std.safe (keep := []) rfl).trans (sent.saved [] rfl),rfl⟩
  have loan : middle (.localSlot 46) = .pointer p (some n) :=
    sent.ops.slice (lo := 0) (a := 32134) (b := 7055) (c := 533) (e := 32133) arg rfl rfl
  have values := (sent.moved 6 46 rfl).trans (congrArg some loan)
  exact ⟨⟨migrate push a,MachineCode.arg size move,outer_push _,
    copy.load (a₀ := switchingConfig a) out load⟩,migrate push p,MachineCode.arg size values⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
