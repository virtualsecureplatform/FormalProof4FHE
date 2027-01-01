module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKeyRelay

@[expose] public section
/-! Follow the transcript, setup, proof and gate slice through both zero-block handoffs. -/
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
open HayateRustUllbcHeap (Root)
open HayateRustUllbcEffects (Change)
open HayateRustUllbcEffects (base destination follow store_away Path)
open HayateRustUllbcWriteback (Updates)
variable {key : Bool} {cs : List Change} {c : Change} {loans : List Path}
    {loc : Root} {more : List Nat}
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcExit (leave drop)
open Loop.Wiring.Scratch (direct allowed writable operation write_kept take_kept unchanged)
open Parents (AtExit Issued Prepared mutableAt)
variable {inv : Invocation} {exit : End} {bb : BasicBlock} {event : Option Receipt}
variable {pc : Option Nat}
open Loop.Wiring.Prelude (Walk)
open Loop (indexAt countWith)
open Parents (segment localPointer)
variable {pcs : List Nat} {back : Incoming} {origin : Heap}
open Parents (readPart)
variable {id tag slot : Nat}
variable {P : Heap → Prop} {exceptions : List Nat}
open Loop.Wiring.Prelude (Other Radix primitive keyPrior keyEntryPCs GateSlice okValue)
variable {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Prelude (keyPath_ok keyEntry_ok)
variable {m₀ : Heap}
open Parents (Nested Main Configuration switchAddress rotation switching switching_push
  ambient outer_push Counted Foreign Slicing)
variable {api : Surface} {packet : Datum} {ℓ : Nat} {a₀ a₁ : Addr}
theorem relay_starts (before : Before lib (relayId solo) 0 origin mem) : mem = origin := by
  apply (before.walk (pcs := []) (back := Parents.keysPrior) _ _ rfl).finish
  · cases solo <;> decide +kernel
  cases solo <;> decide

theorem KeyRelay.entered (relay : KeyRelay solo api packet k mem)
    (sent : Sends (relayId solo) 0 (keySite solo).path.method mem after)
    (fixed : value push packet = packet) (one : solo = true → k = 1) :
    KeyFrame solo k after ∧ KeyPacket api packet after := by
  obtain ⟨id,tx⟩ := relay.transcript
  obtain ⟨a,out,cfg,load⟩ := relay.setup
  obtain ⟨ℓ,cell,proof⟩ := relay.proof
  obtain ⟨mid,t,ys,ops,held,entered,args⟩ :=
    sent.unpack (keep := []) (by cases solo <;> rfl)
  have copy : ambient (keySite solo).path.method mem after := ⟨t,ys,held,entered⟩
  have through : mid (.localSlot 8) = .pointer (.root (.allocation (2*id))) none := by
    refine ops.extract (lo := 2) (len := 1) tx (by cases solo <;> rfl) ?_
    intro m h
    rw [←overwrite h]
    cases solo <;> rfl
  have setup : mid (.localSlot 10) = .pointer (migrate push a) none := by
    refine ops.extract (lo := 6) (len := 1) cfg (by cases solo <;> rfl) ?_
    intro m h
    rw [←overwrite h]
    cases solo <;> rfl
  have data : mid (.localSlot 14) = .pointer (Parents.switching api (2*ℓ+1)) none := by
    refine ops.extract (lo := 14) (len := 1) proof (by cases solo <;> rfl) ?_
    intro m h
    rw [←overwrite h]
    cases solo <;> rfl
  refine ⟨⟨⟨id,(args 0 8 (by cases solo <;> rfl)).trans (congrArg (value push) through)⟩,
    ⟨_,(args 2 10 (by cases solo <;> rfl)).trans (congrArg (value push) setup),secure_twice out,
      copy.load (a₀ := switchingConfig (migrate push a)) (outer_push _) load⟩,one,?_⟩,
    ⟨_,secure_input ℓ,(copy.cell cell).trans fixed,?_⟩⟩
  · rintro rfl
    obtain ⟨addr,len⟩ := relay.gates rfl
    have slice := ops.slice (lo := 8) (dst := 11) (a := 23415) (b := 108892) (c := 533)
      (e := 23423) len rfl rfl
    exact ⟨migrate push addr,(args 3 11 rfl).trans (congrArg (value push) slice)⟩
  rw [←switching_push]
  exact (args 6 14 (by cases solo <;> rfl)).trans (congrArg (value push) data)

theorem KeyRelay.finish (relay : KeyRelay solo api packet k mem)
    (call : Nested lib (relayId solo) 0 (keySite solo).path.method mem after)
    (fixed : value push packet = packet) (one : solo = true → k = 1) :
    KeyFrame solo k after ∧ KeyPacket api packet after := by
  obtain ⟨_,before,sent⟩ := call
  obtain rfl := relay_starts before
  exact relay.entered sent fixed one

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
