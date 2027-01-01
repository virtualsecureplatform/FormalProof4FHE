module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGuardedRuns

@[expose] public section
/-! State the switching frame invariant and track the live setup reference independently of the transcript. -/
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
open Loop.Wiring.Prelude (Other Methods Radix primitive keyPrior keyEntryPCs GateSlice okValue)
variable {radix : Radix} {other : Other}
structure KeyFrame (solo : Bool) (k : Nat) (mem : Heap) : Prop where
  transcript : HasTranscript mem
  setup : ∃ a, mem (.localSlot 3) = .pointer a none ∧ SecureRef true a ∧
    (switchingConfig a).load mem = some keyConfig
  direct : solo = true → k = 1
  batch : solo = false → GateSlice k mem 4

structure LiveKey (solo : Bool) (origin mem : Heap) : Prop where
  inputs : Shielded true [1,7] origin mem
  setup : ∃ a, mem (.localSlot (keyPointer solo)) = .pointer a none ∧
    SecureRef true a ∧ a.load mem = some keyConfig

structure LiveDimensions (solo : Bool) (k : Nat) (origin mem : Heap) : Prop
    extends LiveKey solo origin mem where
  digits : mem (.localSlot (keyDigitSlot solo)) = .bits 13
  gates : solo = false → mem (.localSlot 8) = .bits k

theorem LiveKey.transcript (live : LiveKey solo origin mem) (start : KeyFrame solo k origin) :
    HasTranscript mem := by
  obtain ⟨id,input⟩ := start.transcript
  exact ⟨id,(live.inputs.slot List.mem_cons_self).trans input⟩

theorem LiveKey.saved (live : LiveKey solo origin mem) (ok : Shielded true keep mem after)
    (one : 1 ∈ keep) (seven : 7 ∈ keep) (config : keyPointer solo ∈ keep) :
    LiveKey solo origin after := by
  obtain ⟨a,ref,secure,load⟩ := live.setup
  exact ⟨live.inputs.trans (ok.thin (by simpa using And.intro one seven)),
    a,(ok.slot config).trans ref,secure,(ok.load secure).trans load⟩

def watchKey (solo : Bool) := if solo then [1,7,8,54] else [1,7,8,46,47]

theorem LiveDimensions.saved_all (live : LiveDimensions solo k origin mem)
    (ok : Shielded true (watchKey solo) mem after) :
    LiveDimensions solo k origin after :=
  ⟨live.saved ok (by cases solo <;> decide) (by cases solo <;> decide) (by cases solo <;> decide),
    (ok.slot (by cases solo <;> decide)).trans live.digits,
    fun batch => (ok.slot (by cases solo <;> decide)).trans (live.gates batch)⟩

theorem LiveDimensions.ready (live : LiveDimensions solo k origin mem) (start : KeyFrame solo k origin) :
    KeyReady solo k mem := by
  obtain ⟨a,ref,secure,load⟩ := live.setup
  exact ⟨⟨a,ref,secure.outer,load⟩,live.digits,start.direct,live.gates⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
