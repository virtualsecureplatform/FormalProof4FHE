module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSlotView

@[expose] public section
/-! Push the slot-builder count through stacked_oracles into algebra verifier argument three. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 135000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open Erasure (State written)
open HayateRustUllbcStore (replace)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcHashState (encode)
open HayateRustTokens (Token)
open Wire (Bytes)
open Loop.Wiring.Prelude (okValue)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {test : Heap → Prop} {compute : PairMethod} {label : Bytes}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
open Loop.Wiring.Prelude (ReadOnly)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
variable {pp : Addr} {q : Datum}
open Loop (Incoming uniqueFrom)
variable {ps : List (Passage S)} {p p' e : Passage S} {back : Incoming} {ev : Receipt}
    {a : Call α} {id tag : Nat}
open HayateRustUllbcEval (tagOrBits)
open HayateRustEntry (Entry)
open Parents (Nested Sends carries apart reborrow keeps)
open HayateRustUllbcEffects (base destination)
open HayateRustUllbcStore (away root_eq)
variable {ver : Entry} {b : Bool}
    {more dead cleanup marks₀ : List Nat} {inner m : Heap} {tx ℓ : Nat}

open Loop (Word)
variable {w h n₀ : Nat} {op : Nat → Datum} {r : Root}

variable {calls : BindGeometry lib ver}

open Parents (Locals readPart)
open Loop.Wiring (front)
open Loop.Wiring.Scratch (splitSteps)
variable {job : IssueArgs}

variable {g : AlgebraArgs} {root : Nat}

variable {make : JobBuilder} {js : JobSite} {middle : Heap}

open Loop.StdLib (range)
variable {count₀ : Nat}

variable {off v₀ : Nat}

theorem StackedVectors.commitment_count (service : StackedVectors lib)
    (boundary : origin (.localSlot 4) = .bits n)
    (prior : Before lib 22 22 origin mem)
    (step : Transition lib 22 22 mem after) : VectorSize 40 n after := by
  obtain ⟨ev,m,_,_,_,_,_,prepared,frame,saved⟩ :=
    child_frame (k := 62) (d := 40) step (by decide +kernel)
  have held := stable_entry prior service.storage.clean service.storage.count stable_fields.1
  have input : m (.localSlot 43) = .bits n :=
    copied_slot (off := 8) prepared.ops ((held.slot_eq List.mem_cons_self).trans boundary)
      (by decide +kernel) rfl
  have init : enter 62 ev.taken ev.request.values (.localSlot 2) = .bits n :=
    (prepared.argument (n := 1) (d := 43) frame.size (by decide +kernel)).trans
      (congrArg (value push) input)
  obtain ⟨xs,out,cap⟩ := service.vectors.exact_size frame init
  exact ⟨xs,saved.trans out,cap⟩

theorem StackedVectors.exact_registry (service : StackedVectors lib)
    (boundary : origin (.localSlot 4) = .bits n)
    (call : Nested lib 22 34 24 origin after) : SliceSize 3 n after := by
  obtain ⟨mem,prior,sent⟩ := call
  obtain ⟨_,seen,walk⟩ := prior.segment (back := stackedBack) (srcPC := 22) (pcs := [22,26,29,32])
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨_,step,walk⟩ := walk.uncons
  obtain ⟨_,slice,walk⟩ := walk.uncons
  obtain ⟨_,gather,last⟩ := walk.uncons
  have commitments := service.commitment_count boundary seen step
  have first := commitments.view slice service.slice (dst := 48) (fn := 97) (d := 49) (off := 12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (fun _ => rfl)
  have gathered := service.parameters.exact_size gather first (dst := 44) (fn := 1040) (d := 47)
    (u := 33242) (v₀ := 7055) (h := 533) (t := 33241)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  have second := gathered.view last.single service.borrow (dst := 61) (fn := 1041) (d := 62)
    (off := 18) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (fun _ => rfl)
  exact second.cross sent (n := 2) (d := 60) (off := 0)
    (u := 40774) (v₀ := 40771) (h := 533) (t := 40773)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
