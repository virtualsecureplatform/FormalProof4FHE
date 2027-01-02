module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryBatchRegion

@[expose] public section
/-! Recover the index, profile and table loan in every FnMut argument tuple and transfer the captured transcript. -/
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
set_option maxRecDepth 62000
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
open NativeRootMessage (Digest)
open Parents (Locals readPart ambient)
open Loop.Wiring.Scratch (splitSteps locals_kept)
variable {ids : Fin 4 → Digest} {lo len cell : Nat} {m : Heap} {arg body : Datum}
open HayateRustUllbcEffects (base)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (away root_eq)
open Parents (Prepared)
variable {pin total : Nat} {table₀ : Addr} {fields₀ : HeaderData}
    {dims : Dimensions} {test₀ : DigitTest} {mid₀ : Heap}
def tableRef := migrate push tablePointer

def callbackTuple (n : Nat) (ptr : Addr) : Datum :=
  .tuple [.bits n,.pointer ptr none,.pointer tableRef none]

theorem visitor_tuple (ops : FixedArgs 64 4 mem m xs)
    (args : VisitorInput pin mem ptr num width)
    (ready : Visitor.known.Loaded total (Visitor.keyCell pin) [] mem)
    (idx : Loop.Word mem 7 n) :
    xs[1]? = some (callbackTuple n ptr) := by
  rw [ops.moved 1 17 rfl]
  obtain ⟨b,h,done⟩ := ops.ops
  have result : ((source 64 4).bind (fun b => localSteps b.body mem)).map
      (fun r => r (.localSlot 17)) = some (m (.localSlot 17)) := by
    rw [h,Option.bind_some,done]
    rfl
  rw [←overwrite args.ref,←overwrite args.tables,←overwrite ready.ref,←overwrite idx.1] at result
  exact result.symm

def activeCell := workerCell 78

def callbackTx (pin : Nat) := 2 * Visitor.keyCell pin + 1

structure CallbackInput (pin : Nat) (mem : Heap) (ptr : Addr) (num width n : Nat) : Prop where
  recv : mem (.localSlot 1) = allocated activeCell
  cap : mem (.allocation activeCell) = captured 647 (callbackTx pin) []
  args : mem (.localSlot 2) = value push (callbackTuple n ptr)
  profile : QueryProfile mem (migrate push ptr) num width

theorem visitor_enter
    (ops : FixedArgs 64 4 mem m xs)
    (args : VisitorInput pin mem ptr num width)
    (ready : Visitor.known.Loaded total (Visitor.keyCell pin) [] mem)
    (idx : Loop.Word mem 7 n) (held : SavedSlots [2,3,5] mem after)
    (size : xs.length = (sourceBody 78).arity) :
    CallbackInput pin (enter 78 after xs) ptr num width n := by
  have ref := Visitor.receiver (g := .known) ops ready.ref
  have body := visitor_tuple ops args ready idx
  exact ⟨MachineCode.arg size ref,
    (mirror 78 _ xs _).trans (congrArg (value push) ((held.allocations _).trans ready.fields)),
    MachineCode.arg size body,args.profile.enter ⟨after,xs,held.thin (by simp),rfl⟩⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
