module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrProjectionViews

@[expose] public section
/-! Identify all six operands passed to the stacked equality test. -/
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

open NativeRootMessage (Digest)
open HayateRustVerifiers (role)
variable {ids : Fin 4 → Digest} {words : List ProfileWord} {cell : Nat}

variable {coins trials pt cur scs : List Datum} {oracle₀ : PureFn}

open Parents (localPointer)
variable {data : Datum} {aux₀ : Nat}

variable {ops₀ : LeafOperations}
variable {pulled : LeafQuery}

variable {total : List Datum → List Datum → Nat → Option Bool} {matrix : List Datum}
    {reps : List Datum} {rep : Datum} {targets : List Datum}

variable {chooseClaims : SelectClaims}

open Loop.Wiring.Prelude (okValue)
variable {claims : Datum}
variable {cut batch gateCols rawCols : List Datum} {n₁ : Nat} {aggregate : Datum}
variable {proj : ProjectionOps}
theorem ProjectionInput.gate_test (input : ProjectionInput b k ptr gateCols rawCols mem)
    (methods : ProjectionMethods lib b ops₀ proj)
    (trn : Transition lib (stackFrame b) (stackPC b 178) mem after)
    (query : mem (.localSlot (stackReg b 204)) = pulled.encode)
    (high : mem (.localSlot (stackReg b 196)) = .vector batch)
    (ref : mem (.localSlot (stackReg b 222)) = localPointer (stackReg b 204))
    (lanes : mem (.localSlot (stackReg b 224)) = .bits 8)
    (slots : mem (.localSlot (stackReg b 225)) = .bits (basisSlots b))
    (point : mem (.localSlot (stackReg b 226)) = localView (stackReg b 196) batch)
    (gates : mem (.localSlot (stackReg b 230)) = endView (gateField ptr) gateCols)
    (values : mem (.localSlot (stackReg b 235)) = endView (aggregateField ptr) rawCols) :
    SavedSlots [stackReg b 204] mem after ∧ ∃ result,
      proj.check pulled.encode (basisSlots b) batch gateCols rawCols = some result ∧
      after (.localSlot (stackReg b 221)) = leafReply 375 projectionFlag result := by
  obtain ⟨m,e,call⟩ := pure_step (d := stackReg b 221) (fn := 517) trn methods.check
    (by cases b <;> rfl)
  have args := call.ops.kept (keep := (testArgs b ++ [stackReg b 226,stackReg b 230]))
    (by cases b <;> rfl)
  have vector : m (.localSlot (stackReg b 234)) = endView (aggregateField ptr) rawCols :=
    call.ops.slice (lo := 0) (a := if b then 22497 else 55212) (b := 11274) (c := 533)
      (e := if b then 22496 else 55211) values (by cases b <;> rfl) (by cases b <;> rfl)
  have kept := call.saved (projectionKeep b) (by cases b <;> rfl)
  have arg0 := (call.moved 0 (stackReg b 222) (by cases b <;> rfl)).trans
    (congrArg some ((args.slot_eq (by cases b <;> decide)).trans ref))
  have arg1 := (call.moved 1 (stackReg b 224) (by cases b <;> rfl)).trans
    (congrArg some ((args.slot_eq (by cases b <;> decide)).trans lanes))
  have arg2 := (call.moved 2 (stackReg b 225) (by cases b <;> rfl)).trans
    (congrArg some ((args.slot_eq (by cases b <;> decide)).trans slots))
  have arg3 := (call.moved 3 (stackReg b 226) (by cases b <;> rfl)).trans
    (congrArg some ((args.slot_eq (by cases b <;> decide)).trans point))
  have arg4 := (call.moved 4 (stackReg b 230) (by cases b <;> rfl)).trans
    (congrArg some ((args.slot_eq (by cases b <;> decide)).trans gates))
  have arg5 := (call.moved 5 (stackReg b 234) (by cases b <;> rfl)).trans (congrArg some vector)
  have read : borrowOne e.taken (localPointer (stackReg b 204)) = some pulled.encode := by
    rw [localPointer,borrowOne,Addr.load,(kept.slot_eq List.mem_cons_self).trans query]
    rfl
  have slice := local_vector_view ((kept.slot_eq (by cases b <;> decide)).trans high)
  have tables : borrowSlice e.taken (endView (gateField ptr) gateCols) = some gateCols :=
    vector_view (input.tables.saved kept).read
  have columns : borrowSlice e.taken (endView (aggregateField ptr) rawCols) = some rawCols :=
    vector_view (input.columns.saved kept).read
  have result := call.answer
  simp only [ProjectionOps.compareGate,arg0,arg1,arg2,arg3,arg4,arg5,Option.bind_eq_bind,
    Option.bind_some,read,slice,tables,columns] at result
  obtain ⟨out,ran,eq⟩ := Option.bind_eq_some_iff.mp result
  exact ⟨call.kept (by cases b <;> rfl) (by cases b <;> decide),out,ran,
    call.stored.trans (Option.some.inj eq).symm⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
