module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrProjectionReturn

@[expose] public section
/-! Describe the stacked split, scalar query and projection equality using actual call operands. -/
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
structure ProjectionOps where
  split : List Datum → Nat → Nat → Option (List Datum × List Datum)
  check : Datum → Nat → List Datum → List Datum → List Datum → Option (Option Bool)

def splitAnswer (sc gs : List Datum) := Datum.tuple [.vector sc,.vector gs]

def ProjectionOps.partition (op : ProjectionOps) : PureFn := fun m xs => do
  let point ← borrowSlice m (← xs[0]?)
  let .bits at₀ ← xs[1]? | none
  let .bits num ← xs[2]? | none
  let pair ← op.split point at₀ num
  return splitAnswer pair.1 pair.2

def ProjectionOps.compareGate (op : ProjectionOps) : PureFn := fun m xs => do
  let q ← borrowOne m (← xs[0]?)
  let .bits 8 ← xs[1]? | none
  let .bits width ← xs[2]? | none
  let gate ← borrowSlice m (← xs[3]?)
  let tables ← borrowSlice m (← xs[4]?)
  let values ← borrowSlice m (← xs[5]?)
  return leafReply 375 projectionFlag (← op.check q width gate tables values)

structure ProjectionMethods (lib : Imports S) (b : Bool) (ops₀ : LeafOperations)
    (op : ProjectionOps) : Prop where
  point : ReadOnlyAt lib (stackFrame b) (stackPC b 138) derefVec
  partition : ReadOnlyAt lib (stackFrame b) (stackPC b 144) op.partition
  low : ReadOnlyAt lib (stackFrame b) (stackPC b 148) derefVec
  scalar : ReadOnlyAt lib (stackFrame b) (stackPC b 152) ops₀.query
  high : ReadOnlyAt lib (stackFrame b) (stackPC b 169) derefVec
  gates : ReadOnlyAt lib (stackFrame b) (stackPC b 173) derefVec
  columns : ReadOnlyAt lib (stackFrame b) (stackPC b 176) derefVec
  check : ReadOnlyAt lib (stackFrame b) (stackPC b 178) op.compareGate

def gateField (p : Addr) := p.field (.adt 186 none) 2
def aggregateField (p : Addr) := lookupField (p.field (.adt 186 none) 1) 3

structure ProjectionInput (b : Bool) (k : Nat) (ptr : Addr) (gateCols rawCols : List Datum)
    (mem : Heap) : Prop extends SplitParams b k mem where
  proof : mem (.localSlot (rowSlot (stackFrame b))) = .pointer ptr none
  tables : OuterRead (gateField ptr) (.vector gateCols) mem
  columns : OuterRead (aggregateField ptr) (.vector rawCols) mem

theorem ProjectionInput.kept (state : ProjectionInput b k ptr gateCols rawCols mem)
    (saved : SavedSlots (splitKeep b) mem after) :
    ProjectionInput b k ptr gateCols rawCols after :=
  ⟨state.toSplitParams.kept (fun _ h => saved.slot_eq (List.mem_cons_of_mem _ h)),
    (saved.slot_eq List.mem_cons_self).trans state.proof,state.tables.saved saved,
    state.columns.saved saved⟩

structure ProjectedAt (b : Bool) (k : Nat) (ops₀ : LeafOperations) (op : ProjectionOps)
    (pt gateCols rawCols cut batch : List Datum) (q : LeafQuery) : Prop where
  split : op.split pt (splitBase b) (Nat.clog 2 k) = some (cut,batch)
  scalar : ops₀.scalar (baseDepth b .batch) cut = some (some q)
  checked : op.check q.encode (basisSlots b) batch gateCols rawCols = some (some true)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
