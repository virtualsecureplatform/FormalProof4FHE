module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackRing

@[expose] public section
/-! Certify liveness of the width, coordinate split and gate bit count up to the stacked handoff. -/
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

variable {depth₀ gates : Nat}
open Parents (Existing)
variable {gates₀ : List Datum} {labels : List Nat} {cl : Datum}
variable {sourcePC destPC d₀ : Nat}
structure StackInputs (b : Bool) (k : Nat) (origin : Heap) : Prop
    extends StackBase b (baseDepth b .batch) k origin where
  ring : b = true → origin (.localSlot 4) = .bits 1024

def widthReg (b : Bool) := depthReg b + 2

structure SplitCalls (lib : Imports S) (b : Bool) : Prop where
  depth : BatchDepth lib b
  width : ReadOnlyAt lib (stackFrame b) 34 (profileReader 1)
  power : ReadOnlyAt lib (stackFrame b) 36 positiveLog
  ring : b = true → ReadOnlyAt lib 14 53 positiveLog

def splitBase (b : Bool) := if b then 10 else 11

def widthInterval : Bool → List Nat
  | true =>
    [36,38,40,42,43,46,49,53,56,58,59,61,62,63,65,67,69,71,73,
   75,77,80,81,85,86,90,91,96,98,101,102,105,106,109,114,119,124,127,130,
   132,133,137,142,146,150,154,160]
  | false =>
    [36,38,40,41,43,44,45,47,49,51,53,55,57,59,62,63,67,68,72,
   73,78,80,83,84,87,88,91,96,101,106,109,112,114,115,119,124,128,132,136,
   142]

def splitInterval : Bool → List Nat
  | true =>
    [58,59,61,62,63,65,67,69,71,73,75,77,80,81,85,86,90,91,96,
   98,101,102,105,106,109,114,119,124,127,130,132,133,137,142,146,150,154,160]
  | false =>
    [40,41,43,44,45,47,49,51,53,55,57,59,62,63,67,68,72,73,78,
   80,83,84,87,88,91,96,101,106,109,112,114,115,119,124,128,132,136,142]

def readingSites (b : Bool) (src dst d : Nat) (pcs : List Nat) :=
  tracedInterval (stackFrame b) src dst pcs &&
  pcs.all (rowPrior (stackFrame b)).contains &&
  pcs.all (plainBlock [3,d] (stackFrame b)) &&
  [3,d].all (sharedSlots (stackFrame b)).contains

set_option maxHeartbeats 125000000 in
theorem split_intervals (b : Bool) :
    readingSites b 34 (stackPC b 110) (widthReg b) (widthInterval b) = true ∧
    readingSites b (stackPC b 56) (stackPC b 110) (stackReg b 65) (splitInterval b) = true ∧
    readingSites b (stackPC b 73) (stackPC b 110) (stackReg b 142) (depthSuffix b) = true ∧
    readingSites b 30 (stackPC b 110) (depthReg b) (34::widthInterval b) = true ∧
    (rowPrior 14).all (guarded [1,3,4] [] 14) = true := by
  cases b <;> decide +kernel

theorem StackBase.at_consumer (init : StackBase b n k origin)
    (extra : SharedRows lib) (clean : lib.cleanup = Parents.discard)
    (prior : Before lib (stackFrame b) destPC origin mem)
    (region : readingSites b sourcePC destPC d₀ pcs = true)
    (start₀ : inInterval pcs destPC 0 = false)
    (made : ∀ m t, Before lib (stackFrame b) sourcePC origin m →
      Transition lib (stackFrame b) sourcePC m t → t (.localSlot d₀) = .bits h) :
    mem (.localSlot d₀) = .bits h := by
  obtain ⟨tx,root,ptr,start,free,view⟩ := init.helper
  simp only [readingSites,Bool.and_eq_true] at region
  obtain ⟨⟨⟨region,inside⟩,code⟩,allowed⟩ := region
  apply interval_fact (F := fun m => m (.localSlot d₀) = .bits h)
    prior region (by cases b <;> decide) start₀ made
  intro j m t zone older data step
  obtain ⟨fixed,loans⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp code _ zone)
  have active := List.contains_iff_mem.mp (List.all_eq_true.mp inside _ zone)
  have current := extra.batch clean view start free older active
  have safe := extra.at_site active (d := 3) (by cases b <;> decide) allowed
  have held := row_transition step List.mem_cons_self (current.address (by simp) view.root)
    safe clean (no_row_loans loans) fixed
  exact (held.slot_eq (by simp)).trans data

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
