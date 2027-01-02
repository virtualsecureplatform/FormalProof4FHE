module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackReads

@[expose] public section
/-! Preserve the base depth across the proof and commitment checks, including their loops. -/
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
def depthLoop : Bool → List Nat
  | true => [34,36,38,40,42,43,46,49,53,56,58,59,61,62,63,67,71,75,80,85,90,96,101,105,
     109,114,119,124,127,130,132,133,137,142,146,150,154,160]
  | false => [34,36,38,40,41,43,44,45,49,53,57,62,67,72,78,83,87,91,96,101,106,109,112,
     114,115,119,124,128,132,136,142]

set_option maxHeartbeats 54000000 in
theorem depth_region (b : Bool) :
    tracedInterval (stackFrame b) 30 (stackPC b 65) (depthLoop b) = true ∧
    (depthLoop b).all (rowPrior (stackFrame b)).contains = true ∧
    (depthLoop b).all (plainBlock [3,depthReg b] (stackFrame b)) = true ∧
    (rowPrior (stackFrame b)).all
      (guarded [1,3,digitReg b 5] (rowMutable (stackFrame b)) (stackFrame b)) = true := by
  cases b <;> decide +kernel

theorem SharedRows.batch (extra : SharedRows lib) (clean : lib.cleanup = Parents.discard)
    (view : HelperAt .direct16 3 n root ptr origin)
    (start : origin (.localSlot 1) = txCell tx) (free : tx ≠ root)
    (prior : Before lib (stackFrame b) j origin mem)
    (inside : j ∈ rowPrior (stackFrame b)) :
    RowKept [1,3,digitReg b 5] root origin mem :=
  extra.wrapper clean view.root start free prior (.inl inside)
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
    (by simp) (by simp) (by cases b <;> decide) (depth_region b).2.2.2

theorem BatchDepth.at_padding (calls : BatchDepth lib b) (extra : SharedRows lib)
    (clean : lib.cleanup = Parents.discard)
    (view : HelperAt .direct16 3 n root ptr origin)
    (start : origin (.localSlot 1) = txCell tx) (free : tx ≠ root)
    (prior : Before lib (stackFrame b) (stackPC b 65) origin mem) :
    mem (.localSlot (depthReg b)) = .bits n := by
  obtain ⟨region,inside,code,_⟩ := depth_region b
  suffices atRow 3 root mem ∧ mem (.localSlot (depthReg b)) = .bits n from this.2
  refine interval_fact (F := fun m => atRow 3 root m ∧
    m (.localSlot (depthReg b)) = .bits n)
    prior region (by cases b <;> decide) (by cases b <;> decide) ?_ ?_
  · intro m t at₀ step
    have kept := extra.batch clean view start free at₀ (by cases b <;> decide)
    exact calls.read_base step (view.held kept (by simp))
  intro j m t zone _ data step
  obtain ⟨fixed,loans⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp code _ zone)
  have ref := extra.at_site (List.contains_iff_mem.mp (List.all_eq_true.mp inside _ zone))
    (d := 3) (keep := [3,depthReg b]) (by cases b <;> decide) (by cases b <;> decide)
  have held := row_transition step List.mem_cons_self data.1 ref clean (no_row_loans loans) fixed
  exact ⟨held.address List.mem_cons_self data.1,
    (held.slot_eq (List.mem_cons_of_mem _ List.mem_cons_self)).trans data.2⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
