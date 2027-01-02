module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackRegions

@[expose] public section
/-! Compute the profile width and depth, and retain the exact padded gate bit count. -/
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
theorem SplitCalls.lane (calls : SplitCalls lib b)
    (step : Transition lib (stackFrame b) 34 mem after)
    (view : HelperAt .direct16 3 n root ptr mem) :
    after (.localSlot (widthReg b)) = .bits 8 := by
  obtain ⟨_,_,op⟩ := pure_step (d := widthReg b) (fn := 77) step calls.width
    (by cases b <;> rfl)
  have arg := op.ops.extract (lo := 3) (len := 1) (dst := widthReg b+1)
    (val := .pointer ptr none) view.arg (by cases b <;> rfl)
    (fun _ h => by rw [←overwrite h];cases b <;> rfl)
  have first := (op.moved 0 (widthReg b+1) (by cases b <;> rfl)).trans (congrArg some arg)
  have data := view.held (row_kept (op.saved [3] (by cases b <;> rfl))) (by decide)
  exact op.stored.trans (read_profile_word op.answer first data.width)

theorem StackInputs.read (init : StackInputs b k origin)
    (extra : SharedRows lib) (clean : lib.cleanup = Parents.discard)
    (calls : SplitCalls lib b)
    (prior : Before lib (stackFrame b) (stackPC b 110) origin mem) :
    mem (.localSlot (depthReg b)) = .bits (baseDepth b .batch) ∧
    mem (.localSlot (widthReg b)) = .bits 8 ∧
    mem (.localSlot (stackReg b 142)) = .bits (Nat.clog 2 k) := by
  obtain ⟨tx,root,ptr,start,free,view⟩ := init.helper
  obtain ⟨width,_,bits,depth,_⟩ := split_intervals b
  refine ⟨init.toStackBase.at_consumer extra clean prior depth (by cases b <;> rfl) ?_,
    init.toStackBase.at_consumer extra clean prior width (by cases b <;> rfl) ?_,
    init.toStackBase.at_consumer extra clean prior bits (by cases b <;> rfl) ?_⟩
  · intro m t seen step
    have held := extra.batch clean view start free seen (by cases b <;> decide)
    exact (calls.depth.read_base step (view.held held (by simp))).2
  · intro m t seen step
    have held := extra.batch clean view start free seen (by cases b <;> decide)
    exact calls.lane step (view.held held (by simp))
  intro m t seen step
  have active : stackPC b 73 ∈ rowPrior (stackFrame b) := by cases b <;> decide
  have current := extra.batch clean view start free seen active
  have safe := extra.at_site active (d := 3) (keep := [3,stackReg b 142])
    (by cases b <;> decide) (by cases b <;> decide)
  obtain ⟨_,_,ops₀⟩ := safe.exit List.mem_cons_self
    (current.address (by simp) view.root) clean step (by cases b <;> rfl) (by cases b <;> rfl)
  have log := (calls.depth.operands extra clean view start free init.gates init.fit init.log seen).2
  have exact₀ : Nat.clog 2 k % 2^32 % 2^64 = Nat.clog 2 k := by
    have := init.log
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [ops₀.slot_eq (by simp)]
  rename_i middle locals
  apply initial_ops locals (l := 2) (by cases b <;> rfl)
  conv => rhs; rw [←exact₀]
  rw [←overwrite log]
  cases b <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
