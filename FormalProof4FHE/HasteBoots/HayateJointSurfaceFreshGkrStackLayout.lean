module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackCoordinates

@[expose] public section
/-! Recover both split operands, the helper geometry and basis size before the stacked algebra call. -/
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
theorem StackInputs.split (init : StackInputs b k origin)
    (extra : SharedRows lib) (clean : lib.cleanup = Parents.discard)
    (calls : SplitCalls lib b)
    (prior : Before lib (stackFrame b) (stackPC b 110) origin mem) :
    mem (.localSlot (stackReg b 65)) = .bits (splitBase b) := by
  obtain ⟨tx,root,ptr,start,free,view⟩ := init.helper
  apply init.toStackBase.at_consumer extra clean prior (split_intervals b).2.1
    (by cases b <;> rfl)
  intro m t seen step
  have active : stackPC b 56 ∈ rowPrior (stackFrame b) := by cases b <;> decide
  have current := extra.batch clean view start free seen active
  have safe := extra.at_site active (d := 3) (keep := [3,stackReg b 65])
    (by cases b <;> decide) (by cases b <;> decide)
  obtain ⟨_,ops,save⟩ := safe.exit List.mem_cons_self
    (current.address (by simp) view.root) clean step (by cases b <;> rfl) (by cases b <;> rfl)
  rw [save.slot_eq (by simp)]
  cases b
  · obtain ⟨a,c⟩ := init.switch_log extra clean calls seen
    apply initial_ops ops (l := 4) rfl
    rw [←overwrite a,←overwrite c]
    rfl
  apply initial_ops ops (l := 2) rfl
  rw [←overwrite (init.rotation_log extra clean calls seen)]
  rfl

def splitSlots (b : Bool) := [depthReg b,widthReg b,slotReg b,stackReg b 65,stackReg b 142]

structure SplitParams (b : Bool) (k : Nat) (mem : Heap) : Prop where
  depth : mem (.localSlot (depthReg b)) = .bits (baseDepth b .batch)
  width : mem (.localSlot (widthReg b)) = .bits 8
  slots : mem (.localSlot (slotReg b)) = .bits (basisSlots b)
  first : mem (.localSlot (stackReg b 65)) = .bits (splitBase b)
  bits : mem (.localSlot (stackReg b 142)) = .bits (Nat.clog 2 k)

theorem SplitParams.kept (input : SplitParams b k mem)
    (keep : ∀ d ∈ splitSlots b, after (.localSlot d) = mem (.localSlot d)) :
    SplitParams b k after :=
  ⟨(keep _ (by simp [splitSlots])).trans input.depth,
    (keep _ (by simp [splitSlots])).trans input.width,
    (keep _ (by simp [splitSlots])).trans input.slots,
    (keep _ (by simp [splitSlots])).trans input.first,
    (keep _ (by simp [splitSlots])).trans input.bits⟩

theorem StackInputs.layout (init : StackInputs b k origin)
    (extra : SharedRows lib) (storage : RowStorage lib)
    (calls : SplitCalls lib b) (service : SlotMethods lib radix)
    (std : PreludeMethods lib radix other) (plan : BasisPlan radix other)
    (live : RowLive (stackFrame b) ℓ tx origin) (basis : BasisAt b origin)
    (prior : Before lib (stackFrame b) (stackPC b 110) origin mem) :
    SplitParams b k mem := by
  obtain ⟨depth,width,bits⟩ := init.read extra storage.clean calls prior
  exact ⟨depth,width,service.atBorrow std plan storage live basis prior,
    init.split extra storage.clean calls prior,bits⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
