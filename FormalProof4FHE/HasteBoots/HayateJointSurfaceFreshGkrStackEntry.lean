module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackRecord

@[expose] public section
/-! Relocate the stacked helper and separate its fresh cell from the transcript. -/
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
theorem stacked_fields (stack : ver ≠ .direct16)
    (arg : mem (.localSlot 2) = .pointer (.root (.allocation 50)) none)
    (cell : mem (.allocation 50) = value push (stackedCell ptr n)) :
    HelperAt ver 2 n 50 (.root (.allocation 50)) mem := by
  have eq : replace mem (.allocation 50) (value push (stackedCell ptr n)) = mem := by
    funext d
    by_cases same : d = .allocation 50
    · subst d
      exact (root_eq ..).trans cell.symm
    exact away same
  refine ⟨arg,rfl,?_,?_⟩ <;> rw [←eq] <;> cases ver <;> first | rfl | contradiction

theorem InnerParams.stacked (params : InnerParams n origin) (stack : ver ≠ .direct16)
    (service : StackLog lib) (storage : JobStorage lib) (safe : RowStorage lib)
    (live : RowLive 22 ℓ t origin)
    (size : origin (.localSlot 3) = .bits depth₀) (small : depth₀+3 < 2^64)
    (second : Nested lib 22 34 24 origin after) (exit₀ : after (.localSlot 1) = txCell tx) :
    ∃ root ptr, tx ≠ root ∧ HelperAt ver 2 (depth₀+3) root ptr after := by
  have next := live.sent safe (by decide) second rfl rfl
  have same := tx_unique (exit₀.symm.trans next)
  obtain ⟨_,_,ptr,_,_,view⟩ := params.shared
  obtain ⟨m,prior,sent⟩ := second
  obtain ⟨cell,loan⟩ := service.assembled storage view size small prior
  obtain ⟨mid,m',args,ops,kept,rfl,slots⟩ := sent.unpack (keep := [25]) rfl
  have pushed := mirror 24 m' args (.localSlot 25)
  rw [(kept.slot_eq (by decide)).trans cell] at pushed
  have borrow := ((ops.kept (keep := [58]) rfl).slot_eq (by decide)).trans loan
  refine ⟨50,_,by omega,stacked_fields (ptr := ptr) stack ?_ pushed⟩
  exact (slots 1 58 rfl).trans (congrArg (value push) borrow)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
