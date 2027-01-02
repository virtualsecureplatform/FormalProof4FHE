module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSharedForms

@[expose] public section
/-! Trace the mutable transcript pointer and the independently allocated form vector across the wrappers. -/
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

theorem RowLive.sent
    (live : RowLive i ℓ tx origin) (safe : RowStorage lib)
    (site : i ∈ rowWrappers)
    (packet : Nested lib i (rowEnd i) k origin after)
    (direct : carries i (rowEnd i) 0 (rowTransmit i) = true)
    (stable : keeps [] i (rowEnd i) = true) :
    after (.localSlot 1) = txCell (2*tx+1) := by
  obtain ⟨_,prior,sent⟩ := packet
  obtain ⟨_,_,_,ops,_,rfl,args⟩ := sent.unpack stable
  exact (args 0 _ direct).trans (congrArg (value push) (safe.forwarded live site prior ops))

theorem JobStorage.prefix (storage : JobStorage lib)
    (prior : Before lib 22 j origin mem)
    (reach : j ∈ rowPrior 22 ∨ j = 34)
    (sub : keep.all stackParameters.contains = true)
    (code : (rowPrior 22).all (plainBlock keep 22) = true) :
    SavedSlots keep origin mem := by
  have at₀ : inInterval (rowPrior 22) 34 j = true := by
    rcases reach with yes | rfl
    · simp [inInterval,yes]
    rfl
  refine row_last (F := SavedSlots keep origin) (row_history prior at₀ (by decide +kernel)
    (by decide) ⟨fun _ => rfl,fun _ => rfl,rfl⟩ ?_)
  intro j m t inside _ held trn
  exact held.trans (unchanged_import trn storage.clean ((storage.protect j inside).restrict sub)
    (List.all_eq_true.mp code _ inside))

def FormPointer (slot root : Nat) (mem : Heap) :=
  ∃ n, mem (.localSlot slot) = .pointer (.root (.allocation root)) (some n)

theorem FormPointer.direct (view : FormPointer 5 root origin)
    (address : origin (.localSlot 1) = txCell tx)
    (packet : Nested lib 21 0 23 origin after) :
    after (.localSlot 1) = txCell (2*tx+1) ∧ atRow 5 (2*root+1) after := by
  obtain ⟨n,ptr⟩ := view
  obtain ⟨m,prior,sent⟩ := packet
  obtain rfl := row_origin prior rfl (by decide +kernel) (by decide)
  obtain ⟨_,_,_,ops,_,rfl,args⟩ := sent.unpack (keep := []) (by decide +kernel)
  have next := ops.extract (dst := 13) (lo := 9) (len := 1) (val := txCell tx)
    address rfl (fun _ ref => by rw [←overwrite ref]; rfl)
  have linear := ops.slice (dst := 17) (lo := 17) (a := 29058) (b := 19653) (c := 533)
    (e := 29099) ptr rfl rfl
  refine ⟨(args 0 13 rfl).trans (congrArg (value push) next),?_⟩
  rw [atRow,(args 4 17 rfl).trans (congrArg (value push) linear)]
  rfl

theorem FormPointer.stack (view : FormPointer 6 root origin)
    (storage : JobStorage lib) (packet : Nested lib 22 34 24 origin after) :
    atRow 5 (2*root+1) after := by
  obtain ⟨n,ptr⟩ := view
  obtain ⟨m,prior,sent⟩ := packet
  have saved := storage.prefix prior (.inr rfl) (keep := [6]) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,ops,_,rfl,args⟩ := sent.unpack (keep := []) (by decide +kernel)
  have linear := ops.slice (dst := 65) (lo := 5) (a := 40702) (b := 19653) (c := 533)
    (e := 40780) ((saved.slot_eq (by decide)).trans ptr) rfl rfl
  rw [atRow,(args 4 65 rfl).trans (congrArg (value push) linear)]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
