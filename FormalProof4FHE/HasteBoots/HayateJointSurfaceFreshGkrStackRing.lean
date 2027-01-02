module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrPairRegistry

@[expose] public section
/-! Recover the rotation modulus length passed by the two stacked verifier entry points. -/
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
theorem AtEntry.stack_ring (entered : AtEntry lib pick entry 14 after)
    (init : KeyOrigin lib entry packet k) (numbers : RotationNumbers lib pick entry k) :
    after (.localSlot 4) = .bits 1024 := by
  obtain ⟨i,j,_,seen,allowed,_,prior,sent⟩ := entered.nonRoot
    (by cases entry.api <;> decide)
    (fun i j => rowAllowed i j 14 = true)
    (fun top hit term target => row_allowed top hit term target)
  obtain ⟨_,_,_,_,_,_,parent,rfl⟩ := seen
  simp only [rowAllowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allowed
  rcases allowed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have ready := numbers .batch _ _ _ _ _ _ _ _ parent prior (by decide)
    obtain ⟨_,ref,out,cfg⟩ := (ready.existing
      (rotation_saved (v := .batch) init.storage init.host prior (by decide +kernel))).setup
    obtain ⟨_,_,_,ops,_,rfl,args⟩ := sent.unpack (keep := []) rfl
    have copy := copied_config_field (off := 23) (ty := 10808) (dst := 331)
      (k := 0) (n := 1024) ops ref out cfg (.inl ⟨rfl,rfl⟩) rfl rfl
    exact (args 3 331 rfl).trans (congrArg (value push) copy)
  have ready := numbers .general17 _ _ _ _ _ _ _ _ parent prior (by decide)
  obtain ⟨_,ref,out,cfg⟩ := (ready.existing
    (rotation_saved (v := .general17) init.storage init.host prior (by decide +kernel))).setup
  obtain ⟨_,_,_,ops,_,rfl,args⟩ := sent.unpack (keep := []) rfl
  have copy := copied_config_field (off := 23) (ty := 23572) (dst := 351)
    (k := 0) (n := 1024) ops ref out cfg (.inl ⟨rfl,rfl⟩) rfl rfl
  exact (args 3 351 rfl).trans (congrArg (value push) copy)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
