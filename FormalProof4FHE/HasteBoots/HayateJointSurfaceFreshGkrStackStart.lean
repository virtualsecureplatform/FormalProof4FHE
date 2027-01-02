module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRoleTransfer

@[expose] public section
/-! Follow the stacked verifier's checked width logarithm and the success projection. -/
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
def logOption (n : Nat) : Datum :=
  if n = 0 then .data 504 (some 0) [] else .data 504 (some 1) [.bits n.log2]

/-- Only the Some arm is called with the submitted width. -/
def widthResult : PureFn := fun _ args =>
  match args with
  | [.data 504 (some 1) [v],.data 627 none []] => some (okValue 626 v)
  | _ => none

structure StackLog (lib : Imports S) : Prop where
  width : ReadOnlyAt lib 22 0 (profileReader 1)
  log : ReadOnlyAt lib 22 2 (wordArgument logOption)
  result : ReadOnlyAt lib 22 4 widthResult

def logKeep := [2,3,8]

theorem StackLog.checked (service : StackLog lib)
    (path : Walk lib 22 [0,2,4] origin mem)
    (view : HelperAt .direct16 2 n root ptr origin)
    (size : origin (.localSlot 3) = .bits depth₀) :
    mem (.localSlot 2) = .pointer ptr none ∧ mem (.localSlot 3) = .bits depth₀ ∧
    mem (.localSlot 8) = .bits 8 ∧ mem (.localSlot 13) = okValue 626 (.bits 3) := by
  obtain ⟨m,step,rest⟩ := path.uncons
  obtain ⟨m',read,tail⟩ := rest.uncons
  have wire : Wired 22 0 origin [.pointer ptr none] [2,3] := by
    rw [←overwrite view.arg]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨keep₀,eight⟩ := service.width.wired (d := 8) (fn := 77) (val := .bits 8)
    step rfl wire (by decide) (fun _ held => (view.held (row_kept held) (by decide)).width)
  have wire₁ : Wired 22 2 m [.bits 8] logKeep := by
    rw [←overwrite eight]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨keep₁,three⟩ := service.log.wired (d := 14) (fn := 759)
    (val := .data 504 (some 1) [.bits 3]) read rfl wire₁ (by decide) (fun _ _ => rfl)
  have wire₂ : Wired 22 4 m' [.data 504 (some 1) [.bits 3],.data 627 none []] logKeep := by
    rw [←overwrite three]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨keep₂,out⟩ := service.result.wired (d := 13) (fn := 1034)
    (val := okValue 626 (.bits 3)) tail.single rfl wire₂ (by decide) (fun _ _ => rfl)
  have held := keep₁.trans keep₂
  have first := keep₀.trans (held.thin (by decide))
  exact ⟨(first.slot_eq (by decide)).trans view.arg,(first.slot_eq (by decide)).trans size,
    (held.slot_eq (by decide)).trans eight,out⟩

theorem logarithm_value (path : Walk lib 22 [6,8,9] origin mem)
    (out : origin (.localSlot 13) = okValue 626 (.bits 3)) :
    SavedSlots logKeep origin mem ∧ mem (.localSlot 10) = .bits 3 := by
  obtain ⟨m,step,rest⟩ := path.uncons
  obtain ⟨m',read,tail⟩ := rest.uncons
  have first : SavedSlots logKeep origin m ∧ m (.localSlot 12) = okValue 625 (.bits 3) := by
    apply fixed_step (test := fun m => SavedSlots logKeep origin m ∧
      m (.localSlot 12) = okValue 625 (.bits 3)) step
    intro x fuel depth
    rw [←overwrite out]
    exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩
  have next : SavedSlots logKeep m m' ∧ m' (.localSlot 12) = okValue 625 (.bits 3) := by
    apply fixed_step (test := fun m' => SavedSlots logKeep m m' ∧
      m' (.localSlot 12) = okValue 625 (.bits 3)) read
    intro x fuel depth
    rw [←overwrite first.2]
    exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩
  suffices SavedSlots logKeep m' mem ∧ mem (.localSlot 10) = .bits 3 from
    ⟨first.1.trans (next.1.trans this.1),this.2⟩
  apply fixed_step (test := fun mem => SavedSlots logKeep m' mem ∧
    mem (.localSlot 10) = .bits 3) tail.single
  intro x fuel depth
  rw [←overwrite next.2]
  exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
