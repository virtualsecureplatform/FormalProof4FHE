module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLeafInterval

@[expose] public section
/-! Recover verified layer challenges, the evaluation point and claims from the Rust triple. -/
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

def leafTuple (trials pt cur : List Datum) := Datum.tuple [.vector trials,.vector pt,.vector cur]

theorem leaf_resume
    (trn : Transition lib (algebraFor ver) 117 mem after)
    (ret : mem (.localSlot 155) = layersResult trials pt cur) :
    SavedSlots (128::algebraKeep) mem after ∧
      after (.localSlot 155) = layersResult trials pt cur := by
  apply fixed_step (test := fun m => SavedSlots (128::algebraKeep) mem m ∧
    m (.localSlot 155) = layersResult trials pt cur) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem leaf_map
    (trn : Transition lib (algebraFor ver) 121 mem after)
    (ret : mem (.localSlot 155) = layersResult trials pt cur) :
    SavedSlots (128::algebraKeep) mem after ∧
      after (.localSlot 213) = okValue 773 (leafTuple trials pt cur) := by
  apply fixed_step (test := fun m => SavedSlots (128::algebraKeep) mem m ∧
    m (.localSlot 213) = okValue 773 (leafTuple trials pt cur)) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem leaf_branch
    (trn : Transition lib (algebraFor ver) 124 mem after)
    (ret : mem (.localSlot 213) = okValue 773 (leafTuple trials pt cur)) :
    SavedSlots (128::algebraKeep) mem after ∧
      after (.localSlot 212) = okValue 772 (leafTuple trials pt cur) := by
  apply fixed_step (test := fun m => SavedSlots (128::algebraKeep) mem m ∧
    m (.localSlot 212) = okValue 772 (leafTuple trials pt cur)) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem leaf_tag
    (trn : Transition lib (algebraFor ver) 127 mem after)
    (ret : mem (.localSlot 212) = okValue 772 (leafTuple trials pt cur)) :
    SavedSlots (128::algebraKeep) mem after ∧
      after (.localSlot 212) = okValue 772 (leafTuple trials pt cur) := by
  apply fixed_step (test := fun m => SavedSlots (128::algebraKeep) mem m ∧
    m (.localSlot 212) = okValue 772 (leafTuple trials pt cur)) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem leaf_move
    (trn : Transition lib (algebraFor ver) 131 mem after)
    (ret : mem (.localSlot 212) = okValue 772 (leafTuple trials pt cur)) :
    SavedSlots (128::algebraKeep) mem after ∧
      after (.localSlot 208) = .vector trials ∧ after (.localSlot 209) = .vector pt ∧
      after (.localSlot 210) = .vector cur := by
  apply fixed_step (test := fun m => SavedSlots (128::algebraKeep) mem m ∧
    m (.localSlot 208) = .vector trials ∧ m (.localSlot 209) = .vector pt ∧
      m (.localSlot 210) = .vector cur) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl,rfl,rfl⟩

theorem leaf_walk (trn : Walk lib (algebraFor ver) [117,121,124,127,131] mem after)
    (ret : mem (.localSlot 155) = layersResult trials pt cur) :
    SavedSlots (128::algebraKeep) mem after ∧
      after (.localSlot 208) = .vector trials ∧ after (.localSlot 209) = .vector pt ∧
      after (.localSlot 210) = .vector cur := by
  obtain ⟨_,a,tail⟩ := trn.uncons
  obtain ⟨_,b,tail⟩ := tail.uncons
  obtain ⟨_,c,tail⟩ := tail.uncons
  obtain ⟨_,d,e⟩ := tail.uncons
  obtain ⟨s₁,w₁⟩ := leaf_resume a ret
  obtain ⟨s₂,w₂⟩ := leaf_map b w₁
  obtain ⟨s₃,w₃⟩ := leaf_branch c w₂
  obtain ⟨s₄,w₄⟩ := leaf_tag d w₃
  obtain ⟨s₅,last⟩ := leaf_move e.single w₄
  exact ⟨s₁.trans (s₂.trans (s₃.trans (s₄.trans s₅))),last⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
