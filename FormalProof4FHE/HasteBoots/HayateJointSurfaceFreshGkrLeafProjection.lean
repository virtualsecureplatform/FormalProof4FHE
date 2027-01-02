module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLeafScalar

@[expose] public section
/-! Eliminate the projection error and follow the returned sextic vector. -/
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

theorem leaf_projection_map
    (trn : Transition lib (algebraFor ver) 195 mem after)
    (ret : mem (.localSlot 289) = okValue 784 (.vector scs)) :
    SavedSlots (268::leafKeep) mem after ∧
      after (.localSlot 288) = okValue 367 (.vector scs) := by
  apply fixed_step (test := fun m => SavedSlots (268::leafKeep) mem m ∧
    m (.localSlot 288) = okValue 367 (.vector scs)) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem leaf_projection_branch
    (trn : Transition lib (algebraFor ver) 199 mem after)
    (ret : mem (.localSlot 288) = okValue 367 (.vector scs)) :
    SavedSlots (268::leafKeep) mem after ∧
      after (.localSlot 287) = okValue 783 (.vector scs) := by
  apply fixed_step (test := fun m => SavedSlots (268::leafKeep) mem m ∧
    m (.localSlot 287) = okValue 783 (.vector scs)) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem leaf_projection_tag
    (trn : Transition lib (algebraFor ver) 202 mem after)
    (ret : mem (.localSlot 287) = okValue 783 (.vector scs)) :
    SavedSlots (268::leafKeep) mem after ∧
      after (.localSlot 287) = okValue 783 (.vector scs) := by
  apply fixed_step (test := fun m => SavedSlots (268::leafKeep) mem m ∧
    m (.localSlot 287) = okValue 783 (.vector scs)) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem leaf_projection_move
    (trn : Transition lib (algebraFor ver) 204 mem after)
    (ret : mem (.localSlot 287) = okValue 783 (.vector scs)) :
    SavedSlots (268::leafKeep) mem after ∧
      after (.localSlot 286) = (.vector scs) := by
  apply fixed_step (test := fun m => SavedSlots (268::leafKeep) mem m ∧
    m (.localSlot 286) = (.vector scs)) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem leaf_projection_accepted {result : Option (List Datum)}
    (rej : Rejections lib (algebraFor ver) leafErrors)
    (run : AcceptsFrom lib (algebraFor ver) post 195 mem)
    (ret : mem (.localSlot 289) = leafReply 784 Datum.vector result) :
    ∃ value m, result = some value ∧ SavedSlots (268::leafKeep) mem m ∧
      m (.localSlot 286) = Datum.vector value ∧ AcceptsFrom lib (algebraFor ver) post 207 m := by
  obtain ⟨z,a,r₁⟩ := rej.edge (k := 199) run (by cases ver <;> decide +kernel)
  obtain ⟨_,b,r₂⟩ := rej.edge (k := 202) r₁ (by cases ver <;> decide +kernel)
  obtain ⟨_,c,r₃⟩ := rej.edge (k := 204) r₂ (by cases ver <;> decide +kernel)
  obtain ⟨_,d,r₄⟩ := rej.edge (k := 207) r₃ (by cases ver <;> decide +kernel)
  cases result with
  | none =>
    have good : tagOrBits (z (.localSlot 288)) = some 0 := by
      apply normal_after_try (d := 287) (l := 205) b.transition c (by cases ver <;> rfl)
        (by decide) (by cases ver <;> rfl)
      intro _ _ _ _ _ _
      cases ver <;> exact ⟨_,rfl⟩
    obtain ⟨_,_,bad⟩ := map_error_step (src := 289) (dst := 288) (fromTag := 784) (ty := 367)
      a.transition (by cases ver <;> rfl) (by rw [←overwrite ret]; cases ver <;> rfl)
    rw [bad] at good
    cases good
  | some out =>
    obtain ⟨s₁,v₁⟩ := leaf_projection_map a.transition ret
    obtain ⟨s₂,v₂⟩ := leaf_projection_branch b.transition v₁
    obtain ⟨s₃,v₃⟩ := leaf_projection_tag c.transition v₂
    obtain ⟨s₄,v₄⟩ := leaf_projection_move d.transition v₃
    exact ⟨out,_,rfl,s₁.trans (s₂.trans (s₃.trans s₄)),v₄,r₄⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
