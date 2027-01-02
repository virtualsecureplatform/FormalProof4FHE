module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrProjectionPoint

@[expose] public section
/-! Recover the successful scalar matrix query and retain the gate coordinates. -/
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

variable {total : List Datum → List Datum → Nat → Option Bool} {matrix : List Datum}
    {reps : List Datum} {rep : Datum} {targets : List Datum}

variable {chooseClaims : SelectClaims}

open Loop.Wiring.Prelude (okValue)
variable {claims : Datum}
variable {cut batch gateCols rawCols : List Datum} {n₁ : Nat} {aggregate : Datum}
theorem projected_scalar_map
    (trn : Transition lib (stackFrame b) (stackPC b 158) mem after)
    (ret : mem (.localSlot (stackReg b 207)) = okValue 371 pulled.encode) :
    SavedSlots (stackReg b 196 :: splitKeep b) mem after ∧
      after (.localSlot (stackReg b 206)) = okValue 370 pulled.encode := by
  apply fixed_step (test := fun m => SavedSlots (stackReg b 196 :: splitKeep b) mem m ∧
    m (.localSlot (stackReg b 206)) = okValue 370 pulled.encode) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases b <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem projected_scalar_branch
    (trn : Transition lib (stackFrame b) (stackPC b 164) mem after)
    (ret : mem (.localSlot (stackReg b 206)) = okValue 370 pulled.encode) :
    SavedSlots (stackReg b 196 :: splitKeep b) mem after ∧
      after (.localSlot (stackReg b 205)) = okValue 369 pulled.encode := by
  apply fixed_step (test := fun m => SavedSlots (stackReg b 196 :: splitKeep b) mem m ∧
    m (.localSlot (stackReg b 205)) = okValue 369 pulled.encode) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases b <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem projected_scalar_tag
    (trn : Transition lib (stackFrame b) (stackPC b 166) mem after)
    (ret : mem (.localSlot (stackReg b 205)) = okValue 369 pulled.encode) :
    SavedSlots (stackReg b 196 :: splitKeep b) mem after ∧
      after (.localSlot (stackReg b 205)) = okValue 369 pulled.encode := by
  apply fixed_step (test := fun m => SavedSlots (stackReg b 196 :: splitKeep b) mem m ∧
    m (.localSlot (stackReg b 205)) = okValue 369 pulled.encode) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases b <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem projected_scalar_move
    (trn : Transition lib (stackFrame b) (stackPC b 167) mem after)
    (ret : mem (.localSlot (stackReg b 205)) = okValue 369 pulled.encode) :
    SavedSlots (stackReg b 196 :: splitKeep b) mem after ∧
      after (.localSlot (stackReg b 204)) = pulled.encode := by
  apply fixed_step (test := fun m => SavedSlots (stackReg b 196 :: splitKeep b) mem m ∧
    m (.localSlot (stackReg b 204)) = pulled.encode) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases b <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem projected_scalar_accepted {result : Option LeafQuery}
    (rej : Rejections lib (stackFrame b) (projectionErrors b))
    (run : AcceptsFrom lib (stackFrame b) post (stackPC b 158) mem)
    (ret : mem (.localSlot (stackReg b 207)) = leafReply 371 LeafQuery.encode result) :
    ∃ value m, result = some value ∧ SavedSlots (stackReg b 196 :: splitKeep b) mem m ∧
      m (.localSlot (stackReg b 204)) = LeafQuery.encode value ∧ AcceptsFrom lib (stackFrame b) post (stackPC b 169) m := by
  obtain ⟨z,a,r₁⟩ := rej.edge (k := (stackPC b 164)) run (by cases b <;> decide +kernel)
  obtain ⟨_,edge₂,r₂⟩ := rej.edge (k := (stackPC b 166)) r₁ (by cases b <;> decide +kernel)
  obtain ⟨_,c,r₃⟩ := rej.edge (k := (stackPC b 167)) r₂ (by cases b <;> decide +kernel)
  obtain ⟨_,d,r₄⟩ := rej.edge (k := (stackPC b 169)) r₃ (by cases b <;> decide +kernel)
  cases result with
  | none =>
    have good : tagOrBits (z (.localSlot (stackReg b 206))) = some 0 := by
      apply normal_after_try (d := (stackReg b 205)) (l := (stackPC b 168)) edge₂.transition c (by cases b <;> rfl)
        (by cases b <;> decide) (by cases b <;> rfl)
      intro _ _ _ _ _ _
      cases b <;> exact ⟨_,rfl⟩
    obtain ⟨_,_,bad⟩ := map_error_step (src := (stackReg b 207)) (dst := (stackReg b 206)) (fromTag := 371) (ty := 370)
      a.transition (by cases b <;> rfl) (by rw [←overwrite ret]; cases b <;> rfl)
    rw [bad] at good
    cases good
  | some out =>
    obtain ⟨s₁,v₁⟩ := projected_scalar_map a.transition ret
    obtain ⟨s₂,v₂⟩ := projected_scalar_branch edge₂.transition v₁
    obtain ⟨s₃,v₃⟩ := projected_scalar_tag c.transition v₂
    obtain ⟨s₄,v₄⟩ := projected_scalar_move d.transition v₃
    exact ⟨out,_,rfl,s₁.trans (s₂.trans (s₃.trans s₄)),v₄,r₄⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
