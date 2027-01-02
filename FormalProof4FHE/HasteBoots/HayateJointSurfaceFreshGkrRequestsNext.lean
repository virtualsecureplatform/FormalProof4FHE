module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRequestsCall

@[expose] public section
/-! Reassemble the ticket vector and advance the request loop after a successful child. -/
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
set_option maxRecDepth 62000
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
open NativeRootMessage (Digest)
open Parents (Locals readPart ambient)

open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcHashState (message)
open HayateRustUllbcRelocate (map_eq)
open NativeTranscript (utf8)
variable {pp₀ : Addr} {c₀ arg : Datum} {bytes : Bytes} {top : List Datum}
open Parents (localPointer)
variable {tr₀ : Addr} {pts cur : List Datum}
variable {tree : TreeOperations}
open HayateLeaves (Sextic)
open Loop.Wiring (front)
variable {layer₀ : Nat} {polys rhos : List Datum} {claim update : Sextic} {poly : Datum}
    {addr₀ : Addr} {flag : Bool} {r₀ : List Datum}
variable {alg : CubicOperations}
open HayateRustUllbcEffects (base)
open HayateRustUllbcEval (tagOrBits)
variable {proof : Addr} {pairs weights : List Datum} {p₀ v₀ : Addr}
    {weight expected result₀ : Sextic} {qs : List Datum} {sum₀ : Sextic} {ns₀ : List Nat}
variable {cub : CubicOperations} {layer : LayerOperations}
variable {la : LayerArgs}
variable {read₀ : CubicRead}
variable {apply₀ : List Datum → List Datum → Option Sextic} {out eq₀ prod : Sextic}
variable {layers seen pts' cur' : List Datum}
variable {pw table : List Datum} {ns' : List Nat}
open Erasure (Base instrument)
variable {draw : DrawOperations}
variable {rep : RepeatOperations} {ra : RepeatArgs} {u₀ lhs rhs : Sextic} {mults : List Datum}
variable {ta : TopArgs} {logical reps : Nat} {slots : List Datum}
open Loop.Wiring.Scratch (splitSteps locals_kept)
theorem tickets_branch
    (result : mem (.localSlot 22) = ticketsResult seen)
    (ran : Resumes lib 68 post y (some 17) mem x) :
    ∃ m, SavedSlots topBase mem m ∧ m (.localSlot 5) = .vector seen ∧
      Resumes lib 68 post y (some 22) m x := by
  obtain ⟨m₁,⟨left,e⟩,tail⟩ := ran.local_step (pc := some 18)
    (test := fun m => SavedSlots topBase mem m ∧
      m (.localSlot 21) = okValue 962 (.vector seen)) (by
      intro _ _
      rw [←overwrite result]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  obtain ⟨m₂,⟨middle,f⟩,next⟩ := tail.local_step (pc := some 19)
    (test := fun m => SavedSlots topBase m₁ m ∧
      m (.localSlot 21) = okValue 962 (.vector seen)) (by
      intro _ _
      rw [←overwrite e]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  obtain ⟨_,⟨right,out⟩,rest⟩ := next.local_step (pc := some 22)
    (test := fun m => SavedSlots topBase m₂ m ∧
      m (.localSlot 5) = .vector seen) (by
      intro _ _
      rw [←overwrite f]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  exact ⟨_,(left.trans middle).trans right,out,rest⟩

theorem TopIndex.advance
    (st : TopIndex ta idx mem)
    (result : mem (.localSlot 22) = ticketsResult seen)
    (bound : idx+1 < 2^64)
    (ran : Resumes lib 68 post y (some 17) mem x) :
    ∃ m, TopState ta (idx+1) seen m ∧ Resumes lib 68 post y (some 5) m x := by
  obtain ⟨m,held,tickets,tail⟩ := tickets_branch result ran
  have pos := (held.slot_eq (by decide)).trans st.current
  obtain ⟨_,⟨keep,next⟩,more⟩ := tail.local_step (pc := some 5)
    (test := fun after => SavedSlots [1,2,3,4,5] m after ∧
      after (.localSlot 8) = .bits (nextLane idx)) (by
      intro _ _
      rw [←overwrite pos]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  rw [next_lane bound] at next
  exact ⟨_,⟨⟨st.toTopInput.kept ((held.thin (by decide)).trans (keep.thin (by decide))),next⟩,
    (keep.slot_eq (by decide)).trans tickets⟩,more⟩

theorem TopState.done
    (st : TopState ta idx seen mem)
    (ran : Resumes lib 68 post y (some 11) mem x) :
    post (.localSlot 0) = ticketsResult seen ∧ y = x :=
  ran.returns_value rfl (by rw [←overwrite st.tickets];rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
