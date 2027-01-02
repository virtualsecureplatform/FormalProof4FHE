module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSelectionRead

@[expose] public section
/-! Read the successful claim result and show cleanup leaves the layer history, point and claims intact. -/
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

def algebraResult (trials pt : List Datum) (claims : Datum) :=
  okValue 521 (.tuple [.vector trials,.vector pt,claims])

theorem selected_branch
    (trn : Transition lib (algebraFor ver) 248 mem after)
    (ret : mem (.localSlot 354) = okValue 317 (pickedClaims reps matrix targets)) :
    SavedSlots selectionKeep mem after ∧
      after (.localSlot 353) = okValue 787 (pickedClaims reps matrix targets) := by
  apply fixed_step (test := fun m => SavedSlots selectionKeep mem m ∧
    m (.localSlot 353) = okValue 787 (pickedClaims reps matrix targets)) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem selected_tag
    (trn : Transition lib (algebraFor ver) 249 mem after)
    (ret : mem (.localSlot 353) = okValue 787 (pickedClaims reps matrix targets)) :
    SavedSlots selectionKeep mem after ∧
      after (.localSlot 353) = okValue 787 (pickedClaims reps matrix targets) := by
  apply fixed_step (test := fun m => SavedSlots selectionKeep mem m ∧
    m (.localSlot 353) = okValue 787 (pickedClaims reps matrix targets)) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem selected_move
    (trn : Transition lib (algebraFor ver) 250 mem after)
    (ret : mem (.localSlot 353) = okValue 787 (pickedClaims reps matrix targets)) :
    SavedSlots selectionKeep mem after ∧
      after (.localSlot 352) = (pickedClaims reps matrix targets) := by
  apply fixed_step (test := fun m => SavedSlots selectionKeep mem m ∧
    m (.localSlot 352) = (pickedClaims reps matrix targets)) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem selected_success {result : Option (List Datum)}
    (rej : Rejections lib (algebraFor ver) selectionErrors)
    (run : AcceptsFrom lib (algebraFor ver) post 248 mem)
    (ret : mem (.localSlot 354) = selectOutput reps matrix result) :
    ∃ targets m, result = some targets ∧ SavedSlots selectionKeep mem m ∧
      m (.localSlot 352) = pickedClaims reps matrix targets ∧
      AcceptsFrom lib (algebraFor ver) post 252 m := by
  obtain ⟨_,a,r₁⟩ := rej.edge (k := 249) run (by cases ver <;> decide +kernel)
  obtain ⟨_,b,r₂⟩ := rej.edge (k := 250) r₁ (by cases ver <;> decide +kernel)
  obtain ⟨_,c,r₃⟩ := rej.edge (k := 252) r₂ (by cases ver <;> decide +kernel)
  have good : tagOrBits (mem (.localSlot 354)) = some 0 := by
    apply normal_after_try (d := 353) (l := 251) a.transition b (by cases ver <;> rfl)
      (by decide) (by cases ver <;> rfl)
    intro _ _ _ _ _ _
    cases ver <;> exact ⟨_,rfl⟩
  cases result with
  | none =>
    rw [ret] at good
    cases good
  | some out =>
    obtain ⟨s₁,v₁⟩ := selected_branch a.transition ret
    obtain ⟨s₂,v₂⟩ := selected_tag b.transition v₁
    obtain ⟨s₃,v₃⟩ := selected_move c.transition v₂
    exact ⟨out,_,rfl,s₁.trans (s₂.trans s₃),v₃,r₃⟩

theorem selected_return
    (clean : lib.cleanup = Parents.discard)
    (run : AcceptsFrom lib (algebraFor ver) post 252 mem)
    (a : mem (.localSlot 208) = .vector trials)
    (b : mem (.localSlot 209) = .vector pt)
    (c : mem (.localSlot 352) = pickedClaims reps matrix targets) :
    post (.localSlot 0) = algebraResult trials pt (pickedClaims reps matrix targets) := by
  have rej := selection_errors ver clean
  obtain ⟨_,first,r₁⟩ := rej.edge (k := 255) run (by cases ver <;> decide +kernel)
  obtain ⟨_,steps,r₂⟩ := rej.walk (pcs := [255,257,258,259,260,261]) (dst := 262) r₁
    (by cases ver <;> decide +kernel)
  have last := r₂.terminal rej.top (by cases ver <;> decide +kernel)
  rw [result_saved (Walk.cons last (.nil _)) clean (by cases ver <;> decide +kernel),
    result_saved steps clean (by cases ver <;> decide +kernel)]
  apply return_before_drop first.transition clean (by cases ver <;> rfl) (by cases ver <;> rfl)
  rw [←overwrite a,←overwrite b,←overwrite c]
  cases ver <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
