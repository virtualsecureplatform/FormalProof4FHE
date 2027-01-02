module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrWrapperReturn

@[expose] public section
/-! Track mapped success and the unchanged claim packet through both direct request wrappers. -/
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
def directPC (b : Bool) (j : Nat) := (if b then 69 else 56) + j
def directPlace (b : Bool) (j : Nat) := (if b then 76 else 64) + j

theorem pair_lookup_return
    (clean : lib.cleanup = Parents.discard)
    (run : AcceptsFrom lib (lookupWrapper b .direct16) post (directPC b 2) mem)
    (ret : mem (.localSlot (directPlace b 3)) = okValue 317 (pickedClaims reps matrix targets)) :
    post (.localSlot 0) = okValue 156 (pickedClaims reps matrix targets) := by
  have rej : Rejections lib (lookupWrapper b .direct16) [directPC b 6,if b then 8 else 7] := by
    apply rejected_region (cleanup := if b then [78,80,82,84,67,70,45,33]
      else [65,67,69,71,54,57,36,25]) (marks₀ := [])
      clean (by cases b <;> decide) (by cases b <;> rfl)
      (by cases b <;> decide +kernel) (by cases b <;> decide +kernel)
    simp
  obtain ⟨m₁,f,r₁⟩ := rej.edge (k := directPC b 3) run (by cases b <;> decide +kernel)
  obtain ⟨m₂,g,r₂⟩ := rej.edge (k := directPC b 4) r₁ (by cases b <;> decide +kernel)
  obtain ⟨m₃,h,r₃⟩ := rej.edge (k := directPC b 5) r₂ (by cases b <;> decide +kernel)
  obtain ⟨m₄,j,r₄⟩ := rej.edge (k := directPC b 7) r₃ (by cases b <;> decide +kernel)
  have a : m₁ (.localSlot (directPlace b 2)) = okValue 156 (pickedClaims reps matrix targets) := by
    apply fixed_step (test := fun m => m (.localSlot (directPlace b 2)) = okValue 156 (pickedClaims reps matrix targets)) f.transition
    intro x fuel depth
    rw [←overwrite ret]
    cases b <;> exact ⟨_,_,rfl,rfl⟩
  have c : m₂ (.localSlot (directPlace b 1)) = okValue 316 (pickedClaims reps matrix targets) := by
    apply fixed_step (test := fun m => m (.localSlot (directPlace b 1)) = okValue 316 (pickedClaims reps matrix targets)) g.transition
    intro x fuel depth
    rw [←overwrite a]
    cases b <;> exact ⟨_,_,rfl,rfl⟩
  have d : m₃ (.localSlot (directPlace b 1)) = okValue 316 (pickedClaims reps matrix targets) := by
    apply fixed_step (test := fun m => m (.localSlot (directPlace b 1)) = okValue 316 (pickedClaims reps matrix targets)) h.transition
    intro x fuel depth
    rw [←overwrite c]
    cases b <;> exact ⟨_,_,rfl,rfl⟩
  have ready : m₄ (.localSlot (directPlace b 0)) = pickedClaims reps matrix targets := by
    apply fixed_step (test := fun m => m (.localSlot (directPlace b 0)) = pickedClaims reps matrix targets) j.transition
    intro x fuel depth
    rw [←overwrite d]
    cases b <;> exact ⟨_,_,rfl,rfl⟩
  obtain ⟨_,first,r₅⟩ := rej.edge (k := directPC b 10) r₄ (by cases b <;> decide +kernel)
  obtain ⟨_,steps,r₆⟩ := rej.walk (pcs := [directPC b 10,directPC b 12]) (dst := directPC b 14)
    r₅ (by cases b <;> decide +kernel)
  have last := r₆.terminal rej.top (by cases b <;> decide +kernel)
  rw [result_saved (Walk.cons last (.nil _)) clean (by cases b <;> decide +kernel),
    result_saved steps clean (by cases b <;> decide +kernel)]
  apply return_before_drop first.transition clean (by cases b <;> rfl) (by cases b <;> rfl)
  rw [←overwrite ready]
  cases b <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
