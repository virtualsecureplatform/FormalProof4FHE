module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSelectionGuard

@[expose] public section
/-! Read the actual direct claim and stacked point returns after a successful algebra call. -/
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
theorem direct_lookup_return
    (clean : lib.cleanup = Parents.discard)
    (run : AcceptsFrom lib 21 post 2 mem)
    (a : mem (.localSlot 12) = algebraResult trials pt (pickedClaims reps matrix targets)) :
    post (.localSlot 0) = okValue 317 (pickedClaims reps matrix targets) := by
  have rej : Rejections lib 21 [6,7] := by
    apply rejected_region (cleanup := [10,13]) (marks₀ := [])
      clean (by decide) rfl (by decide +kernel) (by decide +kernel)
    simp
  obtain ⟨m₁,f,r₁⟩ := rej.edge (k := 4) run (by decide +kernel)
  obtain ⟨m₂,g,r₂⟩ := rej.edge (k := 5) r₁ (by decide +kernel)
  obtain ⟨m₃,h,r₃⟩ := rej.edge (k := 8) r₂ (by decide +kernel)
  have b : m₁ (.localSlot 11) = okValue 519 (.tuple [.vector trials,.vector pt,pickedClaims reps matrix targets]) := by
    apply fixed_step (test := fun m => m (.localSlot 11) = okValue 519 (.tuple [.vector trials,.vector pt,pickedClaims reps matrix targets])) f.transition
    intro x fuel depth
    rw [←overwrite a]
    exact ⟨_,_,rfl,rfl⟩
  have c : m₂ (.localSlot 11) = okValue 519 (.tuple [.vector trials,.vector pt,pickedClaims reps matrix targets]) := by
    apply fixed_step (test := fun m => m (.localSlot 11) = okValue 519 (.tuple [.vector trials,.vector pt,pickedClaims reps matrix targets])) g.transition
    intro x fuel depth
    rw [←overwrite b]
    exact ⟨_,_,rfl,rfl⟩
  have ready : m₃ (.localSlot 9) = pickedClaims reps matrix targets := by
    apply fixed_step (test := fun m => m (.localSlot 9) = pickedClaims reps matrix targets) h.transition
    intro x fuel depth
    rw [←overwrite c]
    exact ⟨_,_,rfl,rfl⟩
  obtain ⟨m₄,j,r₄⟩ := rej.edge (k := 11) r₃ (by decide +kernel)
  obtain ⟨_,steps,r₅⟩ := rej.walk (pcs := [11]) (dst := 14) r₄ (by decide +kernel)
  have last := r₅.terminal rej.top (by decide +kernel)
  rw [result_saved (Walk.cons last (.nil _)) clean (by decide +kernel),
    result_saved steps clean (by decide +kernel)]
  apply return_before_drop j.transition clean rfl rfl
  rw [←overwrite ready]
  rfl

theorem stacked_lookup_return
    (clean : lib.cleanup = Parents.discard)
    (run : AcceptsFrom lib 22 post 36 mem)
    (a : mem (.localSlot 56) = algebraResult trials pt (pickedClaims reps matrix targets)) :
    post (.localSlot 0) = okValue 367 (.vector pt) := by
  have rej : Rejections lib 22 [39,11] := by
    apply rejected_region (cleanup := [42,45,49,53,30,19]) (marks₀ := [])
      clean (by decide) rfl (by decide +kernel) (by decide +kernel)
    simp
  obtain ⟨m₁,f,r₁⟩ := rej.edge (k := 37) run (by decide +kernel)
  obtain ⟨m₂,g,r₂⟩ := rej.edge (k := 38) r₁ (by decide +kernel)
  obtain ⟨m₃,h,r₃⟩ := rej.edge (k := 40) r₂ (by decide +kernel)
  have b : m₁ (.localSlot 55) = okValue 519 (.tuple [.vector trials,.vector pt,pickedClaims reps matrix targets]) := by
    apply fixed_step (test := fun m => m (.localSlot 55) = okValue 519 (.tuple [.vector trials,.vector pt,pickedClaims reps matrix targets])) f.transition
    intro x fuel depth
    rw [←overwrite a]
    exact ⟨_,_,rfl,rfl⟩
  have c : m₂ (.localSlot 55) = okValue 519 (.tuple [.vector trials,.vector pt,pickedClaims reps matrix targets]) := by
    apply fixed_step (test := fun m => m (.localSlot 55) = okValue 519 (.tuple [.vector trials,.vector pt,pickedClaims reps matrix targets])) g.transition
    intro x fuel depth
    rw [←overwrite b]
    exact ⟨_,_,rfl,rfl⟩
  have ready : m₃ (.localSlot 52) = .vector pt := by
    apply fixed_step (test := fun m => m (.localSlot 52) = .vector pt) h.transition
    intro x fuel depth
    rw [←overwrite c]
    exact ⟨_,_,rfl,rfl⟩
  obtain ⟨m₄,j,r₄⟩ := rej.edge (k := 43) r₃ (by decide +kernel)
  obtain ⟨_,steps,r₅⟩ := rej.walk (pcs := [43,46,50]) (dst := 54) r₄ (by decide +kernel)
  have last := r₅.terminal rej.top (by decide +kernel)
  rw [result_saved (Walk.cons last (.nil _)) clean (by decide +kernel),
    result_saved steps clean (by decide +kernel)]
  apply return_before_drop j.transition clean rfl rfl
  rw [←overwrite ready]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
