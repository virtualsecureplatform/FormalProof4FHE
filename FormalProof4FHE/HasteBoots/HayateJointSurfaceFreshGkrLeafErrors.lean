module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrDirectInstall

@[expose] public section
/-! Exclude the residual, width, unused-column and terminal mismatch returns. -/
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

def leafErrors : List Nat := [9,132,163,166,178,181,205,210,215,222,224]
def leafCleanup : List Nat :=
  [21,47,67,72,108,111,128,133,134,138,142,169,172,175,179,184,185,188,191,193,
   196,209,214,218,226]

set_option maxHeartbeats 60000000 in
theorem leaf_errors (ver : Entry) (clean : lib.cleanup = Parents.discard) :
    Rejections lib (algebraFor ver) leafErrors := by
  apply rejected_region (cleanup := leafCleanup) (marks₀ := [166,215,224])
    clean (algebra_bound ver) (by cases ver <;> rfl)
    (by cases ver <;> decide +kernel) (by cases ver <;> decide +kernel)
  intro j active m t trn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at active
  apply explicit_error trn
  intro _ _ _
  rcases active with rfl | rfl | rfl
  · cases slot : m (.localSlot 240) <;> rw [←overwrite slot] <;> cases ver <;> rfl
  · cases slot : m (.localSlot 265) <;> rw [←overwrite slot] <;> cases ver <;> rfl
  · cases slot : m (.localSlot 316) <;> rw [←overwrite slot] <;> cases ver <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
