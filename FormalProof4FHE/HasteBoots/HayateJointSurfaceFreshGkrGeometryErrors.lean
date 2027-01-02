module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrNormalPath

@[expose] public section
/-! Rule out the error branches of direct and stacked preflight, request issue and binding. -/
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
open HayateRustUllbcEval (tagOrBits)
open HayateRustEntry (Entry)
open Parents (Nested Sends carries apart reborrow keeps)
open HayateRustUllbcEffects (base destination)
open HayateRustUllbcStore (away root_eq)
variable {ver : Entry} {b : Bool}
    {more dead cleanup marks₀ : List Nat} {inner m : Heap} {tx ℓ : Nat}

theorem explicit_error (trn : Transition lib i j mem after)
    (eval : ∀ (x : S) fuel depth, (singleStep lib i j mem x fuel depth).all
      (fun out => tagOrBits (out.2.1 (.localSlot 0)) == some 1) = true) :
    tagOrBits (after (.localSlot 0)) = some 1 := by
  obtain ⟨p,gas,steps,valid,rfl,rfl,rfl⟩ := trn
  specialize eval p.start gas steps
  simpa only [singleStep,valid.hit,Option.bind_some,valid.executed,Option.all_some,beq_iff_eq]
    using eval

def preflightErrors : List Nat := [3,5,9,10,16,22,25]
def preflightCleanup : List Nat := []

theorem preflight_errors (ver : Entry) (clean : lib.cleanup = Parents.discard) :
    Rejections lib (preflightFor ver) preflightErrors := by
  apply rejected_region (cleanup := preflightCleanup) (marks₀ := [9,25])
    clean (by cases ver <;> decide) (by cases ver <;> rfl)
    (by cases ver <;> decide +kernel) (by cases ver <;> decide +kernel)
  intro j active m t trn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at active
  apply explicit_error trn
  intro _ _ _
  rcases active with rfl | rfl
  · cases slot : m (.localSlot 15) <;> rw [←overwrite slot] <;> cases ver <;> rfl
  · cases slot : m (.localSlot 24) <;> rw [←overwrite slot] <;> cases ver <;> rfl

def issueErrors : List Nat := [21,22,28,32,33,37,38,41]
def issueCleanup : List Nat := [25,27,31,36,40]

theorem issue_errors (ver : Entry) (clean : lib.cleanup = Parents.discard) :
    Rejections lib (issueFor ver) issueErrors := by
  apply rejected_region (cleanup := issueCleanup) (marks₀ := [37,41])
    clean (by cases ver <;> decide) (by cases ver <;> rfl)
    (by cases ver <;> decide +kernel) (by cases ver <;> decide +kernel)
  intro j active m t trn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at active
  apply explicit_error trn
  intro _ _ _
  rcases active with rfl | rfl
  · cases slot : m (.localSlot 48) <;> rw [←overwrite slot] <;> cases ver <;> rfl
  · cases slot : m (.localSlot 61) <;> rw [←overwrite slot] <;> cases ver <;> rfl

def bindErrors : List Nat := [5,8,13,16,17,23,35,36,48,57,63,65,69,70,79,83,89,96,109]
def bindCleanup : List Nat := [19,39,42,45,51,53,55,58,61,99,102,105,113,116]

theorem bind_errors (ver : Entry) (clean : lib.cleanup = Parents.discard) :
    Rejections lib (bindFor ver) bindErrors := by
  apply rejected_region (cleanup := bindCleanup) (marks₀ := [8,16,69])
    clean (by cases ver <;> decide) (by cases ver <;> rfl)
    (by cases ver <;> decide +kernel) (by cases ver <;> decide +kernel)
  intro j active m t trn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at active
  apply explicit_error trn
  intro _ _ _
  rcases active with rfl | rfl | rfl
  · cases slot : m (.localSlot 10) <;> rw [←overwrite slot] <;> cases ver <;> rfl
  · cases slot : m (.localSlot 24) <;> rw [←overwrite slot] <;> cases ver <;> rfl
  · cases slot : m (.localSlot 83) <;> rw [←overwrite slot] <;> cases ver <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
