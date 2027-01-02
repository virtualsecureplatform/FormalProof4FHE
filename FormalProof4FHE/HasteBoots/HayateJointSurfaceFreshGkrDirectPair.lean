module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrDirectDigits

@[expose] public section
/-! Propagate the digit slice lengths into the direct rotation and switching wrappers. -/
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

variable {left₀ right₀ roots₀ : List Datum} {p₀ p₁ p₂ : Addr}
open Loop.Wiring.Scratch (locals_kept)
open Parents (localPointer)
variable {build : RegistryBuilders}
def oraclePrior : Incoming
  | 160 => some 157
  | 164 => some 160
  | 168 => some 164
  | _ => none

def keyDigitPrior : Incoming
  | 169 => some 166
  | 172 => some 169
  | 175 => some 172
  | _ => none

set_option maxHeartbeats 28000000 in
theorem RegistryMethods.direct_pair (methods : RegistryMethods lib build)
    (valid : build.Valid) (numbers : RotationNumbers lib pick entry k)
    (parent : Reach lib pick entry 5 x mem xs ans y a)
    (call : Nested lib 5 168 13 (enter 5 mem xs) after) :
    DigitViews true after := by
  obtain ⟨_,prior,sent⟩ := call
  obtain ⟨_,start,walk⟩ := prior.segment (srcPC := 157) (back := oraclePrior)
    (pcs := [157,160,164]) (by decide +kernel) (by decide) (by decide)
  have num := (numbers .direct16 _ _ _ _ _ _ _ _ parent start (by decide)).digits
  obtain ⟨left,right⟩ := methods.rotation_digits valid num walk
  obtain ⟨m,_,_,ops,_,rfl,slot⟩ := sent.unpack (keep := []) rfl
  have views : m (.localSlot 205) =
      .array [.pointer (factorRoot 186) (some 8),.pointer (factorRoot 187) (some 8)] := by
    apply initial_ops ops (l := 3) rfl
    rw [←overwrite left,←overwrite right]
    rfl
  exact ⟨migrate push (factorRoot 186),migrate push (factorRoot 187),
    (slot 4 205 rfl).trans (congrArg (value push) views)⟩

set_option maxHeartbeats 28000000 in
theorem RegistryMethods.direct_single (methods : RegistryMethods lib build)
    (valid : build.Valid) (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other)
    (read : ReadOnlyAt lib 19 38 (keyRadix radix)) (one : k = 1)
    (parent : Reach lib pick entry 19 x mem xs ans y a)
    (call : Nested lib 19 175 15 (enter 19 mem xs) after) :
    DigitViews false after := by
  obtain ⟨_,prior,sent⟩ := call
  obtain ⟨_,start,walk⟩ := prior.segment (srcPC := 166) (back := keyDigitPrior)
    (pcs := [166,169,172]) (by decide +kernel) (by decide) (by decide)
  obtain ⟨first,_⟩ := init.frame (solo := true) parent (fun _ => one)
  have num := (init.storage.key_live first std read start (by rfl)).digits
  have view := methods.switch_digits valid init.storage num walk
  obtain ⟨m,_,_,ops,_,rfl,slot⟩ := sent.unpack (keep := []) rfl
  have borrow := ops.slice (dst := 224) (lo := 0) (a := 32334) (b := 7566)
    (c := 533) (e := 32333) view rfl rfl
  exact ⟨migrate push (factorRoot 207),factorRoot 0,
    (slot 4 224 rfl).trans (congrArg (value push) borrow)⟩

theorem AtEntry.direct_digits (entered : AtEntry lib pick entry (lookupWrapper b .direct16) after)
    (init : KeyOrigin lib entry packet k) (std : PreludeMethods lib radix other)
    (read : ReadOnlyAt lib 19 38 (keyRadix radix)) (one : k = 1)
    (numbers : RotationNumbers lib pick entry k)
    (methods : RegistryMethods lib build) (valid : build.Valid) :
    DigitViews b after := by
  obtain ⟨i,j,m,seen,allowed,_,prior,sent⟩ := entered.nonRoot
    (by cases b <;> cases entry.api <;> decide)
    (fun i j => rowAllowed i j (lookupWrapper b .direct16) = true) (fun top hit term target =>
      row_allowed top hit term target)
  obtain ⟨_,_,_,_,_,_,parent,rfl⟩ := seen
  cases b
  · change (i == 19 && j == 175) = true at allowed
    obtain ⟨rfl,rfl⟩ := (by simpa only [Bool.and_eq_true,beq_iff_eq] using allowed :
      i = 19 ∧ j = 175)
    exact methods.direct_single valid init std read one parent ⟨_,prior,sent⟩
  change (i == 5 && j == 168) = true at allowed
  obtain ⟨rfl,rfl⟩ := (by simpa only [Bool.and_eq_true,beq_iff_eq] using allowed :
    i = 5 ∧ j = 168)
  exact methods.direct_pair valid numbers parent ⟨_,prior,sent⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
