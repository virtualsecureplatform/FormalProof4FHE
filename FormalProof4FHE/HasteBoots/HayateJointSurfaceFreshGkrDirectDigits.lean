module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrDirectSources

@[expose] public section
/-! Track the two coefficient vectors from the Rust digit builder to their slice arguments. -/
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
theorem PureStep.vector_slot
    (call : PureStep i j d derefVec mem after m ev)
    (vector : m (.localSlot src) = .vector rows)
    (ptr₀ : m (.localSlot dst) = localPointer src)
    (sent : carries i j 0 dst = true)
    (stable : keepsArgs [src] i j = true) :
    after (.localSlot d) = endView (factorRoot src) rows := by
  have arg := (call.moved 0 dst sent).trans (congrArg some ptr₀)
  have moved := ((call.arguments [src] stable).slot_eq List.mem_cons_self).trans vector
  exact call.view_at arg (factor_load moved)

theorem RegistryMethods.rotation_digits (methods : RegistryMethods lib build)
    (valid : build.Valid) (num : origin (.localSlot 49) = .bits 8)
    (path : Walk lib 5 [157,160,164] origin mem) :
    mem (.localSlot 206) = .pointer (factorRoot 186) (some 8) ∧
    mem (.localSlot 211) = .pointer (factorRoot 187) (some 8) := by
  obtain ⟨_,tr,rest⟩ := path.uncons
  obtain ⟨_,borrow,last⟩ := rest.uncons
  obtain ⟨xs,ys,pair,xlen,ylen⟩ := valid.at_digit (d := 188) (dst := 194)
    methods.pair tr num rfl rfl rfl (fun _ h => by rw [←overwrite h];rfl)
  obtain ⟨m,ev,read⟩ := pure_step (d := 207) (fn := 111) borrow methods.left rfl
  have x := read.ops.extract (lo := 4) (len := 3) (dst := 186)
    (val := .vector xs) pair rfl (fun _ h => by rw [←overwrite h];rfl)
  have y := read.ops.extract (lo := 4) (len := 3) (dst := 187)
    (val := .vector ys) pair rfl (fun _ h => by rw [←overwrite h];rfl)
  have left := read.vector_slot (dst := 208) x
    (read.ops.set (idx := 33) (len := 2) rfl (fun _ => rfl)) rfl rfl
  have second := ((read.after_locals (keep := [187]) rfl (by decide)).slot_eq (by decide)).trans y
  obtain ⟨_,_,deref⟩ := pure_step (d := 211) (fn := 111) last.single methods.right rfl
  have sy := ((deref.ops.kept (keep := [187]) rfl).slot_eq (by decide)).trans second
  have right := deref.vector_slot (dst := 212) sy
    (deref.ops.set (idx := 6) (len := 2) rfl (fun _ => rfl)) rfl rfl
  have copy := deref.ops.slice (dst := 206) (lo := 0) (a := 7629) (b := 7566)
    (c := 533) (e := 7628) left rfl rfl
  have sent := ((deref.after_locals (keep := [206]) rfl (by decide)).slot_eq (by decide)).trans copy
  rw [xlen] at sent
  rw [endView,ylen] at right
  exact ⟨sent,right⟩

theorem RegistryMethods.switch_digits (methods : RegistryMethods lib build)
    (valid : build.Valid) (safe : Storage lib) (num : origin (.localSlot 54) = .bits 13)
    (path : Walk lib 19 [166,169,172] origin mem) :
    mem (.localSlot 225) = .pointer (factorRoot 207) (some 13) := by
  obtain ⟨_,tr,rest⟩ := path.uncons
  obtain ⟨_,drop,last⟩ := rest.uncons
  obtain ⟨xs,ys,pair,xlen,_⟩ := valid.at_digit (d := 208) (dst := 214)
    methods.single tr num rfl rfl rfl (fun _ h => by rw [←overwrite h];rfl)
  obtain ⟨_,ops,kept⟩ := safe.transfer (keep := [207]) (by decide) drop rfl
  have x := ops.extract (lo := 4) (len := 1) (dst := 207)
    (val := .vector xs) pair rfl (fun _ h => by rw [←overwrite h];rfl)
  obtain ⟨_,_,read⟩ := pure_step (d := 225) (fn := 111) last.single methods.key rfl
  have saved := ((read.ops.kept (keep := [207]) rfl).slot_eq (by decide)).trans
    ((kept.slot (by decide)).trans x)
  have key := read.vector_slot (dst := 226) saved
    (read.ops.set (idx := 23) (len := 2) rfl (fun _ => rfl)) rfl rfl
  rw [endView,xlen] at key
  exact key

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
