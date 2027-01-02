module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrPairPaths

@[expose] public section
/-! Propagate mapped wrapper successes into the two lookup claim locals. -/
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
open HayateRustTokens (Token)
open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
open Parents (Existing ambient localPointer)
open Loop.Wiring (front)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
    {ps : List (Passage S)} {p p' e : Passage S} {ev : Receipt}
    {a : Call α} {id tag : Nat} {fs : FoldSite}
    {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {pw : PowerMethods} {main : Bool} {gp : FoldParams}
open Loop (Incoming uniqueFrom)
open NativeRootMessage (Digest)
variable {ids : Fin 4 → Digest} {back : Incoming} {r : Passage S}
    {z : Datum} {result : List Datum} {t₁ t₂ : Heap} {P : Heap → Prop}
variable {ℓ : Nat} {proofs weights : List Datum} {keys gates : Datum}
    {shape : ShapeBuilder} {dims : Dimensions} {test₀ : DigitTest}
    {rs : List (List Datum)} {sh : Datum}
open HayateRustUllbcEffects (base)
variable {nf : Nat} {terms : List Datum} {q : Passage S} {ev₁ ev₂ : Receipt}
variable {build₀ : Nat → Nat → Nat → Option Datum}
variable {b : Bool} {zv : Datum} {m₄ m₅ : Heap}
open Loop.Wiring.Prelude (okValue)
variable {build : SwitchBuilders} {out : Option (List Datum)} {reg : List Datum}
    {x₁ y₁ : S} {ans₁ : Reply} {a₁ : Call α} {ps' : List (Passage S)}
    {xs₁ : List Datum} {fuel₁ depth₁ : Nat} {post₁ : Heap} {sq : Datum}
variable {builder : List Datum → Option (Option (List Datum))}
    {middle : Heap} {e : Receipt}
variable {indices matrix targets : List Datum} {claims : Datum}
theorem rotation_lookup_copy
    (visit : VisitedFrame lib pick entry fuel depth 5 x mem xs post ans y a ps)
    (seen : Occurs ps 168 p) (event : p.event = some ev)
    (ret : ev.answer.value = okValue 156 (.tuple rows)) (used : Occurs ps 173 r) :
    r.after (.localSlot 195) = .tuple rows := by
  have run := visit.2.2.2
  have top := visit.2.1.top
  have back := rotation_lookup_path.2.1
  obtain ⟨e,hit,walk⟩ := used.segment (src := 170) (pcs := [170,171,172]) run back top rfl
  obtain ⟨u,old,heap,_⟩ := hit.previous (j := 168) run back top (by decide) rfl
  cases unique_occurrence rotation_lookup_path.1 top run seen old
  have got := child_receipt (seen.valid run) seen.pc event
    (k := 13) (d := 198) (by decide +kernel)
  have out : e.mem (.localSlot 198) = okValue 156 (.tuple rows) := heap ▸ got.trans ret
  obtain ⟨m0,step0,walk⟩ := walk.uncons
  have w0 : m0 (.localSlot 197) = okValue 155 (.tuple rows) := by
    apply step0.observed
    intro x fuel depth
    rw [←overwrite out]
    rfl
  obtain ⟨m1,step1,walk⟩ := walk.uncons
  have w1 : m1 (.localSlot 196) = okValue 154 (.tuple rows) := by
    apply step1.observed
    intro x fuel depth
    rw [←overwrite w0]
    rfl
  have w2 : r.mem (.localSlot 196) = okValue 154 (.tuple rows) := by
    apply walk.single.observed
    intro x fuel depth
    rw [←overwrite w1]
    rfl
  apply (used.move run).observed
  intro x fuel depth
  rw [←overwrite w2]
  rfl

theorem switch_lookup_copy
    (visit : VisitedFrame lib pick entry fuel depth 19 x mem xs post ans y a ps)
    (seen : Occurs ps 175 p) (event : p.event = some ev)
    (ret : ev.answer.value = okValue 156 (.tuple rows)) (used : Occurs ps 180 r) :
    r.after (.localSlot 215) = .tuple rows := by
  have run := visit.2.2.2
  have top := visit.2.1.top
  have back := switch_lookup_path.2.1
  obtain ⟨e,hit,walk⟩ := used.segment (src := 177) (pcs := [177,178,179]) run back top rfl
  obtain ⟨u,old,heap,_⟩ := hit.previous (j := 175) run back top (by decide) rfl
  cases unique_occurrence switch_lookup_path.1 top run seen old
  have got := child_receipt (seen.valid run) seen.pc event
    (k := 15) (d := 218) (by decide +kernel)
  have out : e.mem (.localSlot 218) = okValue 156 (.tuple rows) := heap ▸ got.trans ret
  obtain ⟨m0,step0,walk⟩ := walk.uncons
  have w0 : m0 (.localSlot 217) = okValue 603 (.tuple rows) := by
    apply step0.observed
    intro x fuel depth
    rw [←overwrite out]
    rfl
  obtain ⟨m1,step1,walk⟩ := walk.uncons
  have w1 : m1 (.localSlot 216) = okValue 602 (.tuple rows) := by
    apply step1.observed
    intro x fuel depth
    rw [←overwrite w0]
    rfl
  have w2 : r.mem (.localSlot 216) = okValue 602 (.tuple rows) := by
    apply walk.single.observed
    intro x fuel depth
    rw [←overwrite w1]
    rfl
  apply (used.move run).observed
  intro x fuel depth
  rw [←overwrite w2]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
