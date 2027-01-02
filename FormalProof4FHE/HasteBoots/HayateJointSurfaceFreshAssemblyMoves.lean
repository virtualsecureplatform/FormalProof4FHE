module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshAssemblyStart

@[expose] public section
/-! Identify the moved gate count, scaled digit count, query grid, and coefficient borrow. -/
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
open Loop.Wiring.Prelude (okValue)
variable {build : SwitchBuilders} {reg points : List Datum} {arg result₀ : Datum}
open Parents (Locals)
variable {cols coeffs : List Datum} {m : Heap} {proof : Datum}
def FoldSite.querySlot (fs : FoldSite) := fs.coeffView - 2

def FoldSite.baseSlots (fs : FoldSite) := [fs.countSlot,fs.countSlot+1,fs.querySlot]

structure AssemblyBase (fs : FoldSite) (k : Nat) (points : List Datum) (mem : Heap) : Prop where
  count : mem (.localSlot fs.countSlot) = .bits k
  arity : mem (.localSlot (fs.countSlot + 1)) = .bits fs.arity
  query : mem (.localSlot fs.querySlot) = .vector points

theorem AssemblyBase.saved (ready : AssemblyBase fs k points mem)
    (kept : SavedSlots fs.baseSlots mem after) : AssemblyBase fs k points after :=
  ⟨(kept.slot_eq List.mem_cons_self).trans ready.count,
    (kept.slot_eq (List.mem_cons_of_mem _ List.mem_cons_self)).trans ready.arity,
    (kept.slot_eq (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans
      ready.query⟩

set_option maxHeartbeats 25000000 in
theorem AssemblyStart.moves (ready : AssemblyStart fs api ℓ k points proof mem)
    (ops : Locals fs.parent fs.readCoeffs mem after) :
    AssemblyBase fs k points after := by
  constructor
  · refine ops.extract (lo := if fs.main then 11 else 13) (len := 1) ready.count
      (by cases fs <;> rfl) ?_
    intro t h
    rw [←overwrite h]
    cases fs <;> rfl
  · refine ops.extract (lo := if fs.main then 14 else 15) (len := if fs.main then 2 else 1)
      ready.digits (by cases fs <;> rfl) ?_
    intro t h
    rw [←overwrite h]
    cases fs <;> rfl
  refine ops.extract (lo := if fs.main then 32 else 28) (len := 1) ready.pointsAt
    (by cases fs <;> rfl) ?_
  intro t h
  rw [←overwrite h]
  cases fs <;> rfl

def columnField (ptr : Addr) (i : Nat) := ptr.field (.adt 185 none) i

theorem outer_column (outer : OuterRef ptr) (i : Nat) : OuterRef (columnField ptr i) := outer

theorem AssemblyStart.column (ready : AssemblyStart fs api ℓ k points proof mem)
    (ops : Locals fs.parent fs.readCoeffs mem after) :
    after (.localSlot (fs.coeffView + 1)) = .pointer (columnField (fs.proofAddr api ℓ) 2) none := by
  refine ops.extract (lo := if fs.main then 37 else 33) (len := 2) ready.ref
    (by cases fs <;> rfl) ?_
  intro t h
  rw [←overwrite h]
  cases fs <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
