module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshAssemblyColumns

@[expose] public section
/-! Preserve both reborrowed slices and their metadata across the remaining view calls. -/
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
def FoldSite.coeffTy : FoldSite → Nat
  | .fused => 11530 | .prefixed => 24199 | .key => 41880

structure KeyColumnsAt (fs : FoldSite) (ptr : Addr) (k : Nat) (points cols coeffs : List Datum)
    (mem : Heap) : Prop where
  inputs : AssemblyBase fs k points mem
  outer : OuterRef ptr
  coeffsAt : (columnField ptr 2).load mem = some (.vector coeffs)
  keysAt : (columnField ptr 1).load mem = some (.vector cols)
  coeffsRef : mem (.localSlot (fs.coeffView - 1)) = endView (columnField ptr 2) coeffs
  keysRef : mem (.localSlot fs.keysView) = endView (columnField ptr 1) cols

theorem CoefficientsAt.key_columns
    (ready : CoefficientsAt fs ptr k points cols coeffs mem)
    (calls : AssemblyCalls lib fs build) (step : Transition lib fs.parent fs.readKeys mem after) :
    KeyColumnsAt fs ptr k points cols coeffs after := by
  obtain ⟨m,ev,read⟩ := pure_step (d := fs.keysView) (fn := 165) step calls.keys
    (by cases fs <;> rfl)
  have at₀ : m (.localSlot (fs.keysView + 1)) = .pointer (columnField ptr 1) none := by
    refine read.ops.extract (lo := 6) (len := 2) ready.ref (by cases fs <;> rfl) ?_
    intro t h
    rw [←overwrite h]
    cases fs <;> rfl
  have slice : m (.localSlot (fs.coeffView - 1)) = endView (columnField ptr 2) coeffs := by
    exact read.ops.slice (lo := 0) (a := fs.coeffTy) (b := 11131) (c := 533)
      (e := fs.coeffTy - 1) ready.view (by cases fs <;> rfl) (by cases fs <;> rfl)
  have keep := read.kept (keep := fs.baseSlots) (by cases fs <;> rfl) (by cases fs <;> decide)
  have held := read.after_locals (keep := [fs.coeffView-1]) (by cases fs <;> rfl)
    (by cases fs <;> decide)
  refine ⟨ready.inputs.saved keep,ready.outer,
    (keep.load (outer_column ready.outer 2)).trans ready.coeffsAt,
    (keep.load (outer_column ready.outer 1)).trans ready.keysAt,
    (held.slot_eq List.mem_cons_self).trans slice,?_⟩
  exact read.view_at ((read.moved 0 (fs.keysView + 1) (by cases fs <;> rfl)).trans
    (congrArg some at₀))
    (((read.saved [] (by cases fs <;> rfl)).load (outer_column ready.outer 1)).trans ready.keysAt)

def FoldSite.loadedSlots (fs : FoldSite) := [fs.coeffView - 1,fs.keysView - 1] ++ fs.baseSlots

structure ColumnsReady (fs : FoldSite) (ptr : Addr) (k : Nat) (points cols coeffs : List Datum)
    (mem : Heap) : Prop where
  inputs : AssemblyBase fs k points mem
  outer : OuterRef ptr
  coeffsAt : (columnField ptr 2).load mem = some (.vector coeffs)
  keysAt : (columnField ptr 1).load mem = some (.vector cols)
  coeffsRef : mem (.localSlot (fs.coeffView - 1)) = endView (columnField ptr 2) coeffs
  keysRef : mem (.localSlot (fs.keysView - 1)) = endView (columnField ptr 1) cols

theorem KeyColumnsAt.loaded (ready : KeyColumnsAt fs ptr k points cols coeffs mem)
    (calls : AssemblyCalls lib fs build) (step : Transition lib fs.parent fs.readValues mem after) :
    ColumnsReady fs ptr k points cols coeffs after := by
  obtain ⟨m,ev,read⟩ := pure_step (d := fs.evalView) (fn := 165) step calls.values
    (by cases fs <;> rfl)
  have slice : m (.localSlot (fs.keysView - 1)) = endView (columnField ptr 1) cols := by
    exact read.ops.slice (lo := 0) (a := fs.coeffTy + 4) (b := 11062) (c := 533)
      (e := fs.coeffTy + 3) ready.keysRef (by cases fs <;> rfl) (by cases fs <;> rfl)
  have keep := read.kept (keep := fs.baseSlots) (by cases fs <;> rfl) (by cases fs <;> decide)
  have a₀ := read.kept (keep := [fs.coeffView-1]) (by cases fs <;> rfl) (by cases fs <;> decide)
  have b₀ := read.after_locals (keep := [fs.keysView-1]) (by cases fs <;> rfl)
    (by cases fs <;> decide)
  exact ⟨ready.inputs.saved keep,ready.outer,
    (keep.load (outer_column ready.outer 2)).trans ready.coeffsAt,
    (keep.load (outer_column ready.outer 1)).trans ready.keysAt,
    (a₀.slot_eq List.mem_cons_self).trans ready.coeffsRef,(b₀.slot_eq List.mem_cons_self).trans slice⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
