module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshAssemblyMoves

@[expose] public section
/-! Prove the first dereference uses the gate coefficients of the same submitted proof. -/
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
structure AssemblyCalls (lib : Imports S) (fs : FoldSite) (build : SwitchBuilders) : Prop where
  coeffs : ReadOnlyAt lib fs.parent fs.readCoeffs derefVec
  keys : ReadOnlyAt lib fs.parent fs.readKeys derefVec
  values : ReadOnlyAt lib fs.parent fs.readValues derefVec
  empty : fs.main = true → ReadOnlyAt lib fs.parent fs.extra emptySources
  run : ReadOnlyAt lib fs.parent fs.assemble build.batch

theorem BuildMethods.assembly (calls : BuildMethods lib build) :
    AssemblyCalls lib .key build :=
  ⟨calls.coefficients,calls.keys,calls.values,nofun,calls.batch⟩

structure CoefficientsAt (fs : FoldSite) (ptr : Addr) (k : Nat) (points cols coeffs : List Datum)
    (mem : Heap) : Prop where
  inputs : AssemblyBase fs k points mem
  outer : OuterRef ptr
  ref : mem (.localSlot fs.proofSlot) = .pointer ptr none
  coeffsAt : (columnField ptr 2).load mem = some (.vector coeffs)
  keysAt : (columnField ptr 1).load mem = some (.vector cols)
  view : mem (.localSlot fs.coeffView) = endView (columnField ptr 2) coeffs

theorem AssemblyStart.coefficients
    (ready : AssemblyStart fs api ℓ k points (foldCell proofs (.vector cols) (.vector coeffs)) mem)
    (calls : AssemblyCalls lib fs build) (step : Transition lib fs.parent fs.readCoeffs mem after) :
    CoefficientsAt fs (fs.proofAddr api ℓ) k points cols coeffs after := by
  obtain ⟨m,ev,read⟩ := pure_step (d := fs.coeffView) (fn := 169) step calls.coeffs
    (by cases fs <;> rfl)
  have out := fs.packet_outer api ℓ
  have c : (columnField (fs.proofAddr api ℓ) 2).load mem = some (.vector coeffs) := by
    rw [columnField,Addr.load,ready.cell]
    rfl
  have r : (columnField (fs.proofAddr api ℓ) 1).load mem = some (.vector cols) := by
    rw [columnField,Addr.load,ready.cell]
    rfl
  have keep := read.kept (keep := [fs.proofSlot]) (by cases fs <;> rfl) (by cases fs <;> decide)
  have saved := read.after_locals (keep := fs.baseSlots) (by cases fs <;> rfl)
    (by cases fs <;> decide)
  refine ⟨(ready.moves read.ops).saved saved,out,
    (keep.slot_eq List.mem_cons_self).trans ready.ref,
    (keep.load (outer_column out 2)).trans c,(keep.load (outer_column out 1)).trans r,?_⟩
  exact read.view_at ((read.moved 0 (fs.coeffView + 1) (by cases fs <;> rfl)).trans
    (congrArg some (ready.column read.ops)))
    (((read.saved [] (by cases fs <;> rfl)).load (outer_column out 2)).trans c)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
