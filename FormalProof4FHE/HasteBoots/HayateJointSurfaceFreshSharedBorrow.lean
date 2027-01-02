module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedBuilder

@[expose] public section
/-! Check the slice borrow and the four references prepared before dereferencing the weight vector. -/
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

def FoldSite.txAt (fs : FoldSite) := fs.viewSlot - (if fs.main then 7 else 6)
def FoldSite.borrowed (fs : FoldSite) :=
  [fs.digitsSlot,fs.weightsSlot,fs.shapeSlot]

structure ProductLoans (fs : FoldSite) (api : Surface) (ptr : Addr) (ℓ id : Nat)
    (mem : Heap) : Prop where
  tx : mem (.localSlot fs.txAt) = .pointer (.root (fs.transcript id)) none
  pcs : mem (.localSlot (fs.viewSlot - 5)) = rolePointer ptr fs.profile
  shape : mem (.localSlot (fs.viewSlot - 4)) = localPointer fs.shapeSlot
  proof : mem (.localSlot (fs.viewSlot - 2)) = .pointer (fs.proofAddr api ℓ) none

theorem FoldContext.borrow (args : FoldContext fs api ptr ℓ id num width z weights mem) :
    Wired fs.parent fs.view mem [localPointer fs.weightsSlot] fs.borrowed ∧
    ProductLoans fs api ptr ℓ id (taken fs.parent fs.view mem) := by
  rw [←overwrite args.profile.arg,←allocated_value args.profile.cell,←overwrite args.reference]
  cases fs with
  | key =>
    rw [←overwrite (args.transcript rfl)]
    exact ⟨⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  | fused | prefixed =>
    exact ⟨⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem FoldContext.deref (args : FoldContext fs api ptr ℓ id num width z weights mem)
    (calls : ProductMethods lib fs build₀) (step : Transition lib fs.parent fs.view mem after) :
    SavedSlots fs.borrowed mem after ∧ ProductLoans fs api ptr ℓ id after ∧
    after (.localSlot fs.viewSlot) = endView (.root (.localSlot fs.weightsSlot)) weights := by
  obtain ⟨wire,loans⟩ := args.borrow
  have load := (wire.saved.slot_eq (List.mem_cons_of_mem _ List.mem_cons_self)).trans args.rows
  have read : derefVec (taken fs.parent fs.view mem) [localPointer fs.weightsSlot] =
      some (endView (.root (.localSlot fs.weightsSlot)) weights) := by
    simp only [derefVec,Loop.StdLib.sliceView,localPointer,Addr.load,load]
    rfl
  have put := calls.view.post_heap (d := fs.viewSlot) (fn := 178)
    step (by cases fs <;> rfl) wire.args_eq read
  rw [put]
  refine ⟨wire.saved.write _ (by cases fs <;> decide),⟨?_,?_,?_,?_⟩,root_eq ..⟩
  · exact (away (by cases fs <;> decide)).trans loans.tx
  · exact (away (by cases fs <;> decide)).trans loans.pcs
  · exact (away (by cases fs <;> decide)).trans loans.shape
  exact (away (by cases fs <;> decide)).trans loans.proof

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
