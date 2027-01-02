module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedBorrow

@[expose] public section
/-! Match every prepared product argument and the retained data behind its reference. -/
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

def FoldSite.argv (fs : FoldSite) (api : Surface) (ptr : Addr) (ℓ id : Nat)
    (weights : List Datum) :=
  [Datum.pointer (.root (fs.transcript id)) none,rolePointer ptr fs.profile,
    localPointer fs.shapeSlot,.pointer (fs.proofAddr api ℓ) none,
    endView (.root (.localSlot fs.weightsSlot)) weights,.bits fs.arity]

set_option maxHeartbeats 22000000 in
theorem ProductLoans.wired (args : ProductLoans fs api ptr ℓ id mem)
    (digits : mem (.localSlot fs.digitsSlot) = .bits fs.digitCount)
    (view : mem (.localSlot fs.viewSlot) = endView (.root (.localSlot fs.weightsSlot)) weights) :
    Wired fs.parent fs.product mem (fs.argv api ptr ℓ id weights) fs.borrowed := by
  let srcTy := match fs with | .fused => 11277 | .prefixed => 23857 | .key => 41727
  let dstTy := match fs with | .fused => 11276 | .prefixed => 23856 | .key => 41726
  have first := front_step (i := fs.parent) (j := fs.product) (off := 0)
    (by intro b h; cases fs <;> cases h <;> rfl)
    (borrow_run (dst := fs.viewSlot - 1) (a := srcTy) (b := 11274) (c := 533) (e := dstTy) view)
  have start : front fs.parent fs.product mem = lastFront fs.parent fs.product 0 mem := by
    cases fs <;> rfl
  refine ⟨?_,?_⟩ <;> rw [taken,start,first,←overwrite args.tx,←overwrite args.pcs,
    ←overwrite args.shape,←overwrite args.proof,←overwrite digits] <;> cases fs
  all_goals first | rfl | exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

structure ProductRequest (fs : FoldSite) (api : Surface) (ptr : Addr) (ℓ id : Nat)
    (sh z : Datum) (weights : List Datum) (mem : Heap) (xs : List Datum) : Prop where
  args : xs = fs.argv api ptr ℓ id weights
  layout : mem (.localSlot fs.shapeSlot) = sh
  rows : mem (.localSlot fs.weightsSlot) = .vector weights
  data : (fs.proofAddr api ℓ).load mem = some z
  separate : base (migrate push (fs.proofAddr api ℓ)) ≠ some (.allocation (fs.childId id))

theorem FoldContext.request (args : FoldContext fs api ptr ℓ id num width z weights mem)
    (calls : ProductMethods lib fs build₀)
    (layout : mem (.localSlot fs.shapeSlot) = sh)
    (step : Transition lib fs.parent fs.view mem p.mem)
    (valid : p.Valid (handler lib fuel depth) lib.cleanup fs.parent)
    (pc : p.number = fs.product) (event : p.event = some ev) :
    ProductRequest fs api ptr ℓ id sh z weights ev.taken ev.request.values := by
  obtain ⟨saved,refs,view⟩ := args.deref calls step
  have wire := refs.wired ((saved.slot_eq List.mem_cons_self).trans args.digits) view
  obtain ⟨xs,held⟩ := wire.live valid pc event
  have keep := saved.trans held
  exact ⟨xs,(keep.slot_eq (by simp [FoldSite.borrowed])).trans layout,
    (keep.slot_eq (by simp [FoldSite.borrowed])).trans args.rows,
    (keep.load (fs.packet_outer api ℓ)).trans args.proof,args.separate⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
