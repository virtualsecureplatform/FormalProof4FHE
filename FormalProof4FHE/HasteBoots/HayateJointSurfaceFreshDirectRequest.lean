module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDirectShape

@[expose] public section
/-! Match each source call's actual arguments with its entered verifier frame. -/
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
structure DirectRequest (b : Bool) (api : Surface) (ℓ id : Nat) (sh z : Datum)
    (mem : Heap) (xs : List Datum) : Prop where
  tx : xs[0]? = some (directReceiver b id)
  ref : xs[1]? = some (localPointer (directShape b))
  cell : xs[directIndex b]? = some (.pointer (directAddr b api ℓ) none)
  layout : mem (.localSlot (directShape b)) = sh
  proof : (directAddr b api ℓ).load mem = some z
  separate : base (migrate push (directAddr b api ℓ)) ≠ some (.allocation (directChildId b id))

theorem DirectShapeReady.request (st : DirectShapeReady b api ℓ id sh z mem)
    (layout : mem (.localSlot (directShape b - 2)) = localPointer (directShape b))
    (sent : PreparedAt (role b .direct16) (directAt b) mem after ev) :
    DirectRequest b api ℓ id sh z ev.taken ev.request.values := by
  have keep := sent.ops.kept (keep := [directTx b,directShape b - 2]) (by cases b <;> rfl)
  have held := sent.saved [directShape b] (by cases b <;> rfl)
  have ref : after (.localSlot (if b then 180 else 201)) =
      .pointer (directAddr b api ℓ) none := by
    refine sent.ops.extract (lo := if b then 7 else 4) (len := 2) st.reference
      (by cases b <;> rfl) ?_
    intro m h
    rw [←overwrite h]
    cases b <;> rfl
  exact ⟨(sent.moved 0 (directTx b) (by cases b <;> rfl)).trans
      (congrArg some ((keep.slot_eq List.mem_cons_self).trans st.tx)),
    (sent.moved 1 (directShape b - 2) (by cases b <;> rfl)).trans
      (congrArg some ((keep.slot_eq (by simp)).trans layout)),
    (sent.moved _ (if b then 180 else 201) (by cases b <;> rfl)).trans (congrArg some ref),
    (held.slot_eq List.mem_cons_self).trans st.layout,
    (held.load (directAddr_outer b api ℓ)).trans st.proof,st.separate⟩

theorem DirectRequest.entered
    (req : DirectRequest b api ℓ id sh (relationCell zv rows) mem xs)
    (present : sh.present = some sh) (fixed : value push sh = sh)
    (stable : value push (relationCell zv rows) = relationCell zv rows)
    (size : xs.length = (sourceBody (directParent b)).arity) :
    DirectStart b sh zv rows (enter (directParent b) mem xs) := by
  let pos := Addr.root (.localSlot (directShape b))
  have shape : pos.load mem = some sh := by rw [show pos = Addr.root _ from rfl,Addr.load,req.layout,present]
  have diff : base (migrate push pos) ≠ some (.allocation (directChildId b id)) := by
    cases b
    · change some (Root.allocation (2*191)) ≠ some (.allocation (2*(2*(2*id)+1)+1))
      simp only [ne_eq,Option.some.injEq,Root.allocation.injEq]
      omega
    exact nofun
  refine ⟨directChildId b id,migrate push pos,migrate push (directAddr b api ℓ),?_,
    MachineCode.arg size req.ref,MachineCode.arg size req.cell,
    ⟨outer_enter shape fixed _ xs,diff⟩,⟨outer_enter req.proof stable _ xs,req.separate⟩⟩
  exact (MachineCode.arg size req.tx).trans (by cases b <;> rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
