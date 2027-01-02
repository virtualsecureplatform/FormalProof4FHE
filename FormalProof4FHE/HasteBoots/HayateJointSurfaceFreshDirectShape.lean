module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDirectReads

@[expose] public section
/-! Derive direct product shapes from the caller words and identify the shape loan sent to the verifier. -/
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
structure DirectShapeReady (b : Bool) (api : Surface) (ℓ id : Nat) (sh z : Datum)
    (mem : Heap) : Prop where
  tx : mem (.localSlot (directTx b)) = directReceiver b id
  reference : mem (.localSlot (directData b)) = .pointer ((productSite b).envelope api ℓ) none
  proof : (directAddr b api ℓ).load mem = some z
  separate : base (migrate push (directAddr b api ℓ)) ≠ some (.allocation (directChildId b id))
  layout : mem (.localSlot (directShape b)) = sh

theorem DirectWords.construct (st : DirectWords b api ptr ℓ id num width z mem)
    (calls : DirectProductMethods lib b build₀)
    (dim : mem (.localSlot (directWidthSlot b)) = .bits width)
    (step : Transition lib (role b .direct16) (directBuild b) mem after) :
    ∃ sh, build₀ num width (productSite b).arity = some sh ∧
      DirectShapeReady b api ℓ id sh z after := by
  have wire : Wired (role b .direct16) (directBuild b) mem
      [.bits num,.bits width,.bits (productSite b).arity] [directTx b,directData b] := by
    rw [←overwrite st.vars,←overwrite dim,←overwrite st.digits]
    cases b <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨read,_,kept⟩ := calls.shape.read_result (d := directShape b)
    (fn := if b then 110 else 965) step (by cases b <;> rfl) wire (by cases b <;> decide)
  exact ⟨_,read,(kept.slot_eq List.mem_cons_self).trans st.tx,
    (kept.slot_eq (by simp)).trans st.reference,
    (kept.load (directAddr_outer b api ℓ)).trans st.proof,st.separate,rfl⟩

theorem DirectShapeReady.borrowed (st : DirectShapeReady b api ℓ id sh z mem)
    (calls : DirectProductMethods lib b build₀)
    (step : Transition lib (role b .direct16) (directView b) mem after) :
    DirectShapeReady b api ℓ id sh z after ∧
      after (.localSlot (directShape b - 2)) = localPointer (directShape b) := by
  obtain ⟨m,ev,read⟩ := pure_step (d := if b then 176 else 198) (fn := 111)
    step calls.view (by cases b <;> rfl)
  have kept := read.kept (keep := [directTx b,directData b,directShape b])
    (by cases b <;> rfl) (by cases b <;> decide)
  have ref : m (.localSlot (directShape b - 2)) = localPointer (directShape b) := by
    refine read.ops.extract (lo := 3) (len := 2) st.layout (by cases b <;> rfl) ?_
    intro t _
    cases b <;> rfl
  have late := read.after_locals (keep := [directShape b - 2]) (by cases b <;> rfl)
    (by cases b <;> decide)
  exact ⟨⟨(kept.slot_eq List.mem_cons_self).trans st.tx,(kept.slot_eq (by simp)).trans st.reference,
    (kept.load (directAddr_outer b api ℓ)).trans st.proof,st.separate,
    (kept.slot_eq (by simp)).trans st.layout⟩,(late.slot_eq List.mem_cons_self).trans ref⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
