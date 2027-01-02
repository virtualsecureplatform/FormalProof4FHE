module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedPacket

@[expose] public section
/-! Read both vector lengths from their actual arguments and preserve the reborrowed proof address. -/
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

open HayateRustUllbcEval (vectorLen)

theorem vec_count (read : vecLen mem [.pointer ptr none] = some v)
    (data : ptr.load mem = some (.vector rows)) :
    v = .bits rows.length ∧ rows.length < 2^64 := by
  simp only [vecLen,Loop.StdLib.length,vectorLen,Datum.target,data,Option.bind_eq_bind,
    Option.bind_some] at read
  split at read
  · exact ⟨(Option.some.inj read).symm,by assumption⟩
  contradiction

theorem weight_count (reader : ReadOnlyAt lib fs.parent fs.size vecLen)
    (row : mem (.localSlot fs.weightsSlot) = .vector weights)
    (step : Transition lib fs.parent fs.size mem after) :
    Loop.Word after fs.sizeSlot weights.length ∧
    after (.localSlot fs.weightsSlot) = .vector weights := by
  have wire : Wired fs.parent fs.size mem [localPointer fs.weightsSlot] [fs.weightsSlot] := by
    cases fs <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨m,held,kept,len⟩ := reader.apply_wired (d := fs.sizeSlot) (fn := 153)
    step (by cases fs <;> rfl) wire (by cases fs <;> decide)
  refine ⟨vec_count len ?_,(kept.slot_eq List.mem_cons_self).trans row⟩
  change (m (.localSlot fs.weightsSlot)).present = _
  rw [held.slot_eq List.mem_cons_self,row]
  rfl

def checkField (a : Addr) := a.field (.adt 185 none) 0

theorem FoldPacket.check_wire (data : FoldPacket fs api packet ℓ mem) :
    Wired fs.parent fs.checks mem [.pointer (checkField (fs.proofAddr api ℓ)) none]
        [fs.weightsSlot,fs.sizeSlot] ∧
      taken fs.parent fs.checks mem (.localSlot fs.proofSlot) = .pointer (fs.proofAddr api ℓ) none := by
  rw [←overwrite data.reference]
  cases fs <;> exact ⟨⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem FoldPacket.check_count (data : FoldPacket fs api packet ℓ mem)
    (stored : InHeaderPacket packet (fs.proofAddr api) (foldCell proofs keys gates))
    (reader : ReadOnlyAt lib fs.parent fs.checks vecLen)
    (step : Transition lib fs.parent fs.checks mem after) :
    Loop.Word after fs.checksSlot proofs.length ∧
    SavedSlots [fs.weightsSlot,fs.sizeSlot] mem after ∧
    after (.localSlot fs.proofSlot) = .pointer (fs.proofAddr api ℓ) none := by
  obtain ⟨wire,ref⟩ := data.check_wire
  let m := taken fs.parent fs.checks mem
  have present := (wire.saved.load (fs.packet_outer api ℓ)).trans (stored _ _ data.cell)
  have atCheck : (checkField (fs.proofAddr api ℓ)).load m = some (.vector proofs) := by
    unfold m checkField
    rw [Addr.load,present]
    rfl
  obtain ⟨len,put,kept⟩ := reader.read_result (d := fs.checksSlot) (fn := 163)
    step (by cases fs <;> rfl) wire (by cases fs <;> decide)
  refine ⟨vec_count len atCheck,kept,?_⟩
  exact (congrFun put _).trans ((away (by cases fs <;> decide)).trans ref)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
