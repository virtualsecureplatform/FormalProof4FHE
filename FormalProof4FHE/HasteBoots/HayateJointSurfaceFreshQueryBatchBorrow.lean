module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryDirect

@[expose] public section
/-! Separate the switch profile allocation from the mutable transcript and recover the exact batch table reference. -/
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
open NativeRootMessage (Digest)
open Parents (Locals readPart ambient)
open Loop.Wiring.Scratch (splitSteps locals_kept)
variable {ids : Fin 4 → Digest} {lo len cell : Nat} {m : Heap} {arg body : Datum}
open HayateRustUllbcEffects (base)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (away root_eq)
open Parents (Prepared)
variable {pin total : Nat} {table₀ : Addr} {fields₀ : HeaderData}
    {dims : Dimensions} {test₀ : DigitTest} {mid₀ : Heap}
structure VisitorInput (pin : Nat) (mem : Heap) (ptr : Addr) (num width : Nat) : Prop where
  ref : mem (.localSlot 2) = .pointer ptr none
  tables : mem (.localSlot 3) = .pointer (migrate push tablePointer) none
  profile : QueryProfile mem ptr num width
  distinct : base ptr ≠ some (.allocation (Visitor.keyCell pin))

theorem visitor_separate (pin : Nat) (out : SecureRef true ptr) :
    base (migrate push ptr) ≠ some (.allocation (Visitor.keyCell pin)) := by
  induction ptr with
  | root r =>
    cases r with
    | localSlot d => exact (out.outer d rfl).elim
    | global d => nofun
    | allocation d =>
      have safe := out _ rfl
      simp only [shield,Bool.true_and,Bool.not_eq_true',beq_eq_false_iff_ne] at safe
      change some (Root.allocation (2*d+1)) ≠ some (.allocation (2*(2*(2*pin)+1)+1))
      simp only [ne_eq,Option.some.injEq,Root.allocation.injEq]
      omega
  | staticText => nofun
  | field _ _ _ ih | element _ _ ih | metadata _ ih | slice _ _ ih => exact ih out

theorem VisitorInput.kept (data : VisitorInput pin mem ptr num width)
    (h : SavedSlots [2,3] mem after) : VisitorInput pin after ptr num width :=
  ⟨(h.slot_eq (by decide)).trans data.ref,(h.slot_eq (by decide)).trans data.tables,
    data.profile.kept h,data.distinct⟩

theorem visitor_table
    (sent : PreparedAt 20 117 mem m ev)
    (tables : mem (.localSlot 91) = batchReference 3)
    (size : ev.request.values.length = (sourceBody 64).arity) :
    enter 64 ev.taken ev.request.values (.localSlot 3) =
      .pointer (migrate push tablePointer) none := by
  have ref := sent.argument (k := 64) (n := 2) (d := 241) size rfl
  have arg := sent.ops.extract (lo := 13) (len := 1) (dst := 241) tables
    (by decide +kernel) (val := batchReference 3) (by
      intro _ live
      rw [←overwrite live]
      rfl)
  exact ref.trans (congrArg (value push) arg)

theorem prepared_receipt
    (valid : p.Valid (handler lib fuel depth) lib.cleanup i)
    (pc : p.number = j) (event : p.event = some ev) :
    Prepared i j p.mem p.middle ev.taken ev.request.values := by
  subst j
  have sent := valid.called
  rw [event] at sent
  obtain ⟨⟨_,_,last⟩,call⟩ := sent.visible
  exact Parents.prepared valid.hit last valid.localRun call.prepared

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
