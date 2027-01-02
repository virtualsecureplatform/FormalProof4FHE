module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryBatchEntry

@[expose] public section
/-! Limit the executed FnMut callback to the captured transcript and keep both shared arguments and the pending Vec::push receiver. -/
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
theorem load_away_key (different : base ptr ≠ some (.allocation cell)) (r : Datum) :
    ptr.load (replace mem (.allocation cell) r) = ptr.load mem := by
  induction ptr with
  | root loc =>
    have nz : loc ≠ .allocation cell := fun eq => different (congrArg some eq)
    rw [Addr.load,Addr.load,away nz]
  | staticText => rfl
  | field _ _ _ ih | element _ _ ih | metadata _ ih | slice _ _ ih =>
    rw [Addr.load,Addr.load,ih different]

theorem VisitorInput.write (data : VisitorInput pin mem ptr num width) (r : Datum) :
    VisitorInput pin (replace mem (.allocation (Visitor.keyCell pin)) r) ptr num width :=
  ⟨(away (by simp)).trans data.ref,(away (by simp)).trans data.tables,
    ⟨data.profile.outer,(load_away_key (ptr := geometryWord ptr 0) data.distinct r).trans
      data.profile.vars,(load_away_key (ptr := geometryWord ptr 1) data.distinct r).trans
      data.profile.columns⟩,data.distinct⟩

def visitorCursor := Datum.pointer (.root (.localSlot 5)) none

theorem visitor_callback {g : Visitor} (vector : g ≠ .rotation)
    (safe : Storage lib) (valid : p.Valid (handler lib fuel depth) lib.cleanup g.method)
    (site : p.number = 4) (event : p.event = some ev)
    (ready : g.Loaded total (Visitor.keyCell pin) [] p.mem) :
    FixedArgs g.method 4 p.mem p.middle ev.request.values ∧
    SavedSlots [2,3,5] p.mem ev.taken ∧ ev.taken (.localSlot 12) = visitorCursor ∧
    ∃ r, SavedSlots [2,3,5,12] (replace ev.taken (.allocation (Visitor.keyCell pin)) r) p.after := by
  have sig : (source g.method 4).any (fun b =>
      b.body.all (Loop.Wiring.Scratch.operation [2,3,5]) && match b.exit with
      | .call inv .. => staticTarget inv.func &&
        inv.args.all (Loop.Wiring.Scratch.allowed [2,3,5,12]) &&
        Loop.Wiring.Scratch.writable [2,3,5,12] inv.dest
      | _ => false) = true := by cases g <;> first | contradiction | decide +kernel
  have child : childDest g.method 4 = some (g.callback,15) := by cases g <;> first | contradiction | decide +kernel
  have called := valid.called
  rw [event] at called
  obtain ⟨⟨_,_,kind⟩,call⟩ := called.visible
  simp only [←site,valid.hit,Option.any_some,kind,Bool.and_eq_true] at sig
  simp only [childDest,←site,valid.hit,Option.bind_eq_bind,Option.bind_some,kind] at child
  obtain ⟨body,⟨⟨direct,args⟩,out⟩⟩ := sig
  obtain ⟨ops,held⟩ := fixed_args valid.hit kind valid.localRun call.prepared direct args
  obtain ⟨⟨_,post,frame⟩,_⟩ := child_invocation child call
  rw [site] at ops
  have kept := (locals_kept valid.localRun body).trans (held.thin (other := [2,3,5]) (by decide))
  have ref : p.middle (.localSlot 12) = visitorCursor :=
    ops.ops.set (idx := 4) (len := 1) (by cases g <;> first | contradiction | decide +kernel) (by intro; cases g <;> first | contradiction | rfl)
  refine ⟨ops,kept,(held.slot_eq (by decide)).trans ref,?_⟩
  have recv := Visitor.receiver (g := g) ops ready.ref
  have cap := (kept.allocations _).trans ready.fields
  have ret := safe.worker_preserves g.active frame
    (transcript := 2 * Visitor.keyCell pin + 1) (tail := [])
    ⟨MachineCode.arg frame.size recv,(mirror g.callback _ _ _).trans (congrArg (value push) cap),by
      have diff := ready.diff
      change 2 * g.cell + 1 ≠ 2 * Visitor.keyCell pin + 1
      omega⟩
  obtain ⟨r,eq⟩ := worker_effects g.active recv cap ret
    (reply_iff.mp frame.returned).2 call.changed
  have end₀ := valid.leaves
  rw [kind,HayateRustUllbcExit.leave] at end₀
  rw [←(Prod.mk.inj (Option.some.inj end₀)).2]
  exact ⟨r,eq ▸ Loop.Wiring.Scratch.write_kept call.placed out⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
