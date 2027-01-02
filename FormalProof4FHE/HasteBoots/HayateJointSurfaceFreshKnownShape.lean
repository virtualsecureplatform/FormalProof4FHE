module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKnownArgs

@[expose] public section
/-! Calculate both matrix dimensions and the challenge label at the actual nested point call. -/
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
open Loop.Wiring (front)

theorem receipt_front {p : Passage S} {ev : Receipt}
    (valid : p.Valid (handler lib fuel depth) lib.cleanup i)
    (pc : p.number = j) (event : p.event = some ev)
    (wire : front i j p.mem = some (xs,m₀)) :
    ev.request.values = xs ∧ ev.taken = m₀ := by
  subst j
  have call := valid.called
  rw [event] at call
  obtain ⟨⟨_,_,kind⟩,inv⟩ := call.visible
  simpa only [front,valid.hit,Option.bind_eq_bind,Option.bind_some,kind,valid.localRun,
    inv.prepared,pure,Option.some.injEq,Prod.mk.injEq] using wire

theorem ReadOnlyAt.post_heap (installed : ReadOnlyAt lib i j f)
    (tr : Transition lib i j mem after) (pc : producer i j = some (d,fn))
    (wire : front i j mem = some (xs,m₀)) (arg : f m₀ xs = some v) :
    after = replace m₀ (.localSlot d) v := by
  obtain ⟨_,_,_,valid,num,rfl,rfl⟩ := tr
  obtain ⟨ev,call,put⟩ := read_only_call installed valid num pc
  obtain ⟨args,heap⟩ := receipt_front valid num call.event wire
  have got := call.value
  rw [args,heap,arg,Option.some.injEq] at got
  rw [put,heap,←got]

theorem KnownMethods.num_vars (methods : KnownMethods machine compute)
    (args : KnownArgs mem tr pp num width) (call : Transition machine 59 19 mem after) :
    KnownArgs after tr pp num width ∧ after (.localSlot 28) = .pointer tr none ∧
      after (.localSlot 29) = .bits num := by
  have wire : Wired 59 19 mem [.pointer pp none] [1,2] := by
    rw [←overwrite args.tx,←overwrite args.param]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have saved := wire.saved
  have base := args.kept saved
  have put := (recorded_read methods.vars).post_heap (d := 29) (fn := 109) call rfl
    wire.args_eq (v := .bits num) base.numVars
  have ptr : taken 59 19 mem (.localSlot 28) = .pointer tr none := by
    rw [←overwrite args.tx,←overwrite args.param]
    rfl
  rw [put]
  exact ⟨args.kept (saved.write _ (by decide)),ptr,rfl⟩

def knownLabel := Addr.root (.localSlot 42)

set_option maxHeartbeats 16000000 in
theorem KnownMethods.draw (methods : KnownMethods machine compute)
    (safe : ReadOnly machine) (args : KnownArgs origin tr pp num width)
    (prior : Before machine 59 23 origin mem) :
    front 59 23 mem = some (drawArgs tr knownLabel knownChallenge.length num width,taken 59 23 mem) ∧
      knownLabel.load (taken 59 23 mem) = some (.array (encode knownChallenge)) := by
  have walk := prior.walk (pcs := beforeVars ++ [19,21]) known_unique (by decide) (by decide)
  obtain ⟨_,pre,tail⟩ := walk.split
  obtain ⟨m₁,call,last⟩ := tail.uncons
  obtain ⟨now,tx,n⟩ := methods.num_vars (args.kept (methods.kept safe pre (by exact fun _ h => h))) call
  have wire : Wired 59 21 m₁ [.pointer pp none] [28,29] := by
    rw [←overwrite now.param]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨kept,w⟩ := (recorded_read methods.width).wired (d := 31) (fn := 77) last.single rfl
    wire (by decide) (val := .bits width) fun _ saved =>
      (saved.load (a₀ := geometryWord pp 1) now.outer).trans now.widthEq
  rw [←overwrite ((kept.slot_eq (by decide)).trans tx),←overwrite ((kept.slot_eq (by decide)).trans n),
    ←overwrite w]
  exact ⟨rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
