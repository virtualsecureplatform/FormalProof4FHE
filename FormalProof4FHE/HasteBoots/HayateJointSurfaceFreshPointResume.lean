module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPointMethods

@[expose] public section
/-! Follow the remaining Rust blocks while retaining both the heap and active transcript state. -/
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
def Resumes (lib : Imports S) (i : Nat) (post : Heap) (y : S)
    (pc : Option Nat) (mem : Heap) (x : S) :=
  ∃ fuel depth ps, Execution (handler lib fuel depth) lib.cleanup i post y pc mem x ps

theorem Frame.resumes (frame : Frame lib fuel depth i x mem xs post ans y) :
    Resumes lib i post y (some 0) (enter i mem xs) x := by
  obtain ⟨path,ran,_⟩ := frame.trace
  exact ⟨_,_,path,ran⟩

theorem Resumes.done (ran : Resumes lib i post y none mem x) : post = mem ∧ y = x := by
  obtain ⟨_,_,_,run⟩ := ran
  cases run
  exact ⟨rfl,rfl⟩

def singleStep (lib : Imports S) (i j : Nat) (mem : Heap) (x : S) (fuel depth : Nat) :=
  (source i j).bind fun b => block (handler lib fuel depth) lib.cleanup i b mem x

theorem Resumes.local_step (ran : Resumes lib i post y (some j) mem x)
    (eval : ∀ fuel depth, ∃ after, singleStep lib i j mem x fuel depth =
      some (pc,after,x) ∧ test after) :
    ∃ after, test after ∧ Resumes lib i post y pc after x := by
  obtain ⟨fuel,depth,_,run⟩ := ran
  obtain ⟨m,eq,good⟩ := eval fuel depth
  cases run with
  | cons valid rest =>
    simp only [singleStep,valid.hit,Option.bind_some,valid.executed,
      Option.some.injEq,Prod.mk.injEq] at eq
    rw [eq.1,eq.2.1,eq.2.2] at rest
    exact ⟨m,good,_,_,_,rest⟩

theorem Resumes.record (ran : Resumes machine i post stop (some j) mem start)
    (record : Records machine i j spec) (sig : producer i j = some (d,fn))
    (next : ∀ m, nextBlock machine i j m = some pc) (wire : Wired i j mem xs keep) :
    ∃ mid m q ans ops out, SavedSlots keep mem m ∧ q.values = xs ∧ spec m q ans ops ∧
      effects m xs ans.changes = some out ∧ Emits (written start).closed.length start mid ops ∧
      (written mid).closed = (written start).closed ∧ m = taken i j mem ∧
      Resumes machine i post stop pc (replace out (.localSlot d) ans.value) mid := by
  obtain ⟨_,_,_,run⟩ := ran
  cases run with
  | cons valid rest =>
    obtain ⟨ev,event,_,sent,placed,_⟩ := Loop.produced sig valid rfl
    obtain ⟨args,saved⟩ := wire.live valid rfl event
    have called := valid.called
    rw [event] at called
    obtain ⟨⟨_,_,kind⟩,call⟩ := called.visible
    have pos := wire.args_eq
    simp only [Loop.Wiring.front,valid.hit,Option.bind_eq_bind,Option.bind_some,kind,
      valid.localRun,call.prepared,pure,Option.some.injEq,Prod.mk.injEq] at pos
    have stored := call.changed
    obtain ⟨ops,matched,em,closed⟩ := record _ _ _ _ _ sent
    rw [args] at stored
    rw [next_block valid rfl (next _),placed] at rest
    exact ⟨_,_,_,_,ops,_,saved,args,matched,stored,em,closed,pos.2,_,_,_,rest⟩

structure SameSession (start stop : State α T) (ops : List Token) : Prop where
  emits : Emits (written start).closed.length start stop ops
  closed : (written stop).closed = (written start).closed

theorem SameSession.idle (start : State α T) : SameSession start start [] :=
  ⟨.nil _ _,rfl⟩

theorem SameSession.join {us vs : List Token}
    (a : SameSession start mid us) (b : SameSession mid stop vs) :
    SameSession start stop (us ++ vs) := by
  have h := b.emits
  rw [a.closed] at h
  exact ⟨a.emits.then_emit h,b.closed.trans a.closed⟩

theorem SameSession.silent (a : SameSession start mid ops) (b : SameSession mid stop []) :
    SameSession start stop ops := by
  simpa only [List.append_nil] using a.join b

theorem Resumes.read (ran : Resumes machine i post stop (some j) mem start)
    (record : Records machine i j (quietRead f)) (sig : producer i j = some (d,fn))
    (next : ∀ m, nextBlock machine i j m = some pc) (wire : Wired i j mem xs keep) :
    ∃ mid m v, SavedSlots keep mem m ∧ f m xs = some v ∧ SameSession start mid [] ∧ m = taken i j mem ∧
      Resumes machine i post stop pc (replace m (.localSlot d) v) mid := by
  obtain ⟨mid,m,q,r,_,out,save,args,⟨read,empty,rfl⟩,changed,issued,closed,pos,rest⟩ :=
    ran.record record sig next wire
  rw [empty] at changed
  have eq : m = out := Option.some.inj changed
  subst out
  rw [args] at read
  exact ⟨_,_,_,save,read,⟨issued,closed⟩,pos,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
