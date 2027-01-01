module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshScheduleResult

@[expose] public section
/-! Preserve the entire pre-call heap on a successful pure method and record its exact result slot. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n k l dst fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S} {s : Surface}
    {x y : S} {mem post first after : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {v : Entry}
open Parents (Before)
open Loop (Incoming uniqueFrom)
open Loop.Wiring.Prelude (Transition)
variable {back : Incoming}
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcExit (readBits)
open HayateRustUllbcHeap renaming Address → Addr
open Loop.Wiring.Prelude (Walk)
open Parents (batchPrior walk_kept Foreign)
open Loop.Wiring (Kept Outer)
variable {slot ty yes : Nat}
open Parents (Front atCell Seed)
open HayateRustUllbcRelocate (value push)
variable {packet ident : Datum} {idx : Nat}
open Loop.Wiring (Wired)
open HayateRustUllbcCall (Request)
variable {ptr : Addr} {req : Request}
open Cells (Services Choice)
open Erasure (State Base instrument)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open Loop.Wiring.Prelude (Radix Other)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {svc : Services α T}
    {radix : Radix} {other : Other} {start stop : State α T}
variable {note : Erasure.Annotation α T} {func : PureFn}
open HayateRustVerifiers (role)
open Loop (overwrite)
open Loop.Wiring.Prelude (observedSlot)
variable {b : Bool} {last mid : Heap}
variable {site : BatchSite} {refs : List Datum} {output err : Datum}
variable {ad : StatementAdapters}
variable {caller : Logged.Router α T} {d fn : Nat} {pc₀ : Passage S} {ev : Receipt}
    {f : PureFn} {r : RosterMethods} {read : PortReader α}

def ReadOnlyAt (lib : Imports S) (i j : Nat) (f : PureFn) :=
  ∀ x mem req ans y, lib.foreign i j x mem req = some (ans,y) →
    f mem req.values = some ans.value ∧ ans.changes = []

theorem ReadOnlyAt.provides (ok : ReadOnlyAt lib i j f) : Provides lib i j f :=
  fun x m q ans y hit => (ok x m q ans y hit).1

theorem read_only_method (ok : caller.Handles obj setup w device)
    (route : ∀ x m q, caller.select i j x m q =
      Loop.StdLib.method x ((f m q.values).map (fun d => ⟨d,[]⟩))) :
    ReadOnlyAt (instrument device note) i j f := by
  intro x m q r y hit
  unfold instrument at hit
  obtain ⟨⟨ans,target⟩,ret,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  obtain ⟨_,resp⟩ := ok.response _ _ _ _ _ _ _ ret
  rw [route] at resp
  cases found : f m q.values with
  | none => rw [found,Option.map_none,Loop.StdLib.method] at resp; cases resp
  | some val =>
    rw [found,Option.map_some,Loop.StdLib.method] at resp
    rw [(resp.unique Logged.Method.pure).1]
    exact ⟨rfl,rfl⟩

theorem read_only_call (ok : ReadOnlyAt lib i j f)
    (valid : p.Valid (handler lib fuel depth) lib.cleanup i)
    (here : p.number = j) (pc : Loop.producer i j = some (d,fn)) :
    ∃ ev, ReadMethod lib p ev i j d fn f ∧
      p.after = HayateRustUllbcStore.replace ev.taken (.localSlot d) ev.answer.value := by
  obtain ⟨ev,event,decl,sent,placed,ret⟩ := Loop.produced pc valid here
  obtain ⟨answer,unchanged⟩ := ok _ _ _ _ _ sent
  refine ⟨_,⟨event,decl,sent,answer,ret⟩,?_⟩
  have visible := valid.called
  rw [event] at visible
  obtain ⟨_,call⟩ := visible.visible
  have update := call.changed
  rw [unchanged] at update
  have same : ev.taken = ev.written := Option.some.inj update
  rw [same,placed]

theorem port_pure (read : PortReader α) (f : PureFn) (i j : Nat)
    (mem : Heap) (q : Request) :
    atPort read (pureChoice (T := T) f i j mem q) = pureChoice f i j mem q := by
  unfold pureChoice
  split
  · cases f mem q.values <;> rfl
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
