module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRootBranches

@[expose] public section
/-! A payload handler may change a diagnostic but cannot turn a failed root check into a vector. -/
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
open HayateRustUllbc (Invocation)
open HayateRustUllbcStore (replace root_eq)
open HayateRustUllbcCall (resolve)
open HayateRustUllbcExit (leave)
variable {src dst d fn : Nat} {inv : Invocation} {child : Child S} {current written : Heap}

def mapSignature (i j : Nat) (inv : Invocation) : Option (Nat × Nat × Nat × Nat) :=
  match inv.dest,inv.func,inv.args.head?.bind HayateRustUllbc.Operand.direct with
  | .slot target _,.direct fn _,some source =>
    match implementation i j (.direct fn),Results.lookup inv.func with
    | none,some (_, .mapErr fromTag ty) => some (source,target,fromTag,ty)
    | _,_ => none
  | _,_,_ => none

def mapsError (i j : Nat) : Option (Nat × Nat × Nat × Nat) := do
  let b ← source i j
  let .call inv .. := b.exit | none
  mapSignature i j inv

variable {fromTag : Nat} {reason : Datum}

theorem mapped_error {f : HayateRustUllbcResult.Payload} {id : Nat}
    (ran : Results.evaluate f id (.mapErr fromTag ty) mem (.data fromTag (some 1) [reason] :: xs)
      = some output) :
    ∃ e, e.present = some e ∧ output = .data ty (some 1) [e] := by
  rw [Results.evaluate,Results.unpack] at ran
  split at ran <;> try contradiction
  cases live : reason.present with
  | none => rw [live] at ran; contradiction
  | some v =>
    rw [live] at ran
    cases xs with
    | nil => contradiction
    | cons closure rest =>
      cases rest
      case cons => contradiction
      change ((f id mem (some closure) v).bind Datum.present).bind
        (fun e => some (Datum.data ty (some 1) [e])) = some output at ran
      obtain ⟨e,got,eq⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨v,_,found⟩ := Option.bind_eq_some_iff.mp got
      exact ⟨e,by cases v <;> cases found <;> rfl,(Option.some.inj eq).symm⟩

theorem map_call (sig : mapSignature i j inv = some (src,dst,fromTag,ty))
    (read : mem (.localSlot src) = .data fromTag (some 1) [reason])
    (ok : InvocationAt (MachineCode.dispatch lib child) i j x mem inv req current ans written after y) :
    ∃ e, e.present = some e ∧ after (.localSlot dst) = .data ty (some 1) [e] := by
  obtain ⟨arg,_,_,resolved,_⟩ := HayateRustUllbcCall.prepared ok.prepared
  unfold mapSignature at sig
  split at sig
  · rename_i target slotTy id name source dest func head
    rw [func,resolve] at resolved
    have eq := (Prod.mk.inj (Option.some.inj resolved)).1.symm
    split at sig
    · rename_i ident inputTag result other lookup
      cases Option.some.inj sig
      have invoked := ok.called
      rw [MachineCode.dispatch,eq,other,arg,lookup] at invoked
      obtain ⟨out,ran,done⟩ := Option.map_eq_some_iff.mp invoked
      obtain ⟨input,rest,_,values,_,_⟩ := Results.result_tag ran
      have same := Results.receiver_value head ok.prepared func values
      rw [values,←same,read] at ran
      obtain ⟨e,present,err⟩ := mapped_error ran
      have placed := ok.placed
      rw [dest] at placed
      have store : replace written (.localSlot dst) ans.value = after := Option.some.inj placed
      rw [←store,root_eq,←(Prod.mk.inj done).1]
      exact ⟨e,present,err⟩
    contradiction
  contradiction

theorem map_failure_step (tr : Transition lib i j mem after)
    (sig : mapsError i j = some (src,dst,fromTag,ty))
    (read : ((source i j).bind fun b => localSteps b.body mem).map
      (fun m => m (.localSlot src)) = some (.data fromTag (some 1) [reason])) :
    ∃ e, e.present = some e ∧ after (.localSlot dst) = .data ty (some 1) [e] := by
  obtain ⟨p,fuel,depth,valid,rfl,rfl,rfl⟩ := tr
  simp only [mapsError,valid.hit,Option.bind_eq_bind,Option.bind_some] at sig
  rw [valid.hit,Option.bind_some,valid.localRun,Option.map_some,Option.some.injEq] at read
  cases ev : p.event with
  | none =>
    have empty := valid.called
    rw [ev] at empty
    have no := empty.absent.1
    cases e : p.raw.exit <;> rw [e] at no sig <;> contradiction
  | some r =>
    have visible := valid.called
    rw [ev] at visible
    obtain ⟨⟨_,_,pos⟩,ok⟩ := visible.visible
    rw [pos] at sig
    have result := map_call sig read ok
    have leaveEq := valid.leaves
    rw [pos,leave] at leaveEq
    rw [←(Prod.mk.inj (Option.some.inj leaveEq)).2]
    exact result

theorem map_error_step (tr : Transition lib i j mem after)
    (sig : mapsError i j = some (src,dst,fromTag,ty))
    (read : ((source i j).bind fun b => localSteps b.body mem).map
      (fun m => m (.localSlot src)) = some (.data fromTag (some 1) [.tuple []])) :
    ∃ e, e.present = some e ∧ after (.localSlot dst) = .data ty (some 1) [e] :=
  map_failure_step tr sig read

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
