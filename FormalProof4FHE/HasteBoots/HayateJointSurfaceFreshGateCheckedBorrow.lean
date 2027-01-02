module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateCheckedSingle

@[expose] public section
/-! Read the exact Vec::deref results and reborrow the direct switch slices. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare resolve)
open HayateRustUllbcMove (takeAll)
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcEffects (base destination follow store_away Path Change effects)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace root_eq)
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 44000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Before mutableAt)
open Loop.Wiring (Kept)
open Loop.Wiring.Prelude (Transition Walk)
open Loop.Wiring.Scratch (locals_kept args_kept allowed writable operation write_kept)
open Loop (overwrite)
variable {S : Type} {i j k l d n fuel depth idx : Nat} {lib : Imports S}
    {x y : S} {mem post after mid src dst current taken : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {bb : BasicBlock} {req : Request}
    {keep : List Nat} {code : End} {loans : List Path} {cs : List Change} {inv : Invocation}
    {loc : Root} {ptr : Addr} {r : Datum}
variable {pc : Option Nat} {event : Option Receipt} {written : Heap} {hold : List Nat}
open Parents (apart readPart)
open Loop (Incoming uniqueFrom)
variable {wkr : Nat} {val : Datum} {off len transcript : Nat}
    {tail : List Datum} {pcs : List Nat} {origin : Heap}
variable {srcPC target : Nat}
open HayateRustUllbc renaming Operand → RustOperand, Step → RustStep
open HayateRustUllbcBranchReads (present)
open Parents (localPointer)
open HayateRustCalls (Call)
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
variable {α : Type} {ops : List RustOperand} {rs : List Root} {reg : Nat} {site₀ : HeaderSite}
    {bucket : Heap} {pick : Decode α S} {entry : Input α S} {a : Call α}
    {packet : Datum} {api : Surface} {b : Bool} {fields₀ : HeaderData}
open Parents (Main Front)
open HayateRustUllbcEffects (base)
open Loop.Wiring (Outer)
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open WhirProofBytes (Index Vec)
variable {radix : Radix} {other : Other} {data : Bool → Vec (Vec Index)} {ℓ : Nat}
    {h : HeaderSite} {v : Entry} {rs₀ : List Datum} {tgt : Datum}
open Parents (Nested Sends ambient)
open HayateRustUllbcRelocate (map_eq)
open HayateRustMir (SiteRef)
open HayateRustSource (sourceBody count)
open Erasure (State)
variable {T : Type} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}
open Loop.Wiring.Prelude (okValue)
open HayateRustUllbcEval (tagOrBits)
open NativeRootMessage (Digest)
variable {m₁ m₂ m₃ m₄ m₅ : Heap} {err : Datum} {vals : List Datum}
open Loop.Wiring (Wired)
open Loop.Wiring.Scratch (plainStep resultMem)
open Loop (quiet_frame producer)
open HayateRustUllbcStore (away)
open Loop.StdLib (iterator)
variable {addr p₀ : Addr} {start stop : S} {ps₀ : List (Passage S)}
    {fn : Nat} {w : Datum} {ts : List Digest} {c : Digest}
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterAddr
variable {f : PureFn}
open Parents (outer_push Existing Foreign walk_kept retain)
variable {solo pre : Bool} {m₀ : Heap} {startPC : Nat} {cells rows : List Datum}
    {p₁ p₂ p₃ : Addr} {ad : StatementAdapters}
open HayateRustSchedule (branch)
open HayateLocations (Version)
open HayateStatementWords (Gate)
open WhirMultiProof (Raw)
variable {ver : Version} {gs : List (Gate ver)} {a₁ a₂ b₁ b₂ : Datum}
    {os bs : List Datum} {key₀ : HeaderData}
open HayateRustUllbcMirror (Mirror)
variable {row obj₀ : Datum} {contents views : List Datum}
variable {mode : ColumnMode} {ref₀ : Datum} {slot₀ : Nat}
open Parents (slice_received vec_received asSlices reborrow Slicing)
variable {sTy rTy mTy tTy : Nat}
variable {tab : Datum} {table₀ : Datum}
variable {dims : Dimensions} {u : TableResult}
variable {acc mask : List Datum} {body : Raw} {live : tab.present = some tab}
structure DirectMethods (lib : Imports S) (dims : Dimensions) : Prop where
  normalize : ReadOnlyAt lib 19 0 (checkedEndpoint dims true)
  endpoint : ReadOnlyAt lib 19 23 derefVec
  mask : ReadOnlyAt lib 19 26 derefVec

theorem deref_output (tr : Transition lib i j mem after) (reader : ReadOnlyAt lib i j derefVec)
    (slot : mem (.localSlot d) = .vector rows)
    (pc : producer i j = some (idx,73)) (arg : carries i j 0 target = true)
    (separate : apart i j off 2 2 target = true)
    (ref : ∀ m, readPart i j off 2 target m = some (localPointer d))
    (quiet : keeps [d] i j = true) :
    after (.localSlot idx) = vectorRef d rows := by
  obtain ⟨m,ev,obs⟩ := pure_step tr reader pc
  have actual := obs.ops.set separate ref
  obtain ⟨rs,load,got⟩ := deref_local obs.answer
    ((obs.moved 0 target arg).trans (congrArg some actual))
  have stored := ((obs.saved [d] quiet).slot_eq List.mem_cons_self).trans slot
  cases Datum.vector.inj (load.symm.trans stored)
  exact obs.stored.trans got

def SingleRefs (m : Heap) (acc mask : List Datum) (body : Raw) :=
  EndpointCells m acc mask body ∧
  m (.localSlot 37) = vectorRef 9 acc ∧
  m (.localSlot 41) = vectorRef 10 mask ∧
  m (.localSlot 45) = linkCell body

theorem EndpointCells.refs (data : EndpointCells mem acc mask body)
    (service : DirectMethods lib dims) (safe : Storage lib)
    (path : Walk lib 19 [23,26,28] mem after) :
    SingleRefs after acc mask body := by
  obtain ⟨_,first,rest⟩ := path.uncons
  obtain ⟨_,second,last⟩ := rest.uncons
  have third := last.single
  have av := deref_output (idx := 38) (target := 39) (off := 13)
    first service.endpoint data.1 rfl rfl rfl (fun _ => rfl) rfl
  have one := safe.step (keep := [9,10,11]) rfl first (by decide +kernel)
  have two := safe.step (keep := [9,10,11]) rfl second (by decide +kernel)
  have bv := deref_output (idx := 42) (target := 43) (off := 6)
    second service.mask ((one.slot (by decide)).trans data.2.1)
    rfl rfl rfl (fun _ => rfl) rfl
  have three := safe.step (keep := [9,10,11,37]) rfl third (by decide +kernel)
  obtain ⟨_,ops,exit⟩ := safe.transfer (keep := [37]) rfl second (by decide +kernel)
  unfold vectorRef at av bv
  have x := ops.slice (lo := 0) (dst := 37) (a := 18533) (b := 1371) (c := 533)
    (e := 19992) av rfl rfl
  obtain ⟨mid,ops',exit'⟩ := safe.transfer (keep := [41,45]) rfl third (by decide +kernel)
  have y := ops'.slice (lo := 0) (dst := 41) (a := 18534) (b := 1371) (c := 533)
    (e := 18454) bv rfl rfl
  have pair := one.trans two
  have z := (pair.slot (by decide)).trans data.2.2
  have lastBody : mid (.localSlot 45) = linkCell body := by
    refine ops'.extract (dst := 45) (lo := 3) (len := 1) z rfl ?_
    intro m h
    rw [←overwrite h]
    rfl
  have held := pair.trans (three.thin (by simp))
  exact ⟨⟨(held.slot (by decide)).trans data.1,(held.slot (by decide)).trans data.2.1,
    (held.slot (by decide)).trans data.2.2⟩,
    (three.slot (by decide)).trans ((exit.slot (by decide)).trans x),
    (exit'.slot (by decide)).trans y,(exit'.slot (by decide)).trans lastBody⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
