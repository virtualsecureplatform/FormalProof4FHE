module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampRoleFinal

@[expose] public section
/-! Follow the loan of the final-stage record into both switching handoff methods. -/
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
variable {words : List ProfileWord} {ids : Fin 4 → Digest} {ord : List (Fin 4)} {solo pre : Bool}
    {m₀ : Heap} {startPC : Nat}

def StageInput (mem : Heap) (n : Nat) := mem (.localSlot 2) = .pointer (stageAddr n) none

def RelayParameters (mem : Heap) (ids : Fin 4 → Digest) (words : List ProfileWord := []) :=
  StageInput mem 205 ∧ ∃ ptr, OuterAddr ptr ∧ ParameterSet mem (migrate push ptr) 205 ids words

theorem RotationParameters.existing (params : RotationParameters mem ids words)
    (held : Existing mem after) : RotationParameters after ids words := by
  obtain ⟨ref,p,cell⟩ := params
  exact ⟨held.parameters.trans ref,p,cell.existing held⟩

theorem ParameterSet.relay (params : ParameterSet mem ptr 102 ids words)
    (copy : ambient k mem after) (ref : StageInput after 205) :
    RelayParameters after ids words :=
  ⟨ref,ptr,params.roles.1,params.enter copy⟩

set_option maxHeartbeats 18000000 in
theorem Storage.direct_params (safe : Storage lib)
    (nested : Nested lib 5 290 17 origin after)
    (input₀ : RotationParameters origin ids words) : RelayParameters after ids words := by
  obtain ⟨mem,before,sent⟩ := nested
  obtain ⟨start,prior,path⟩ := before.segment (srcPC := 286) (pcs := [286])
    (transcript_unique _ rfl) (by decide) rfl
  have kept := safe.direct_prefix prior
  obtain ⟨ref,a,params⟩ := input₀
  obtain ⟨mid,body,exit⟩ := safe.transfer (keep := [4,428,430]) (by decide)
    path.single (by decide +kernel)
  have ready : mid (.localSlot 430) = .pointer (stageAddr 102) none := by
    refine body.extract (lo := 7) (len := 2) ((kept.slot_eq (by decide)).trans ref) rfl ?_
    intro m h
    rw [←overwrite h]
    rfl
  have early := body.kept (keep := [4]) (by decide +kernel)
  have current := ((params.kept kept).kept early).kept exit.kept
  obtain ⟨last,t,ys,ops,hold,out,args⟩ := sent.unpack (keep := []) rfl
  have saved := ops.kept (keep := [430]) (by decide +kernel)
  have paramRef := (saved.slot_eq (d := 430) (by decide)).trans
    ((exit.kept.slot_eq (by decide)).trans ready)
  exact current.relay (k := 17) ⟨t,ys,hold,out⟩
    ((args 1 430 rfl).trans (congrArg (value push) paramRef))

set_option maxHeartbeats 23000000 in
theorem batch_params (walk : Walk lib (relayMethod pre) (relayTail pre) mem m₀)
    (sent : Sends (relayMethod pre) (relayPc pre) 18 m₀ after)
    (safe : Foreign lib) (input₀ : RotationParameters mem ids words) :
    RelayParameters after ids words := by
  obtain ⟨ref,a,params⟩ := input₀
  have held := walk_kept (keep := [4]) walk safe (by cases pre <;> decide +kernel)
  unfold relayTail at walk
  obtain ⟨_,first,part⟩ := walk.split
  obtain ⟨_,view,rest⟩ := part.uncons
  have heldParam := walk_kept (keep := [1]) first safe (by cases pre <;> decide +kernel)
  obtain ⟨mid,body,exit⟩ := Parents.transfer (keep := [relaySlots pre,relaySlots pre + 2]) view safe
    (by cases pre <;> decide +kernel)
  have stage : mid (.localSlot (relaySlots pre + 2)) = .pointer (stageAddr 102) none := by
    apply body.extract (lo := 10) (len := 2) ((heldParam.slot_eq (by decide)).trans ref)
      (by cases pre <;> rfl)
    intro m h
    rw [←overwrite h]
    cases pre <;> rfl
  have saved := exit.trans (walk_kept rest safe (by cases pre <;> decide +kernel))
  have result := (saved.slot_eq (List.mem_cons_of_mem _ List.mem_cons_self)).trans stage
  obtain ⟨_,t,ys,ops,hold,out,args⟩ := sent.unpack (keep := []) (by cases pre <;> rfl)
  have last := ops.kept (keep := [relaySlots pre + 2]) (by cases pre <;> decide +kernel)
  exact (params.kept held).relay (k := 18) ⟨t,ys,hold,out⟩
    ((args 1 (relaySlots pre + 2) (by cases pre <;> rfl)).trans
      (congrArg (value push) ((last.slot_eq List.mem_cons_self).trans result)))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
