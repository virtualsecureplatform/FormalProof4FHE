module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampRoleSwitch

@[expose] public section
/-! Preserve the switch parameter reference across the single-key binder and its size checks. -/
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

theorem ParameterSet.stage_kept (params : ParameterSet mem ptr 411 ids words)
    (secure : SecureRef true ptr) (held : Shielded true keep mem after) :
    ParameterSet after ptr 411 ids words :=
  ⟨params.roles.secure secure held,(held (.allocation 411) rfl).trans params.cell,
    params.geometry.secure secure held,params.location⟩

def BinderParameters (mem : Heap) (ids : Fin 4 → Digest) :=
  StageInput mem 823 ∧ ∃ ptr, ParameterSet mem ptr 823 ids

set_option maxHeartbeats 16000000 in
theorem Storage.binder_parameters (safe : Storage lib)
    (params : SwitchParameters origin ids) (step : Nested lib 19 30 58 origin after) :
    BinderParameters after ids := by
  obtain ⟨mem,prior,sent⟩ := step
  obtain ⟨_,early,rest⟩ := (prior.walk
    (pcs := [0,2,4,5,8,12,16,20] ++ [23,26,28]) to_binder.1 (by decide) rfl).split
  obtain ⟨_,first,last⟩ := rest.uncons
  have keep := safe.walk (keep := [2]) (by decide) early (by decide +kernel)
  obtain ⟨mid,ops,held⟩ := safe.transfer (keep := [35]) (by decide) first (by decide +kernel)
  have active := held.trans (safe.walk (keep := [35]) (by decide) last (by decide +kernel))
  obtain ⟨ref,a,secure,data⟩ := params
  have loaded : mid (.localSlot 35) = .pointer (stageAddr 411) none := by
    refine ops.extract (lo := 6) (len := 1) ((keep.slot (by decide)).trans ref) rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  have pre := ops.kept (keep := []) (by decide +kernel)
  have live := ((data.stage_kept secure keep).kept pre).stage_kept secure active
  obtain ⟨lastMem,t,ys,body,held,out,args⟩ := sent.unpack (keep := []) rfl
  have saved := body.kept (keep := [35]) (by decide +kernel)
  have ptr := (saved.slot_eq (by decide)).trans ((active.slot (by decide)).trans loaded)
  have copy : ambient 58 mem after := ⟨t,ys,held,out⟩
  exact ⟨(args 1 35 rfl).trans (congrArg (value push) ptr),_,live.enter copy⟩

theorem binder_before_context (std : PreludeMethods lib radix other)
    (prior : Before lib 58 24 origin mem) : SavedSlots [2] origin mem :=
  (prior.walk (pcs := [0,2,4,5,8,12,14,15,17,21])
    binder_kept.1 (by decide) rfl).kept std.safe (by decide +kernel)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
