module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampRoleGuard

@[expose] public section
/-! Derive each switch header context vector from the profile allocation and the loop. -/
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
variable {ids : Fin 4 → Digest} {ord : List (Fin 4)} {solo pre : Bool}
    {m₀ : Heap} {startPC : Nat}

theorem SliceCall.result {m : Heap} (wire : SliceCall i j m ptr ord d)
    (front : Loop.Wiring.front i j m = some (xs,taken))
    (installed : StampMethods lib) (safe : Loop.Wiring.Prelude.ReadOnly lib)
    (frame : Frame lib fuel depth 46 x taken xs post ans y)
    (roles : RoleIds m ptr ids) :
    ans.value = okValue 300 (.vector ((ord.map ids).map stampCell)) := by
  obtain ⟨args,staged⟩ := wire
  obtain ⟨eq,eq'⟩ := Prod.mk.inj (Option.some.inj (front.symm.trans args.args_eq))
  subst xs
  subst taken
  exact StampMethods.array installed safe frame (roles.kept args.saved) staged rfl

theorem StampOrigin.single (init : StampOrigin lib entry ids)
    (std : PreludeMethods lib radix other) (installed : StampMethods lib) :
    ContextReturned lib pick entry .single (((stageOrder false).map ids).map stampCell) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ reach prior front frame _
  obtain ⟨_,_,_,_,_,_,parent,step⟩ := binder_parent reach
  obtain ⟨ref,ptr,params⟩ := init.storage.binder_parameters
    (init.switch_parameters (solo := true) parent) step
  have retained := binder_before_context std prior
  have live := params.kept retained
  exact (stage_final_call true ((retained.slot_eq (by decide)).trans ref) live.cell).result
    front installed std.safe frame live.roles

theorem StampOrigin.batched (init : StampOrigin lib entry ids)
    (key : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (installed : StampMethods lib) :
    ContextReturned lib pick entry .batched (((stageOrder false).map ids).map stampCell) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ reach prior front frame _
  have start := (key.frame (solo := false) reach nofun).1
  obtain ⟨ref,ptr,params⟩ := (init.switch_parameters (solo := false) reach).at_call
    (init.storage.batch_parameters start.transcript prior)
  exact (stage_final_call false ref params.cell).result front installed std.safe frame params.roles

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
