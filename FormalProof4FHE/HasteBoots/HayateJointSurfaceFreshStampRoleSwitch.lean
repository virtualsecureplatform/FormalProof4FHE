module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampRoleRelay

@[expose] public section
/-! Locate the parameter loan outside the mutable transcript footprint in both key verifiers. -/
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

theorem StampOrigin.relay_fields (init : StampOrigin lib entry ids)
    (geom : ProfileWords entry.heap (.root (.allocation 0)) words)
    (seen : Reach lib pick entry (relayId solo) x mem xs ans y a) :
    RelayParameters (enter (relayId solo) mem xs) ids words := by
  obtain ⟨i,j,_,_,_,_,_,_,parent,batch,single,call⟩ :=
    parent_frame seen (by cases entry.api <;> cases solo <;> decide)
  cases solo with
  | true =>
    change (i == 5 && j == 290) = true at single
    simp only [Bool.and_eq_true,beq_iff_eq] at single
    obtain ⟨rfl,rfl⟩ := single
    exact init.storage.direct_params call (init.rotation_fields (v := .direct16) geom parent)
  | false =>
    change Parents.allowed i j 18 = true at batch
    simp only [Parents.allowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at batch
    obtain ⟨_,prior,sent⟩ := call
    rcases batch with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have input := init.rotation_fields (v := .batch) geom parent
      obtain ⟨_,earlier,walk⟩ := prior.segment (srcPC := 369) (pcs := Parents.batchTail)
        Parents.batch_closed.2 (by decide) rfl
      exact batch_params (pre := false) walk sent init.host.foreign
        (input.existing (Parents.batch_preserved init.host.foreign init.host.drops earlier))
    have input := init.rotation_fields (v := .general17) geom parent
    obtain ⟨_,earlier,walk⟩ := prior.segment (srcPC := 519) (pcs := Parents.nandTail)
      Parents.nand_closed.2 (by decide) rfl
    exact batch_params (pre := true) walk sent init.host.foreign
      (input.existing (Parents.nand_preserved init.host.foreign init.host.drops init.host.boxes earlier))

theorem StampOrigin.relay_parameters (init : StampOrigin lib entry ids)
    (seen : Reach lib pick entry (relayId solo) x mem xs ans y a) :
    RelayParameters (enter (relayId solo) mem xs) ids :=
  init.relay_fields (by intro w h; contradiction) seen

def SwitchParameters (mem : Heap) (ids : Fin 4 → Digest) (words : List ProfileWord := []) :=
  StageInput mem 411 ∧ ∃ ptr, SecureRef true ptr ∧ ParameterSet mem ptr 411 ids words

theorem RelayParameters.forward (relay : RelayParameters mem ids words)
    (call : Nested lib (relayId solo) 0 (keySite solo).path.method mem after) :
    SwitchParameters after ids words := by
  obtain ⟨ref,ptr,out,params⟩ := relay
  obtain ⟨here,before,sent⟩ := call
  obtain rfl := relay_starts before
  obtain ⟨mid,t,ys,ops,held,entered,args⟩ :=
    sent.unpack (keep := []) (by cases solo <;> rfl)
  have setup : mid (.localSlot 9) = .pointer (stageAddr 205) none := by
    refine ops.extract (lo := 4) (len := 1) ref (by cases solo <;> rfl) ?_
    intro m h
    rw [←overwrite h]
    cases solo <;> rfl
  have copy : ambient (keySite solo).path.method here after := ⟨t,ys,held,entered⟩
  exact ⟨(args 1 9 (by cases solo <;> rfl)).trans (congrArg (value push) setup),
    _,secure_twice out,params.enter copy⟩

theorem StampOrigin.switch_fields (init : StampOrigin lib entry ids)
    (geom : ProfileWords entry.heap (.root (.allocation 0)) words)
    (seen : Reach lib pick entry (keySite solo).path.method x mem xs ans y a) :
    SwitchParameters (enter (keySite solo).path.method mem xs) ids words := by
  obtain ⟨i,j,_,_,_,_,_,_,parent,batch,single,call⟩ :=
    parent_frame seen (by cases entry.api <;> cases solo <;> decide)
  have edge : i = relayId solo ∧ j = 0 := by
    cases solo with
    | false =>
      change (i == 18 && j == 0) = true at batch
      simpa [relayId] using batch
    | true =>
      change (i == 17 && j == 0) = true at single
      simpa [relayId] using single
  obtain ⟨rfl,rfl⟩ := edge
  exact (init.relay_fields geom parent).forward call

theorem StampOrigin.switch_parameters (init : StampOrigin lib entry ids)
    (seen : Reach lib pick entry (keySite solo).path.method x mem xs ans y a) :
    SwitchParameters (enter (keySite solo).path.method mem xs) ids :=
  init.switch_fields (by intro w h; contradiction) seen

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
