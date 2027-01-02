module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateOutputGuards
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateOutputEdges

@[expose] public section
/-! The statement vectors reach the Rust output calls, including paths through prefix boxes. -/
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
theorem PreparedGates.source (prepared : PreparedGates lib entry v rows) (safe : Foreign lib) :
    SourceGates lib pick entry v rows := by
  obtain ⟨cells,fixed,own,loaded⟩ := prepared
  intro x m xs ans y a reach
  obtain ⟨_,_,_,_,_,_,prev,call⟩ := next_rotation reach
  exact ((loaded _ (GateOrigin.reach prev)).rotation safe fixed call).ready own

theorem ReadyGates.fused_outputs (ready : ReadyGates .batch origin rows)
    (safe : Storage lib) (host : Parents.Host lib) (service : GatherMethods lib)
    (seen : Before lib 6 286 origin mem) :
    mem (.localSlot 142) = .vector rows := by
  apply frame_interval (P := fun m => m (.localSlot 142) = .vector rows)
    seen fusedInput_checked.1 (by decide) rfl
  · exact fun _ _ prior tr => ready.gather safe host.foreign service prior tr
  intro j m m' member prior tr keep
  have checked := List.all_eq_true.mp fusedInput_checked.2 j member
  have held := guarded_parent (keep := [142]) host.foreign safe.clean tr
    ScheduleSite.fused.columnLoans checked
    (batch_free_loans (by decide) (by decide) host.foreign prior)
  exact (held.slot_eq List.mem_cons_self).trans keep

theorem ReadyGates.prefixed_outputs (ready : ReadyGates .general17 origin rows)
    (safe : Storage lib) (host : Parents.Host lib) (service : GatherMethods lib)
    (seen : Before lib 7 364 origin mem) :
    mem (.localSlot 148) = .vector rows := by
  apply frame_interval (P := fun m => m (.localSlot 148) = .vector rows)
    seen prefixInput_checked.1 (by decide) rfl
  · exact fun _ _ prior tr => ready.gather safe host.foreign service prior tr
  intro j m m' member prior tr keep
  have checked := List.all_eq_true.mp prefixInput_checked.2 j member
  rcases Bool.or_eq_true_iff.mp checked with box | free
  · exact (boxes_keep (slot := 148) (by unfold clearBoxes;decide +kernel)
      host.boxes host.foreign (by simpa using box) prior tr).trans keep
  have held := guarded_parent (keep := [148]) host.foreign safe.clean tr
    ScheduleSite.prefixed.columnLoans free (prefix_free_loans (by decide) host.foreign prior)
  exact (held.slot_eq List.mem_cons_self).trans keep

theorem ReadyGates.direct_output (ready : ReadyGates .direct16 origin rows)
    (safe : Storage lib) (host : Foreign lib) (service : GatherMethods lib)
    (seen : Before lib 5 76 origin mem) :
    mem (.localSlot 82) = rows.headD .vacant := by
  obtain ⟨_,prior,walk⟩ := seen.segment (srcPC := 75) (pcs := [75])
    (header_unique _ (by decide)) (by decide) rfl
  exact ready.gather safe host service prior walk.single

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
