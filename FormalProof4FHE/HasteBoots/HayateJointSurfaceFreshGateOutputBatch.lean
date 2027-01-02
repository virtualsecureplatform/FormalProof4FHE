module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateOutputDirect

@[expose] public section
/-! The output vectors survive both verification subroutines before key switching. -/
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
theorem OutputsAt.through (stored : OutputsAt pre mem fields₀)
    (held : SavedSlots [outputSlot pre,outputSlot pre + 1] mem after) :
    OutputsAt pre after fields₀ :=
  ⟨(held.slot_eq List.mem_cons_self).trans stored.1,
    (held.slot_eq (List.mem_cons_of_mem _ List.mem_cons_self)).trans stored.2⟩

theorem ReadyGates.batch_cipher (ready : ReadyGates (splitEntry pre) origin fields₀.statements)
    (data : ProjectedRows (splitEntry pre) fields₀)
    (safe : Storage lib) (host : Parents.Host lib) (service : GatherMethods lib) (split : Splitting lib)
    (seen : Before lib (relayMethod pre) (outputStart pre) origin mem) :
    OutputsAt pre mem fields₀ := by
  have start : ∀ m m', Before lib (relayMethod pre) (splitAtPC pre) origin m →
      Transition lib (relayMethod pre) (splitAtPC pre) m m' → OutputsAt pre m' fields₀ :=
    fun _ _ prior tr => (ready.outputs data safe host service split prior).split host.foreign tr
  cases pre with
  | false =>
    apply frame_interval (P := fun m => OutputsAt false m fields₀) seen fusedOutput_checked.1
      (by decide) rfl start
    intro j _ _ member prior tr held
    have checked := List.all_eq_true.mp fusedOutput_checked.2 j member
    exact held.through (guarded_parent host.foreign safe.clean tr [346,397] checked
      (fused_output_loan host.foreign prior))
  | true =>
    apply frame_interval (P := fun m => OutputsAt true m fields₀) seen prefixOutput_checked.1
      (by decide) rfl start
    intro j _ _ member prior tr held
    have checked := List.all_eq_true.mp prefixOutput_checked.2 j member
    exact held.through (guarded_parent host.foreign safe.clean tr [472,546] checked
      (prefix_output_loan host.foreign prior))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
