module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderCountIssued

@[expose] public section
/-! Identify every successful serializer input with the checked move aggregate. -/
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
open Wire (Bytes)
variable {bs : Bytes} {ds vals : List Datum}

theorem mapped_cell {read : Datum → Option Datum} (mapped : ds.mapM read = some vals)
    (found : ds[i]? = some val) : read val = vals[i]? := by
  induction ds generalizing i vals with
  | nil => simp at found
  | cons hd tl ih =>
    rw [List.mapM_cons,Option.bind_eq_bind] at mapped
    obtain ⟨u,one,next⟩ := Option.bind_eq_some_iff.mp mapped
    obtain ⟨us,rest,last⟩ := Option.bind_eq_some_iff.mp next
    change some (u :: us) = some vals at last
    cases last
    cases i
    · cases found
      exact one
    case succ idx => exact ih (i := idx) (vals := us) rest found

theorem AtHeader.loaded (reached : AtHeader h mem bucket taken xs) :
    headerFields taken xs = (h.layout.map bucket).mapM (derefHeader taken) := by
  obtain ⟨u,v,rfl⟩ := reached.argument
  have ptr : borrowOne taken (localPointer h.localTuple) = some (.tuple (h.layout.map bucket)) := by
    change (taken (.localSlot h.localTuple)).present = _
    rw [reached.tuple]
    rfl
  rw [headerFields,ptr,Option.bind_eq_bind,Option.bind_some]

def IssuedFields (h : HeaderSite) (bucket taken : Heap) :=
  ∃ vals bs, (h.layout.map bucket).mapM (derefHeader taken) = some vals ∧
    wireFields h vals = some bs

theorem AtHeader.issued_fields (reached : AtHeader h mem bucket taken xs)
    (written : tupleWriter h taken xs = some bs) :
    IssuedFields h bucket taken := by
  rw [tupleWriter,reached.loaded] at written
  obtain ⟨vals,loaded,issued⟩ := Option.bind_eq_some_iff.mp written
  exact ⟨vals,bs,loaded,issued⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
