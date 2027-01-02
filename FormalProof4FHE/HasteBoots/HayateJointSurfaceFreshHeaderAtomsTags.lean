module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderAtomsRead

@[expose] public section
/-! Recover the fixed protocol and degree tags from successful header serialization. -/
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

theorem IssuedFields.direct_tags (ok : IssuedFields .direct bucket taken) :
    derefHeader taken (bucket (.global 7)) = some (.bits 16) ∧
    derefHeader taken (bucket (.global 5)) = some (.bits 6) := by
  obtain ⟨vals,_,loaded,done⟩ := ok
  rw [wireFields] at done
  unfold wireDirect at done
  split at done <;> try contradiction
  constructor
  · exact mapped_cell (i := 0) loaded rfl
  exact mapped_cell (i := 1) loaded rfl

theorem IssuedFields.fused_tags (ok : IssuedFields .fused bucket taken) :
    derefHeader taken (bucket (.global 7)) = some (.bits 16) ∧
    derefHeader taken (bucket (.global 5)) = some (.bits 6) := by
  obtain ⟨vals,_,loaded,done⟩ := ok
  rw [wireFields] at done
  unfold wireFused at done
  split at done <;> try contradiction
  constructor
  · exact mapped_cell (i := 0) loaded rfl
  exact mapped_cell (i := 2) loaded rfl

theorem IssuedFields.prefixed_tags (ok : IssuedFields .prefixed bucket taken) :
    derefHeader taken (bucket (.global 41)) = some (.bits 17) ∧
    derefHeader taken (bucket (.localSlot 177)) = some (.bits 6) := by
  obtain ⟨vals,_,loaded,done⟩ := ok
  rw [wireFields] at done
  unfold wirePrefixed at done
  split at done <;> try contradiction
  constructor
  · exact mapped_cell (i := 0) loaded rfl
  exact mapped_cell (i := 2) loaded rfl

theorem IssuedFields.single_tags (ok : IssuedFields .single bucket taken) :
    derefHeader taken (bucket (.global 5)) = some (.bits 6) := by
  obtain ⟨vals,_,loaded,done⟩ := ok
  rw [wireFields] at done
  unfold wireSingle at done
  split at done <;> try contradiction
  exact mapped_cell (i := 1) loaded rfl

theorem IssuedFields.batched_tags (ok : IssuedFields .batched bucket taken) :
    derefHeader taken (bucket (.global 5)) = some (.bits 6) := by
  obtain ⟨vals,_,loaded,done⟩ := ok
  rw [wireFields] at done
  unfold wireBatched at done
  split at done <;> try contradiction
  exact mapped_cell (i := 2) loaded rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
