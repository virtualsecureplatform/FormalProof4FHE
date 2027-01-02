module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderAtomsTuple

@[expose] public section
/-! Assemble both header reads from the reached call, proof allocation and public setup. -/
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

theorem HeaderCells.from_inputs (cells : HeaderCells machine point input b taken xs)
    (methods₀ : HeaderMethods machine tupleWriter)
    (info : RowInputs machine input packet data k radix other)
    (base : SetupStart input fields₀.key)
    (values : HeaderPacket input.api packet fields₀)
    (nums : RotationNumbers machine point input k)
    (small : k ≤ 1024) (count : fields₀.count = k)
    (ready : HeaderInputs machine point input (headerSite b input.api.kind) fields₀) :
    headerFields taken xs = some (fields₀.fields (headerSite b input.api.kind)) := by
  let h := headerSite b input.api.kind
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,ev,visit,seen,hit,sent,_,rfl,rfl⟩ := cells
  obtain ⟨bucket,atCall⟩ := visible_tuple h (seen.valid visit.2.2.2) seen.pc hit
  have reached : ReachedTuple machine point input h p.mem bucket ev.taken :=
    ⟨_,_,_,_,_,_,visit.1,seen.prefix_run visit.2.2.2,atCall.prefixRun,atCall.intact⟩
  obtain ⟨_,written,_⟩ := methods₀ h _ _ _ _ _ sent
  obtain ⟨ctx,norm⟩ := ready _ _ _ reached
  apply atCall.read
  refine (atCall.issued_fields written).tuple
    (info.entry.header_key info.prelude base reached) ?_ (info.header_packet values reached)
    ctx norm
  rw [count]
  exact info.entry.header_count info.prelude info.digits nums small reached

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
