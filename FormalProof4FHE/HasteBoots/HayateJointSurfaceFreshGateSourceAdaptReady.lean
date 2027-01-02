module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateSourceAdaptResolve

@[expose] public section
/-! Establish the complete prefixed gate argument for either v17 entry point. -/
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
open HayateRustUllbcMirror (Mirror)
open Parents (atCell)
variable {row obj₀ : Datum} {contents : List Datum}
variable {wire : Bool} {response : Conversion} {outputs : List Datum}
    {program : Datum} {vals₀ : List Datum}
theorem PreparedGates.nand (adapts : Adapts lib ad) (safe : Foreign lib)
    (kind : entry.api = .nand17)
    (initial : GateValuesAt entry.heap (Port.pointer 2 (Port.length entry.api entry.gates))
      cells .batch)
    (convert : NandResponse ad entry.gates cells rows)
    (same : GatesFixed cells) (fixed : GatesFixed rows) :
    PreparedGates lib entry .general17 rows := by
  refine ⟨rows,fixed,rfl,?_⟩
  intro m start
  obtain ⟨prev,call,which⟩ := start.2.2.2 rfl
  rcases which with ⟨_,rfl⟩ | ⟨bad,_⟩
  · exact converted_argument adapts safe (entered_gates initial same (by rw [kind]; rfl))
      convert fixed call
  cases kind.symm.trans bad

theorem PreparedGates.wired (adapts : Adapts lib ad) (safe : Foreign lib)
    (reader : Provides lib 2 0 derefVec) (kind : entry.api = .wired17)
    (initial : ProgramFrame (Port.entered entry.api entry.gates entry.heap) program outputs)
    (resolve : ProgramResponse ad entry.gates program outputs cells)
    (convert : NandResponse ad entry.gates cells rows)
    (same : GatesFixed cells) (fixed : GatesFixed rows) :
    PreparedGates lib entry .general17 rows := by
  refine ⟨rows,fixed,rfl,?_⟩
  intro m start
  obtain ⟨prev,call,which⟩ := start.2.2.2 rfl
  rcases which with ⟨bad,_⟩ | ⟨_,prior⟩
  · cases kind.symm.trans bad
  exact converted_argument adapts safe
    (resolved_argument adapts safe reader initial resolve same prior) convert fixed call

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
