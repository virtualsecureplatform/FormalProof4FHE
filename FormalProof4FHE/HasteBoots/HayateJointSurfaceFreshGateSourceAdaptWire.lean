module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateSourceAdaptMapped

@[expose] public section
/-! Find the public program and all submitted wire outputs in the exact resolver arguments. -/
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
def wireProofOutputs (ptr : Addr) := ptr.field (.adt 15 none) 0

structure ProgramCells (mem : Heap) (program : Datum) (outputs : List Datum) : Prop where
  circuit : (atCell 11).load mem = some program
  results : (wireProofOutputs (atCell 15)).load mem = some (.vector outputs)

structure ProgramFrame (mem : Heap) (program : Datum) (outputs : List Datum) : Prop
    extends ProgramCells mem program outputs where
  user : mem (.localSlot 3) = .pointer (atCell 11) none
  proof : mem (.localSlot 4) = .pointer (atCell 15) none

theorem ProgramCells.kept (stored : ProgramCells mem program outputs)
    (live : SavedSlots keep mem after) : ProgramCells after program outputs :=
  ⟨(live.load (a₀ := atCell 11) (fun _ => nofun)).trans stored.circuit,
    (live.load (a₀ := wireProofOutputs (atCell 15)) (fun _ => nofun)).trans stored.results⟩

theorem ProgramCells.output_slice (stored : ProgramCells mem program outputs) :
    ((wireProofOutputs (atCell 15)).slice outputs.length).load mem = some (.array outputs) := by
  rw [Addr.load,stored.results]
  simp only [Option.bind_eq_bind,Option.bind_some,
    Datum.elements,le_refl,ite_true,List.take_length]

theorem ProgramFrame.first (stored : ProgramFrame mem program outputs)
    (safe : Foreign lib) (reader : Provides lib 2 0 derefVec)
    (step : Transition lib 2 0 mem after) :
    after (.localSlot 9) = .pointer (atCell 11) none ∧
      after (.localSlot 11) = .pointer (wireProofOutputs (atCell 15)) (some outputs.length) := by
  obtain ⟨m,body,saved⟩ := Parents.transfer (keep := [9]) step safe rfl
  have ref : m (.localSlot 9) = .pointer (atCell 11) none := by
    refine body.extract (lo := 11) (len := 1) stored.user rfl ?_
    intro h live
    rw [←overwrite live]
    rfl
  refine ⟨(saved.slot_eq (by decide)).trans ref,?_⟩
  obtain ⟨mid,t,args,ops,held,values,out⟩ := reader.arguments (d := 11) (fn := 30)
    (keep := []) step rfl rfl
  have arg₀ : mid (.localSlot 12) = .pointer (wireProofOutputs (atCell 15)) none := by
    refine ops.extract (lo := 16) (len := 2) stored.proof rfl ?_
    intro h live
    rw [←overwrite live]
    rfl
  obtain ⟨rows,hit,eq⟩ := vector_argument out ((values 0 12 rfl).trans (congrArg some arg₀))
  cases Datum.vector.inj (Option.some.inj (hit.symm.trans (stored.toProgramCells.kept held).results))
  exact eq

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
