module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateCheckedBatchHeader

@[expose] public section
/-! Recover the two vectors and the scalar body after checking the single endpoint. -/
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
open HayateRustUllbcMirror (Mirror)
variable {row obj₀ : Datum} {contents views : List Datum}
variable {mode : ColumnMode} {ref₀ : Datum} {slot₀ : Nat}
open Parents (slice_received vec_received asSlices reborrow Slicing)
variable {sTy rTy mTy tTy : Nat}
variable {tab : Datum} {table₀ : Datum}
variable {dims : Dimensions} {u : TableResult}
variable {acc mask : List Datum} {body : Raw} {live : tab.present = some tab}
structure SingleData (g : HeaderData) (acc mask : List Datum) (body : Raw) : Prop where
  endpoint : g.ends true = .vector acc
  output : g.outMasks true = .vector mask
  scalar : g.outBodies true = linkCell body

theorem IncomingColumn.vector_data (src : IncomingColumn .vector mem d tgt) :
    ∃ rows, tgt = .vector rows := by
  have h : readVector mem (mem (.localSlot d)) = some tgt :=
    src.load _ (Loop.Wiring.Scratch.unchanged [] mem)
  obtain ⟨rs,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_,rfl⟩

theorem CipherColumns.single_data (cols : CipherColumns true mem fields₀) :
    ∃ acc mask body, SingleData fields₀ acc mask body := by
  obtain ⟨rs,a⟩ := IncomingColumn.vector_data cols.acc
  obtain ⟨ms,b⟩ := IncomingColumn.vector_data cols.masks
  obtain ⟨x,c⟩ := cols.bodies.typed
  have body : some (mem (.localSlot 6)) = some (fields₀.outBodies true) :=
    cols.bodies.load _ (Loop.Wiring.Scratch.unchanged [] mem)
  exact ⟨rs,ms,x,a,b,(Option.some.inj body).symm.trans c⟩

def EndpointCells (m : Heap) (acc mask : List Datum) (body : Raw) :=
  m (.localSlot 9) = .vector acc ∧ m (.localSlot 10) = .vector mask ∧
  m (.localSlot 11) = linkCell body

theorem SingleData.returned (data : SingleData fields₀ acc mask body)
    (tr : Transition lib 19 5 mem after)
    (slot : mem (.localSlot 14) = fields₀.flow true (.ok tab live)) :
    EndpointCells after acc mask body ∧ after (.localSlot 12) = tab := by
  rw [HeaderData.flow,data.endpoint,data.output,data.scalar] at slot
  refine ⟨⟨tr.observed ?_,tr.observed ?_,tr.observed ?_⟩,tr.observed ?_⟩
  all_goals
    intro x fuel depth
    rw [←overwrite slot]
    cases tab <;> first | contradiction | rfl

theorem CipherColumns.single_cells (cols : CipherColumns true origin fields₀)
    (data : SingleData fields₀ acc mask body)
    (seen : Before lib 19 23 origin mem)
    (endpoint : ReadOnlyAt lib 19 0 (checkedEndpoint dims true))
    (safe : Storage lib) :
    EndpointCells mem acc mask body ∧ Constructed dims true fields₀ (mem (.localSlot 12)) := by
  obtain ⟨m,prior,path⟩ := seen.segment (srcPC := 0) (pcs := [0,2,4,5,8,12,16,20])
    (output_unique _ (by decide)) (by decide) rfl
  have eq := (prior.walk (pcs := []) single_prior (by decide) rfl).finish
  subst m
  obtain ⟨_,first,path⟩ := path.uncons
  obtain ⟨_,second,path⟩ := path.uncons
  obtain ⟨_,third,path⟩ := path.uncons
  obtain ⟨_,fourth,path⟩ := path.uncons
  obtain ⟨u,made,reply⟩ := cols.single_reply first endpoint
  have tagged := checked_tag (solo := true) third (checked_branch (solo := true) second reply)
  obtain ⟨t,live,rfl⟩ := extracted_success (solo := true) fourth tagged
  obtain ⟨⟨a,b,c⟩,tab⟩ := data.returned fourth tagged
  have held := safe.walk (keep := [9,10,11,12]) rfl path (by decide +kernel)
  refine ⟨⟨(held.slot (by decide)).trans a,(held.slot (by decide)).trans b,
    (held.slot (by decide)).trans c⟩,?_⟩
  rw [(held.slot (d := 12) (by decide)).trans tab]
  exact ⟨live,made⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
