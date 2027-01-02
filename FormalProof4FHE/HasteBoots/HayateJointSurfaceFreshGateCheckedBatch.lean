module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateCheckedResult

@[expose] public section
/-! Normalize the actual arrays and borrow the first three fields of the batched endpoint tuple. -/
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
def storedBatch (g : HeaderData) (t : Datum) :=
  Datum.tuple [.vector g.endpoints,.vector g.masks,.vector g.bodies,t]

def BatchValues (m : Heap) (g : HeaderData) :=
  ∃ t, m (.localSlot 76) = storedBatch g t

theorem checked_batch (cols : CipherColumns false origin fields₀)
    (std : PreludeMethods lib radix other) (check : ChecksBatch other dims)
    (before : Before lib 20 84 origin mem) :
    ∃ t, Constructed dims false fields₀ t ∧ mem (.localSlot 76) = storedBatch fields₀ t := by
  obtain ⟨_,prior,path⟩ := before.segment (srcPC := 73) (pcs := [73,77,80,82])
    (output_unique _ (by decide)) (by decide) rfl
  obtain ⟨_,run,rest⟩ := path.uncons
  obtain ⟨_,branch,next⟩ := rest.uncons
  obtain ⟨_,tag,tail₀⟩ := next.uncons
  obtain ⟨u,made,reply⟩ := (cols.batch_received std prior).batch_reply std check run
  have value := checked_tag (solo := false) tag (checked_branch (solo := false) branch reply)
  obtain ⟨t,live,rfl⟩ := extracted_success (solo := false) tail₀.single value
  refine ⟨t,⟨live,made⟩,tail₀.single.observed ?_⟩
  intro x fuel depth
  rw [←overwrite value]
  rfl

def batchReference (i : Nat) :=
  Datum.pointer (.field (.root (.localSlot 76)) (.tuple 4) i) none

def BatchRefs (m : Heap) (g : HeaderData) :=
  BatchValues m g ∧
  m (.localSlot 88) = batchReference 0 ∧
  m (.localSlot 89) = batchReference 1 ∧
  m (.localSlot 90) = batchReference 2

theorem BatchRefs.saved (refs : BatchRefs mem fields₀)
    (held : Shielded true [76,88,89,90] mem after) : BatchRefs after fields₀ := by
  obtain ⟨⟨t,load⟩,f,g,h⟩ := refs
  exact ⟨⟨t,(held.slot (by decide)).trans load⟩,(held.slot (by decide)).trans f,
    (held.slot (by decide)).trans g,(held.slot (by decide)).trans h⟩

theorem BatchValues.refs (data : BatchValues mem fields₀)
    (safe : Storage lib) (tr : Transition lib 20 84 mem after) :
    BatchRefs after fields₀ := by
  obtain ⟨mid,ops,held⟩ := safe.transfer (keep := [76,88,89,90]) rfl tr (by decide +kernel)
  obtain ⟨t,load⟩ := data
  have keep := ops.kept (keep := [76]) (by decide +kernel)
  refine BatchRefs.saved ?_ held
  refine ⟨⟨t,(keep.slot_eq List.mem_cons_self).trans load⟩,?_,?_,?_⟩
  · exact ops.set (idx := 2) (len := 3) rfl (fun _ => rfl)
  · exact ops.set (idx := 2) (len := 5) rfl (fun _ => rfl)
  exact ops.set (idx := 2) (len := 7) rfl (fun _ => rfl)

theorem CipherColumns.batch_refs (cols : CipherColumns false origin fields₀)
    (std : PreludeMethods lib radix other) (check : ChecksBatch other dims)
    (safe : Storage lib) (seen : Before lib 20 107 origin mem) :
    BatchRefs mem fields₀ := by
  apply frame_interval (P := fun m => BatchRefs m fields₀) seen batchCheckedOutput_checked.1
    (by decide) rfl
  · intro _ _ prior tr
    obtain ⟨t,_,slot⟩ := checked_batch cols std check prior
    exact BatchValues.refs ⟨t,slot⟩ safe tr
  intro j m m' member _ tr refs
  exact refs.saved (safe.step rfl tr (List.all_eq_true.mp batchCheckedOutput_checked.2 j member))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
