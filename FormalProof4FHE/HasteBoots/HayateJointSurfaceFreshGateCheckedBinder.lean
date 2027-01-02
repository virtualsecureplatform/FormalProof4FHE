module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateCheckedBorrow

@[expose] public section
/-! Follow the two slice references and the scalar through bind_virtual_input_ntt. -/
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
theorem SingleRefs.sent (refs : SingleRefs mem acc mask body)
    (data : SingleData fields₀ acc mask body)
    (fixed : StableCipher true fields₀)
    (sent : Sends 19 30 58 mem after) :
    CipherColumns true after fields₀ := by
  obtain ⟨mid,t,vs,ops,held,entered,args⟩ := sent.unpack (keep := [9,10]) rfl
  have copy : Mirror t after := entered.symm ▸ mirror 58 t vs
  have saved := ops.kept (keep := [37,41,45]) (by decide +kernel)
  obtain ⟨⟨acc₀,mask₀,_⟩,x,y,z⟩ := refs
  have a : (Addr.root (.localSlot 9)).load t = some (.vector acc) := by
    rw [Addr.load,(held.slot_eq (d := 9) (by decide)).trans acc₀]
    rfl
  have b : (Addr.root (.localSlot 10)).load t = some (.vector mask) := by
    rw [Addr.load,(held.slot_eq (d := 10) (by decide)).trans mask₀]
    rfl
  refine ⟨incoming_vector copy a ((args 3 37 rfl).trans
      (congrArg (value push) ((saved.slot_eq (by decide)).trans x))) fixed.acc data.endpoint,
    incoming_vector copy b ((args 4 41 rfl).trans
      (congrArg (value push) ((saved.slot_eq (by decide)).trans y))) fixed.mask data.output,?_⟩
  exact IncomingColumn.entered copy ((args 5 45 rfl).trans
    (congrArg (value push) ((saved.slot_eq (by decide)).trans z))) ⟨body,rfl⟩
    (congrArg some data.scalar.symm) fixed.body

theorem CipherColumns.binder (cols : CipherColumns true origin fields₀)
    (fixed : StableCipher true fields₀) (methods : DirectMethods lib dims)
    (safe : Storage lib) (call : Nested lib 19 30 58 origin after) :
    CipherColumns true after fields₀ := by
  obtain ⟨_,before,sent⟩ := call
  obtain ⟨_,prior,path⟩ := before.segment (srcPC := 23) (pcs := [23,26,28])
    (output_unique _ (by decide)) (by decide) rfl
  obtain ⟨acc,mask,body,data⟩ := cols.single_data
  have cells := cols.single_cells data prior methods.normalize safe
  exact (cells.1.refs methods safe path).sent data fixed sent

theorem IncomingColumn.header (col : IncomingColumn .vector mem d tgt)
    (saved : SavedSlots [] mem taken)
    (slot : bucket (.localSlot idx) = mem (.localSlot d)) :
    HeaderValue bucket taken idx tgt := by
  have read := col.load taken saved
  obtain ⟨addr,width,h⟩ := col.typed
  rw [HeaderValue,slot,h,derefHeader]
  rw [h] at read
  exact read

theorem CipherColumns.single_header (cols : CipherColumns true mem fields₀)
    (ops : ToHeader .single mem bucket) (saved : SavedSlots [] mem taken) :
    NormalField bucket taken fields₀ .single := by
  have a : bucket (.localSlot 62) = mem (.localSlot 4) := by
    obtain ⟨p,n,slot⟩ := cols.acc.typed
    rw [slot]
    refine ops.extract (lo := 26) (len := 1) slot rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  have b : bucket (.localSlot 63) = mem (.localSlot 5) := by
    obtain ⟨p,n,slot⟩ := cols.masks.typed
    rw [slot]
    refine ops.extract (lo := 28) (len := 1) slot rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  obtain ⟨x,slot⟩ := cols.bodies.typed
  have c : bucket (.localSlot 64) = linkCell x := by
    refine ops.extract (lo := 30) (len := 1) slot rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  refine ⟨IncomingColumn.header cols.acc saved a,IncomingColumn.header cols.masks saved b,?_⟩
  rw [HeaderValue,c]
  have read := cols.bodies.load taken saved
  rw [slot] at read
  exact read

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
