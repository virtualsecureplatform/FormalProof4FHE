module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateOutputCollect

@[expose] public section
/-! The two view arrays and their underlying rows survive until the wrapper call. -/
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
def columnSlots (pre : Bool) :=
  [outputSlot pre,outputSlot pre + 1,relayLocal pre 0,relayLocal pre 5]

structure PairTables (pre : Bool) (m : Heap) (p : Addr) (g : HeaderData) : Prop where
  out : OuterAddr p
  load : p.load m = some (.vector g.endpoints)
  inputs : OutputsAt pre m g
  acc : ViewRows (relayLocal pre 0) m p g.endpoints
  masks : ViewRows (relayLocal pre 5) m (outputAddress pre) g.masks

theorem PairTables.kept (data : PairTables pre mem ptr fields₀)
    (held : SavedSlots (columnSlots pre) mem after) :
    PairTables pre after ptr fields₀ := by
  have small := held.thin (other := [outputSlot pre,outputSlot pre + 1])
    (by simp [columnSlots])
  exact ⟨data.out,(held.load data.out).trans data.load,data.inputs.through small,
    data.acc.kept held (by simp [columnSlots]),data.masks.kept held (by simp [columnSlots])⟩

theorem relay_proof_addr (shape : relayShape pre api) (ℓ : Nat) :
    endpointAddr api ℓ = relayProof pre (Parents.rotation api ℓ) ∧ api ≠ .direct16 := by
  cases pre with
  | false => rw [show api = .batch16 from shape];exact ⟨rfl,by decide⟩
  | true =>
    change Parents.PrefixSurface api at shape
    rcases shape with rfl|rfl <;> exact ⟨rfl,by decide⟩

theorem OutputsAt.tables (outputs : OutputsAt pre mem fields₀)
    (main : Main packet api mem) (shape : relayShape pre api)
    (fields : HeaderPacket api packet fields₀)
    (walk : Walk lib (relayMethod pre) (relayBefore pre) mem after)
    (host : Foreign lib) (service : Slicing lib) :
    ∃ ptr, PairTables pre after ptr fields₀ := by
  obtain ⟨_,ℓ,cell,data⟩ := main
  let p := endpointAddr api ℓ
  obtain ⟨addr,many⟩ := relay_proof_addr shape ℓ
  have read := fields.endpoints ℓ mem cell
  rw [show (api == .direct16) = false by simpa using many,HeaderData.ends] at read
  change p.load mem = some (.vector fields₀.endpoints) at read
  have outer : OuterAddr p := by intro _;cases api <;> exact nofun
  have held := walk_kept (keep := [outputSlot pre,outputSlot pre + 1]) walk host
    (by cases pre <;> decide +kernel)
  have order : relayBefore pre = [outputStart pre,rowHead pre,maskHead pre,maskLast pre] :=
    by cases pre <;> rfl
  rw [order] at walk
  obtain ⟨a,first,walk⟩ := walk.uncons
  obtain ⟨b,second,tail₀⟩ := walk.uncons
  have keepA := retain (keep := [outputSlot pre]) first host (by cases pre <;> decide +kernel)
  have keepB := retain (keep := [outputSlot pre]) second host (by cases pre <;> decide +kernel)
  have acc := relay_views pre service second (relay_vector pre read data addr first service outer)
    ((keepA.load outer).trans read) outer
  have saved := walk_kept (keep := [relayLocal pre 0]) tail₀ host (by cases pre <;> decide +kernel)
  obtain ⟨_,third,fourth⟩ := tail₀.uncons
  have masks := mask_views pre service host third fourth.single
    (((keepA.trans keepB).slot_eq List.mem_cons_self).trans outputs.1)
  exact ⟨p,outer,(held.load outer).trans read,outputs.through held,
    acc.kept saved List.mem_cons_self,masks⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
