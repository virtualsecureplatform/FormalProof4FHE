module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateOutputPointers

@[expose] public section
/-! Bind the batched switch arguments to the proof and public ciphertext columns. -/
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
theorem PairTables.sent (data : PairTables pre mem ptr fields₀)
    (ready : NestedReady pre mem ptr fields₀) (stable : StableCipher false fields₀)
    (sent : Sends (relayMethod pre) (relayPc pre) 18 mem after) :
    CipherColumns false after fields₀ := by
  obtain ⟨as₀,bs₀,acc,readA,masks,readB,x,y,z⟩ := ready
  obtain ⟨mid,t,ys,ops,held,entered,args⟩ := sent.unpack (keep := columnSlots pre)
    (by cases pre <;> decide +kernel)
  have copy : Mirror t after := entered.symm ▸ mirror 18 t ys
  have localRefs := ops.kept (keep := [relayLocal pre 17,relayLocal pre 21])
    (by cases pre <;> decide +kernel)
  have av := (localRefs.slot_eq List.mem_cons_self).trans x
  have bv := (localRefs.slot_eq (List.mem_cons_of_mem _ List.mem_cons_self)).trans y
  unfold vectorRef at z
  have cv := ops.slice (lo := 0) (dst := relayLocal pre 25)
    (a := if pre then 24440 else 11829) (b := 1371) (c := 533)
    (e := if pre then 24439 else 11828) z (by cases pre <;> rfl) (by cases pre <;> rfl)
  have sourceA : (Addr.root (.localSlot (relayLocal pre 0))).load t = some (.vector as₀) := by
    rw [Addr.load,(held.slot_eq (d := relayLocal pre 0) (by simp [columnSlots])).trans acc]
    rfl
  have sourceB : (Addr.root (.localSlot (relayLocal pre 5))).load t = some (.vector bs₀) := by
    rw [Addr.load,(held.slot_eq (d := relayLocal pre 5) (by simp [columnSlots])).trans masks]
    rfl
  have mask : (outputAddress pre).load t = some (.vector fields₀.masks) := by
    rw [outputAddress,Addr.load,(data.kept held).inputs.1]
    rfl
  have bodies : (Addr.root (.localSlot (outputSlot pre + 1))).load t =
      some (.vector fields₀.bodies) := by
    rw [Addr.load,(data.kept held).inputs.2]
    rfl
  exact ⟨IncomingColumn.entered copy
      ((args 3 (relayLocal pre 17) (by cases pre <;> rfl)).trans (congrArg (value push) av))
      ⟨_,_,rfl⟩ (nested_view sourceA (data.kept held).load readA) stable.acc,
    IncomingColumn.entered copy
      ((args 4 (relayLocal pre 21) (by cases pre <;> rfl)).trans (congrArg (value push) bv))
      ⟨_,_,rfl⟩ (nested_view sourceB mask readB) stable.mask,
    incoming_vector copy bodies
      ((args 5 (relayLocal pre 25) (by cases pre <;> rfl)).trans (congrArg (value push) cv))
      stable.body rfl⟩

theorem OutputsAt.sent (outputs : OutputsAt pre mem fields₀)
    (main : Main packet api mem) (shape : relayShape pre api)
    (fields : HeaderPacket api packet fields₀) (stable : StableCipher false fields₀)
    (walk : Walk lib (relayMethod pre) (relayTail pre) mem mid)
    (sent : Sends (relayMethod pre) (relayPc pre) 18 mid after)
    (host : Parents.Host lib) : CipherColumns false after fields₀ := by
  unfold relayTail at walk
  obtain ⟨_,first,rest⟩ := walk.split
  obtain ⟨_,data⟩ := outputs.tables main shape fields first host.foreign host.slices
  obtain ⟨later,slots⟩ := data.ready rest host.foreign host.slices
  exact later.sent slots stable sent

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
