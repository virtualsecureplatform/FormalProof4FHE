module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitsBatch

@[expose] public section
/-! Carry the batch tables while dereferencing the vector returned by the gate visitor. -/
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
open Loop.Wiring.Prelude (keyConfig)
variable {test : DigitTest} {qr ds : Datum} {qs digits : List Datum}
    {m₆ m₇ m₈ : Heap} {q₀ : Datum} {passed : Bool}
open HayateRustRoles (singleGate)
variable {q d₀ : Datum} {step₀ : Nat}
theorem batch_query_loans (methods : InputChecks lib test)
    (built : TableLoan mem fields₀ vals) (data : KeyPacket api packet mem)
    (tr : Transition lib 20 146 mem after) :
    ∃ qs, mem (.localSlot 236) = .vector qs ∧ HasQueries false after (.vector vals) qs ∧
      KeyPacket api packet after := by
  obtain ⟨m,ev,obs⟩ := pure_step (d := 265) (fn := 1084) tr methods.batchQueries rfl
  have loan := obs.ops.slice (lo := 0) (dst := 261) (a := 41631) (b := 41628)
    (c := 533) (e := 41630) built.input rfl rfl
  have qr : m (.localSlot 266) = localPointer 236 :=
    obs.ops.set (idx := 6) (len := 2) rfl (fun _ => rfl)
  obtain ⟨qs,read,ret⟩ := deref_local obs.answer
    ((obs.moved 0 266 rfl).trans (congrArg some qr))
  have held := obs.kept (keep := [1,7,76,236,260]) rfl (by decide)
  have old : mem (.localSlot 236) = .vector qs :=
    ((obs.saved [236] rfl).slot_eq List.mem_cons_self).symm.trans read
  have args : SavedSlots [261] m after := by
    rw [obs.post]
    exact (obs.arguments _ rfl).write _ (by decide)
  refine ⟨qs,old,⟨⟨(held.slot_eq (d := 260) (by decide)).trans built.bits,?_,
    (held.slot_eq (d := 236) (by decide)).trans old⟩,obs.stored.trans ret⟩,
    data.saved (shielded_of_kept (held.thin (by simp)))⟩
  intro dst live
  change digitInput false dst (after (.localSlot 261)) = _
  rw [args.slot_eq (by decide),loan]
  exact read_vector (batch_table_load ((live.slot_eq (d := 76) (by decide)).trans
    ((held.slot_eq (by decide)).trans built.stored)) rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
