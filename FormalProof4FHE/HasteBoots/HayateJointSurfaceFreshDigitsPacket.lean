module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitsLoans

@[expose] public section
/-! Read the digit matrix or matrix grid at field one of the submitted switching proof. -/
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
def digitAddr (api : Surface) (ℓ : Nat) :=
  (Parents.switching api ℓ).field (.adt (roleType api false) none) 1

theorem digit_outer (api : Surface) (ℓ : Nat) : OuterAddr (digitAddr api ℓ) := by
  cases api <;> intro _ <;> exact nofun

theorem digit_ref
    (shape : solo = singleGate api.kind)
    (ref : mem (.localSlot 7) = .pointer (Parents.switching api ℓ) none)
    (ops : Locals (endpointMethod solo) (digitRowsPC solo) mem mid) :
    mid (.localSlot (digitRowsSlot solo + 1)) = .pointer (digitAddr api ℓ) none := by
  apply ops.extract (lo := 6) (len := 2) ref (by cases solo <;> rfl)
  intro m live
  rw [←overwrite live]
  subst solo
  cases api <;> rfl

theorem InputChecks.row_reader (methods : InputChecks lib test) (solo : Bool) :
    ReadOnlyAt lib (endpointMethod solo) (digitRowsPC solo) derefVec := by
  cases solo
  · exact methods.batchRows
  exact methods.directRows

def HasDigits (solo : Bool) (m : Heap) (tab : Datum) (qs digits : List Datum) :=
  DigitLoans solo m tab qs ∧
    m (.localSlot (queryArgSlot solo)) = vectorRef (queryLocal solo) qs ∧
    WholeLoan (digitRowsSlot solo) m digits

theorem KeyPacket.read_digits
    (src : KeyPacket api packet mem) (shape : solo = singleGate api.kind)
    (data : InHeaderPacket packet (digitAddr api) (.vector digits))
    (methods : InputChecks lib test) (full : HasQueries solo mem tab qs)
    (tr : Transition lib (endpointMethod solo) (digitRowsPC solo) mem after) :
    HasDigits solo after tab qs digits := by
  obtain ⟨ℓ,_,loaded,ref⟩ := src
  obtain ⟨m,ev,obs⟩ := pure_step (d := digitRowsSlot solo) (fn := if solo then 178 else 165)
    tr (methods.row_reader solo) (by cases solo <;> rfl)
  have addr := digit_ref shape ref obs.ops
  have arg := (obs.moved 0 (digitRowsSlot solo + 1) (by cases solo <;> rfl)).trans (congrArg some addr)
  obtain ⟨vs,read,ptr⟩ := vector_argument obs.answer arg
  have packet₀ := (obs.saved [] (by cases solo <;> rfl)).allocations ℓ
  have actual := data ℓ ev.taken (packet₀.trans loaded)
  cases Datum.vector.inj (Option.some.inj (read.symm.trans actual))
  have intact := obs.kept (keep := inputCells solo) (by cases solo <;> rfl)
    (by cases solo <;> decide)
  have loans := full.1.saved intact
  have q := digit_query full obs.ops
  have saved := (obs.arguments [queryArgSlot solo] (by cases solo <;> rfl)).write
    (d := digitRowsSlot solo) ev.answer.value (by cases solo <;> decide)
  have ref' : after (.localSlot (queryArgSlot solo)) = vectorRef (queryLocal solo) qs := by
    rw [obs.post,saved.slot_eq List.mem_cons_self,q]
  refine ⟨loans,ref',digitAddr api ℓ,digit_outer _ _,obs.stored.trans ptr,?_⟩
  rw [obs.post]
  exact data _ _ ((away (by simp)).trans (packet₀.trans loaded))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
