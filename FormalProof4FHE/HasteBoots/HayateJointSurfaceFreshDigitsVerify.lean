module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitsPacket

@[expose] public section
/-! Recover the operands used by the successful or rejected known-input call. -/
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
theorem InputChecks.method_at (methods : InputChecks lib test) (solo : Bool) :
    ReadOnlyAt lib (endpointMethod solo) (testPC solo) (verifyInput test solo) := by
  cases solo
  · exact methods.all
  exact methods.one

theorem HasDigits.reply (full : HasDigits solo mem tab qs digits)
    (methods : InputChecks lib test) (tr : Transition lib (endpointMethod solo) (testPC solo) mem after) :
    ∃ b, test solo tab (.vector qs) (.vector digits) = some b ∧
      after (.localSlot (testSlot solo)) = digitReply b := by
  obtain ⟨m,ev,obs⟩ := pure_step (d := testSlot solo) (fn := if solo then 957 else 1085)
    tr (methods.method_at solo) (by cases solo <;> rfl)
  obtain ⟨loan,query,ptr,out,ref,read⟩ := full
  have ops := obs.ops.kept
    (keep := [digitBitsSlot solo,tableArg solo,queryArgSlot solo]) (by cases solo <;> rfl)
  have one := (obs.moved 1 (digitBitsSlot solo) (by cases solo <;> rfl)).trans
    (congrArg some ((ops.slot_eq List.mem_cons_self).trans loan.bits))
  have two := (obs.moved 2 (tableArg solo) (by cases solo <;> rfl)).trans
    (congrArg some (ops.slot_eq (by simp)))
  have three := (obs.moved 3 (queryArgSlot solo) (by cases solo <;> rfl)).trans
    (congrArg some ((ops.slot_eq (by simp)).trans query))
  have passed := obs.ops.slice (lo := 0) (dst := digitRowsSlot solo - 1)
    (a := if solo then 32210 else 41643) (b := if solo then 11274 else 11062)
    (c := 533) (e := if solo then 32209 else 41642) ref
    (by cases solo <;> rfl) (by cases solo <;> rfl)
  have four := (obs.moved 4 (digitRowsSlot solo - 1) (by cases solo <;> rfl)).trans
    (congrArg some passed)
  have kept := obs.saved [tableLocal solo,queryLocal solo] (by cases solo <;> rfl)
  have hit : (Addr.root (.localSlot (queryLocal solo))).load ev.taken = some (.vector qs) := by
    rw [Addr.load,kept.slot_eq (by simp),loan.query]
    rfl
  obtain ⟨b,ok,value⟩ := verify_input (tab := tab) (q := .vector qs) (digits := .vector digits)
    one (by rw [two,Option.bind_some]; exact loan.table _ (kept.thin (by simp)))
    (by rw [three,Option.bind_some]; exact read_vector hit)
    (by rw [four,Option.bind_some]; exact read_vector ((kept.load out).trans read))
    obs.answer
  exact ⟨b,ok,obs.stored.trans value⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
