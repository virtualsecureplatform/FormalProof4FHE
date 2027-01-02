module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitsConfig

@[expose] public section
/-! Model the reborrowed query and table at the last two calls before input verification. -/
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
def tableLocal (solo : Bool) := if solo then 12 else 76
def tableArg (solo : Bool) := if solo then 140 else 261
def queryLocal (solo : Bool) := if solo then 118 else 236
def queryArgSlot (solo : Bool) := if solo then 142 else 264
def digitRowsPC (solo : Bool) := if solo then 108 else 151
def digitRowsSlot (solo : Bool) := if solo then 147 else 269
def testPC (solo : Bool) := if solo then 111 else 154
def testSlot (solo : Bool) := if solo then 137 else 258
def inputCells (solo : Bool) :=
  [digitBitsSlot solo,tableLocal solo,tableArg solo,queryLocal solo]

structure DigitLoans (solo : Bool) (m : Heap) (tab : Datum) (qs : List Datum) : Prop where
  bits : m (.localSlot (digitBitsSlot solo)) = .bits 5
  table : ∀ dest, SavedSlots [tableLocal solo] m dest →
    digitInput solo dest (m (.localSlot (tableArg solo))) = some tab
  query : m (.localSlot (queryLocal solo)) = .vector qs

theorem DigitLoans.saved (loans : DigitLoans solo mem tab qs)
    (held : SavedSlots (inputCells solo) mem after) : DigitLoans solo after tab qs := by
  refine ⟨(held.slot_eq List.mem_cons_self).trans loans.bits,?_,
    (held.slot_eq (by simp [inputCells])).trans loans.query⟩
  intro dest live
  rw [held.slot_eq (by simp [inputCells])]
  exact loans.table dest ((held.thin (by simp [inputCells])).trans live)

def HasQueries (solo : Bool) (m : Heap) (tab : Datum) (qs : List Datum) :=
  DigitLoans solo m tab qs ∧
    m (.localSlot (queryArgSlot solo + 1)) = vectorRef (queryLocal solo) qs

theorem digit_query (full : HasQueries solo mem tab qs)
    (ops : Locals (endpointMethod solo) (digitRowsPC solo) mem mid) :
    mid (.localSlot (queryArgSlot solo)) = vectorRef (queryLocal solo) qs := by
  refine ops.slice (lo := 0) (a := if solo then 32205 else 41637)
    (b := if solo then 20349 else 41634) (c := 533)
    (e := if solo then 32204 else 41636) full.2
    (by cases solo <;> rfl) (by cases solo <;> rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
