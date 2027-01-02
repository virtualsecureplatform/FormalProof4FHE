module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateCheckedVisible

@[expose] public section
/-! Read all three switching digit operands from the actual call and retain Rust rejection. -/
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
/-- Direct operands are a packed table, a vector of query pairs and a
matrix of digit rows. The batch method takes a vector of each. -/
abbrev DigitTest := Bool → Datum → Datum → Datum → Option Bool

def digitReply (passed : Bool) :=
  if passed then okValue 182 (.tuple [])
  else Datum.data 182 (some 1) [.data 183 none [.tuple []]]

def digitInput (solo : Bool) (mem : Heap) (ref : Datum) :=
  if solo then borrowOne mem ref else readVector mem ref

def verifyInput (test : DigitTest) (solo : Bool) : PureFn := fun m xs => do
  let .bits 5 ← xs[1]? | none
  let tables ← digitInput solo m (← xs[2]?)
  let queries ← readVector m (← xs[3]?)
  let digits ← readVector m (← xs[4]?)
  return digitReply (← test solo tables queries digits)

structure InputChecks (lib : Imports S) (test : DigitTest) : Prop where
  directQuery : ReadOnlyAt lib 19 105 derefVec
  directRows : ReadOnlyAt lib 19 108 derefVec
  one : ReadOnlyAt lib 19 111 (verifyInput test true)
  batchTables : ReadOnlyAt lib 20 141 derefVec
  batchQueries : ReadOnlyAt lib 20 146 derefVec
  batchRows : ReadOnlyAt lib 20 151 derefVec
  all : ReadOnlyAt lib 20 154 (verifyInput test false)

theorem verify_input {test : DigitTest} {q digits : Datum}
    (bit : xs[1]? = some (.bits 5)) (tables : xs[2]?.bind (digitInput solo mem) = some tab)
    (queries : xs[3]?.bind (readVector mem) = some q)
    (rows : xs[4]?.bind (readVector mem) = some digits)
    (read : verifyInput test solo mem xs = some r) :
    ∃ b, test solo tab q digits = some b ∧ r = digitReply b := by
  obtain ⟨t,et,ht⟩ := Option.bind_eq_some_iff.mp tables
  obtain ⟨u,eu,hu⟩ := Option.bind_eq_some_iff.mp queries
  obtain ⟨v,ev,hv⟩ := Option.bind_eq_some_iff.mp rows
  simp only [verifyInput,bit,et,eu,ev,ht,hu,hv,Option.bind_eq_bind,Option.bind_some] at read
  obtain ⟨b,done,out⟩ := Option.bind_eq_some_iff.mp read
  exact ⟨b,done,(Option.some.inj out).symm⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
