module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateOutputParents

@[expose] public section
/-! The two projected checked endpoints preserve all field words. The table check can still reject. -/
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
inductive TableResult where
  | ok (table : Datum) (present : table.present = some table)
  | error (err : Datum) (present : err.present = some err)

/-- The table constructor supplies the fourth component or a Rust error. -/
abbrev Dimensions := Bool → Heap → List Datum → Option TableResult

def checkedType (solo : Bool) := if solo then 584 else 641
def checkedFlow (solo : Bool) := if solo then 582 else 640

def TableResult.reply (solo : Bool) (acc mask body : Datum) : TableResult → Datum
  | .ok table _ => okValue (checkedType solo) (.tuple [acc,mask,body,table])
  | .error err _ => .data (checkedType solo) (some 1) [err]

def checkedEndpoint (dims : Dimensions) (solo : Bool) : PureFn := fun m xs => do
  let acc ← readColumn (inputMode solo) m (← xs[2]?)
  let mask ← readColumn (inputMode solo) m (← xs[3]?)
  let body ← readColumn (scalarMode solo) m (← xs[4]?)
  return (← dims solo m xs).reply solo acc mask body

def HeaderData.checked (g : HeaderData) (solo : Bool) (u : TableResult) :=
  u.reply solo (g.ends solo) (g.outMasks solo) (g.outBodies solo)

def HeaderData.flow (g : HeaderData) (solo : Bool) : TableResult → Datum
  | .ok t _ => okValue (checkedFlow solo)
      (.tuple [g.ends solo,g.outMasks solo,g.outBodies solo,t])
  | .error e _ => .data (checkedFlow solo) (some 1) [.data 583 (some 1) [e]]

def TableRun (dims : Dimensions) (solo : Bool) (g : HeaderData) (u : TableResult) :=
  ∃ m xs, dims solo m xs = some u ∧
    xs[2]?.bind (readColumn (inputMode solo) m) = some (g.ends solo) ∧
    xs[3]?.bind (readColumn (inputMode solo) m) = some (g.outMasks solo) ∧
    xs[4]?.bind (readColumn (scalarMode solo) m) = some (g.outBodies solo)

def Constructed (dims : Dimensions) (solo : Bool) (g : HeaderData) (t : Datum) :=
  ∃ live, TableRun dims solo g (.ok t live)

theorem CipherColumns.checked {dims : Dimensions} (cols : CipherColumns solo mem fields₀)
    (saved : SavedSlots [] mem taken)
    (acc : xs[2]? = some (mem (.localSlot 4))) (mask : xs[3]? = some (mem (.localSlot 5)))
    (body : xs[4]? = some (mem (.localSlot 6)))
    (read : checkedEndpoint dims solo taken xs = some tgt) :
    ∃ u, TableRun dims solo fields₀ u ∧ tgt = fields₀.checked solo u := by
  simp only [checkedEndpoint,acc,mask,body,Option.bind_eq_bind,Option.bind_some,
    cols.acc.load _ saved,cols.masks.load _ saved,cols.bodies.load _ saved] at read
  obtain ⟨u,reply,eq⟩ := Option.bind_eq_some_iff.mp read
  refine ⟨u,⟨taken,xs,reply,?_,?_,?_⟩,(Option.some.inj eq).symm⟩
  · rw [acc,Option.bind_some]; exact cols.acc.load _ saved
  · rw [mask,Option.bind_some]; exact cols.masks.load _ saved
  rw [body,Option.bind_some]; exact cols.bodies.load _ saved

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
