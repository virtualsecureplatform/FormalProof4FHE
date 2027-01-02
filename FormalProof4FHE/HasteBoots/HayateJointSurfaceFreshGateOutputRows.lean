module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateOutputMaintain
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateOutputLoans

@[expose] public section
/-! Read normalized outputs in order, retaining the three loans of a direct statement. -/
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
def ProjectedRows (v : Entry) (f : HeaderData) :=
  ∃ gs : List (Gate (HayateRustSchedule.branch v)),
    f.statements = gs.map (gateCell (HayateRustSchedule.branch v)) ∧
    f.masks = gs.map (fun g => headerArray linkCell g.2.1) ∧
    f.bodies = gs.map (fun g => linkCell g.2.2)

def gateBorrow (ptr : Addr) (i : Nat) (xs : List Datum) :=
  Datum.pointer (ptr.field (.adt 129 none) i) (some xs.length)

def borrowStatement : PureFn := fun m xs => do
  let .pointer p none ← xs[0]? | none
  let .data 129 none [.vector la,lb,.vector ra,rb,.vector oa,ob] ← p.load m | none
  return .data 4 none [gateBorrow p 0 la,lb,gateBorrow p 2 ra,rb,gateBorrow p 4 oa,ob]

def outputPair : Version → Datum → Option (Datum × Datum)
  | .fused, .data 129 none [_,_,_,_,oa,ob] => some (oa,ob)
  | .prefixed, .data 49 none [_,_,_,oa,ob] => some (oa,ob)
  | _, _ => none

def takeOutputs (ver : Version) : PureFn := fun _ xs => do
  let .vector src ← xs[0]? | none
  let pairs ← src.mapM (outputPair ver)
  return .tuple [.vector (pairs.map Prod.fst),.vector (pairs.map Prod.snd)]

theorem output_pairs (gs : List (Gate ver)) :
    (gs.map (gateCell ver)).mapM (outputPair ver) =
      some (gs.map fun g => (headerArray linkCell g.2.1,linkCell g.2.2)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have one : outputPair ver (gateCell ver g) =
        some (headerArray linkCell g.2.1,linkCell g.2.2) := by cases ver <;> rfl
    rw [List.map_cons,List.mapM_cons,one,ih]
    rfl

theorem ProjectedRows.separate (data : ProjectedRows v fields₀)
    (src : xs[0]? = some (.vector fields₀.statements)) :
    takeOutputs (HayateRustSchedule.branch v) mem xs =
      some (.tuple [.vector fields₀.masks,.vector fields₀.bodies]) := by
  obtain ⟨gs,r,a,b⟩ := data
  simp only [takeOutputs,src,r,Option.bind_eq_bind,Option.bind_some,output_pairs,
    List.map_map,a,b]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
