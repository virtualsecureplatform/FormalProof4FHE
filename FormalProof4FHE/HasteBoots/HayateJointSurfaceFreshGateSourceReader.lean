module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateSourceSaved

@[expose] public section
/-! Read the three borrowed NAND masks and copy the checked projected statements into owned vectors. -/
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
/-- Dereference the three masks before constructing any owned vectors.
The projected backend retains every scalar in its original wire representation. -/
def gateContents (mem : Heap) : Datum → Option Datum
  | .data 4 none [la,lb,ra,rb,oa,ob] => do
    return .tuple [← Port.load mem la,lb,← Port.load mem ra,rb,← Port.load mem oa,ob]
  | _ => none

def ownGate : Datum → Option Datum
  | .tuple [.array la,lb,.array ra,rb,.array oa,ob] =>
    some (.data 129 none [.vector la,lb,.vector ra,rb,.vector oa,ob])
  | _ => none

def copyGate (mem : Heap) (row : Datum) := (gateContents mem row).bind ownGate

def collectGates (v : Entry) : PureFn := fun m args => do
  let src ← Port.load m (← args[1]?)
  match v with
  | .direct16 => copyGate m src
  | .batch =>
    let .array rs := src | none
    return .vector (← rs.mapM (copyGate m))
  | .general17 =>
    let .array rs := src | none
    return .vector rs

def ownedGates : Entry → List Datum → Datum
  | .direct16,ys => ys.headD .vacant
  | _,ys => .vector ys

def gateReference : Entry → Nat → Option Nat
  | .direct16,_ => none
  | _,n => some n

def ReadyGates (v : Entry) (mem : Heap) (rows : List Datum) :=
  ∃ ptr : Addr, ∃ n : Nat,
    mem (.localSlot 3) = .pointer ptr (gateReference v n) ∧
      ∀ m (xs : List Datum), SavedSlots [] mem m →
        xs[1]? = some (.pointer ptr (gateReference v n)) →
        collectGates v m xs = some (ownedGates v rows)

def GatherMethods (lib : Imports S) :=
  ∀ v, ReadOnlyAt lib (role true v) (gatherPC v) (collectGates v)

def gatherTo : Entry → Nat
  | .direct16 => 82
  | .batch => 142
  | .general17 => 148

def gatherFn : Entry → Nat
  | .direct16 => 88
  | .batch => 159
  | .general17 => 572

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
