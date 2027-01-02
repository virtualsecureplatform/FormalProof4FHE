module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateSourceAdaptService

@[expose] public section
/-! Protect output vectors before the switch call and normalized fields before the header. -/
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
def fusedOutputPCs := [294,299,304,307,309,310,311,312,314,318,321,323,325,327,328,329,330,332,336,339,340,
   342,343,345,346,350,351,354,355,356,357,358,359,360,362,363,364,367,368,371,372,375,
   376,378,379,382,383,386,387,390,391,394,397,401,404,407,410,414,419,422,424]

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 88000 in
theorem fusedOutput_checked :
    tracedInterval 6 290 369 fusedOutputPCs = true ∧
    fusedOutputPCs.all (fun j => Parents.outside [396,397] 6 j &&
      guarded [396,397] [346,397] 6 j) = true := by decide +kernel

def prefixOutputPCs := [375,382,390,395,398,400,402,405,410,417,423,428,432,436,438,441,445,452,458,459,464,
   465,471,472,481,482,489,490,495,496,501,502,503,509,510,511,517,518,522,523,526,527,
   529,530,533,534,537,540,543,546,550,553,556,559,563,568,571,573]

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 88000 in
theorem prefixOutput_checked :
    tracedInterval 7 369 519 prefixOutputPCs = true ∧
    prefixOutputPCs.all (fun j => Parents.outside [556,557] 7 j &&
      guarded [556,557] [472,546] 7 j) = true := by decide +kernel

def batchCheckedInputPCs := [2,4,7,11,14,16,18,20,22,24,26,28,30,32,34,36,37,40,44,46,47,49,53,55,57,59,63,66,69,
   70,71]

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 88000 in
theorem batchCheckedInput_checked :
    tracedInterval 20 0 73 batchCheckedInputPCs = true ∧
    batchCheckedInputPCs.all (plainBlock [4,5,6] 20) = true := by decide +kernel

def batchCheckedOutputPCs := [88,91,93,94,95,96,97,98,99,100,101,102,103,104,106,110,114,119,124,129,133,139,144,
   149,153,155,157,160,163,167,170,174,179,182,185,189,192,195,196,198,199,202,203,205,
   206,209,210,212,213,216,218,222]

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 88000 in
theorem batchCheckedOutput_checked :
    tracedInterval 20 84 107 batchCheckedOutputPCs = true ∧
    batchCheckedOutputPCs.all (plainBlock [76,88,89,90] 20) = true := by decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
