module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateSourceAdaptService

@[expose] public section
/-! Check the instructions from collecting statements to splitting off the output ciphertexts. -/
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
def directOutputPCs := [78,80,81,82,84,88,93,97,99,102,106,108,110,112,115,118,119,120,121,123,127,131,134,
   137,138,139,141,143,145,147,148,149,151,154,157,160,164,168,170,171,172,173,175,179,
   182,185,187,191,194,196,198,200,202,203,204,206,209,212,214,216,217,218,219,221,225,
   228,231,233,234,235,237,240,241,244,245,248,249,250,252,254,256,258,260,261,262,263,
   265,266,270,271,274,275,276,277,278,279,281,282,285,288,292,297,300,303,306,309,313,
   317,320,322]

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 88000 in
theorem directOutput_checked :
    tracedInterval 5 76 286 directOutputPCs = true ∧
    directOutputPCs.all (guarded [82,85] directLoans 5) = true := by decide +kernel

def fusedInputPCs := [89,92,96,101,104,109,116,120,123,127,131,133,136,141,146,151,156,159,162,164,166,167,
   169,170,172,173,174,175,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,
   192,193,194,195,196,197,198,200,201,202,204,205,206,207,208,209,210,212,213,214,217,
   219,221,224,225,227,229,231,233,235,237,238,239,240,242,244,247,251,255,258,260,262,
   265,267,269,271,272,274,278,281,284]

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 88000 in
theorem fusedInput_checked :
    tracedInterval 6 87 286 fusedInputPCs = true ∧
    fusedInputPCs.all (fun j => Parents.outside [142] 6 j &&
      guarded [142] ScheduleSite.fused.columnLoans 6 j) = true := by decide +kernel

def prefixInputPCs := [114,117,120,123,125,129,136,142,146,149,152,156,158,160,162,164,166,168,172,176,179,
   181,183,186,188,190,191,193,194,196,197,198,199,201,202,203,204,205,206,207,208,209,
   210,211,212,213,214,215,216,217,218,219,220,221,222,224,225,226,228,229,230,231,232,
   233,234,236,237,238,241,243,245,248,249,251,253,255,257,259,261,262,263,264,266,268,
   271,275,279,282,284,285,286,288,292,295,298,300,302,306,310,314,316,317,318,320,323,
   326,329,332,334,335,337,341,344,347,348,349,350,352,353,356,357,360,361,365,371,377,
   384,391,396,399,401,403,407,414,420,427,431,435,437,439,440,443,444,448,450,454,456,
   462,463,468,469,475,476,483,485,492,493,498,499,507,516]

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 88000 in
theorem prefixInput_checked :
    tracedInterval 7 112 364 prefixInputPCs = true ∧
    prefixInputPCs.all (fun j => Parents.boxSites.contains j ||
      (Parents.outside [148] 7 j &&
      guarded [148] ScheduleSite.prefixed.columnLoans 7 j)) = true := by decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
