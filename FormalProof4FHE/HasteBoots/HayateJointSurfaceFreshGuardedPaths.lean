module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFrameInterval

@[expose] public section
/-! Check isolation for the full direct prefix and all switching blocks up to each registry read. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Sends Before)
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
variable {α S : Type} {i j k n d fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post after taken middle : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {lift : Bool}
    {keep : List Nat} {ptr : Addr} {raw : Datum} {cells : PortCells}
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcRelocate (map_eq)
variable {ys : List Datum} {req : Request}
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (observedSlot Transition)
open Parents (apart reborrow)
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open Loop.Wiring.Prelude (keyConfig switchingConfig)
variable {src dst ty off : Nat} {place : Place}
variable {solo : Bool}
open HayateRustUllbcHeap (Root)
open HayateRustUllbcEffects (Change)
open HayateRustUllbcEffects (base destination follow store_away Path)
open HayateRustUllbcWriteback (Updates)
variable {key : Bool} {cs : List Change} {c : Change} {loans : List Path}
    {loc : Root} {more : List Nat}
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcExit (leave drop)
open Loop.Wiring.Scratch (direct allowed writable operation write_kept take_kept unchanged)
open Parents (AtExit Issued Prepared mutableAt)
variable {inv : Invocation} {exit : End} {bb : BasicBlock} {event : Option Receipt}
variable {pc : Option Nat}
open Loop.Wiring.Prelude (Walk)
open Loop (indexAt countWith)
open Parents (segment localPointer)
variable {pcs : List Nat} {back : Incoming} {origin : Heap}
open Parents (readPart)
variable {id tag slot : Nat}
variable {P : Heap → Prop} {exceptions : List Nat}
def guarded (keep loans : List Nat) (i j : Nat) :=
  shieldBlock keep i j && (loans.contains j || (mutableAt i j).all (fun ps => ps.isEmpty))

theorem Storage.guarded_step (safe : Storage lib) (ok : reservedIn i keep = true)
    (tr : Transition lib i j mem after) (code : guarded keep exceptions i j = true)
    (live : j ∈ exceptions → LoansAt i j (inKey i) keep mem) :
    Shielded (inKey i) keep mem after := by
  have pair := Bool.and_eq_true_iff.mp code
  apply shield_transition tr (safe.protects ok) safe.clean _ pair.1
  rcases Bool.or_eq_true_iff.mp pair.2 with loan | empty
  · exact live (by simpa using loan)
  exact no_loans empty

def directPrefix := [286,0,2,5,9,12,15,18,20,21,23,26,28,29,30,31,33,36,
   38,39,40,42,45,47,49,50,52,55,57,59,60,63,65,67,70,72,
   75,76,78,80,81,82,84,88,93,97,99,102,106,108,110,112,115,118,
   119,120,121,123,127,131,134,137,138,139,141,143,145,147,148,149,151,154,
   157,160,164,168,170,171,172,173,175,179,182,185,187,191,194,196,198,200,
   202,203,204,206,209,212,214,216,217,218,219,221,225,228,231,233,234,235,
   237,240,241,244,245,248,249,250,252,254,256,258,260,261,262,263,265,266,
   270,271,274,275,276,277,278,279,281,282,285,288,292,297,300,303,306,309,
   313,317,320,322]
def throughDigits := [2,4,5,8,12,16,20,23,26,28,30,32,34,36]
def throughSingle := [46,49,51,54,56,58,60,62,63,64,65,66,67,68,69,70,71,72,
   73,74,75,76,78,80,83,86,89,90,92,95,97,99,101,105,108,111,
   112,113,114,116,119,121,124,127,128,130,134,138,141,144,145,146,148,150,
   151,153,155,156,157,158,160,163,166,169,172,175,177,178,179,180,182,186,
   189,192,195,198,199,200,202,206,210,215,218,220,221,222,224,228,231,233,
   236,240,244,247,249,252,255,259,262,265,268,269,272,273,276,277,278,280,
   282]
def throughBatch := [49,53,55,57,59,63,66,69,70,71,73,77,80,82,84,88,91,93,
   94,95,96,97,98,99,100,101,102,103,104,106,107,110,112,114,117,119,
   122,124,128,129,131,133,135,139,141,144,146,149,151,153,154,155,156,157,
   158,160,161,163,164,167,168,170,172,174,176,179,181,182,184,185,188,189,
   191,192,194,195,196,197,198,199,201,202,203,204,205,206,208,209,210,211,
   212,213,215,216,218,221,222,227,229,230,231,232,233,234,235,236,237,238,
   239,240,241,242,243,244,245,246,247,248,249,251,252,253,255,256,257,258,
   259,260,261,263,264,265,268,270,272,275,276,278,280,282,284,286,288,289,
   290,291,293,295,298,302,307,311,313,315,318,322,326,331,335,339,343,347,
   350,352,353,354,356,360,363,365,366,367,368,369]

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 68000 in
theorem direct_guard :
    Parents.backwards 5 directPrefix.contains = true ∧
    directPrefix.all (guarded [1,2,4] directLoans 5) = true := by decide +kernel

set_option maxHeartbeats 120000000 in
theorem digits_guard :
    tracedInterval 19 0 38 throughDigits = true ∧
    throughDigits.all (guarded [1,7,8] singleLoans 19) = true := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 68000 in
theorem single_guard :
    tracedInterval 19 44 284 throughSingle = true ∧
    throughSingle.all (guarded [1,7,8,54] singleLoans 19) = true := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 68000 in
theorem batch_guard :
    tracedInterval 20 47 371 throughBatch = true ∧
    throughBatch.all (guarded [1,7,8,46,47] batchLoans 20) = true := by decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
