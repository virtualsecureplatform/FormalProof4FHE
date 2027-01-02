module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitsQuery

@[expose] public section
/-! Certify the mandatory predecessors from the query calls through the result branches. -/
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
def digitPrior : Nat → Incoming
  | 19 => fun
    | 95 => some 92
    | 97 => some 95
    | 99 => some 97
    | 101 => some 99
    | 105 => some 101
    | 108 => some 105
    | 111 => some 108
    | 112 => some 111
    | 113 => some 112
    | 114 => some 113
    | 116 => some 114
    | _ => none
  | 20 => fun
    | 122 => some 117
    | 128 => some 122
    | 131 => some 128
    | 135 => some 131
    | 141 => some 135
    | 146 => some 141
    | 151 => some 146
    | 154 => some 151
    | 156 => some 154
    | 158 => some 156
    | 161 => some 158
    | 164 => some 161
    | _ => none
  | _ => fun _ => none

set_option maxRecDepth 108000 in
set_option maxHeartbeats 60000000 in
theorem digit_unique (solo : Bool) :
    uniqueFrom (endpointMethod solo) (digitPrior (endpointMethod solo)) = true := by
  cases solo <;> decide +kernel

def afterDigits (solo : Bool) := if solo then 116 else 164
def keyOpening (solo : Bool) := if solo then 297 else 385
def remainingKey (solo : Bool) :=
  if solo then
    [119,121,124,127,128,130,134,138,141,144,145,146,148,150,151,153,155,156,157,158,160,
   163,166,169,172,175,177,178,179,180,182,186,189,192,195,198,199,200,202,206,210,215,
   218,220,221,222,224,228,231,233,236,240,244,247,249,252,255,259,262,265,268,269,272,
   273,276,277,278,280,282,284,286,288,289,290,291,292,294]
  else
    [168,172,176,181,184,188,191,194,197,201,204,208,211,215,221,227,229,230,231,232,233,
   234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,251,252,253,255,256,
   257,258,259,260,261,263,264,265,268,270,272,275,276,278,280,282,284,286,288,289,290,
   291,293,295,298,302,307,311,313,315,318,322,326,331,335,339,343,347,350,352,353,354,
   356,360,363,365,366,367,368,369,371,375,378,380,381,382,383]

set_option maxRecDepth 132000 in
set_option maxHeartbeats 120000000 in
theorem digits_required (solo : Bool) :
    tracedInterval (endpointMethod solo) (afterDigits solo) (keyOpening solo)
      (remainingKey solo) = true := by cases solo <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
