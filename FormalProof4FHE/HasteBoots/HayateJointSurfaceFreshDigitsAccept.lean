module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitsVerify

@[expose] public section
/-! Show that the caller cannot continue to the product or folding checks after a digit error. -/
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
def digitBranch (solo : Bool) := if solo then 112 else 156
def digitTag (solo : Bool) := if solo then 113 else 158
def digitContinue (solo : Bool) := if solo then 114 else 161
def digitFlowSlot (solo : Bool) := if solo then 136 else 257

def digitFailure :=
  Datum.data 585 (some 1) [.data 583 (some 1) [.data 183 none [.tuple []]]]

theorem digit_error
    (bad : mem (.localSlot (testSlot solo)) = digitReply false)
    (branch : Transition lib (endpointMethod solo) (digitBranch solo) mem m₁)
    (tag : Transition lib (endpointMethod solo) (digitTag solo) m₁ m₂)
    (next : Transition lib (endpointMethod solo) (digitContinue solo) m₂ after) : False := by
  have err : m₁ (.localSlot (digitFlowSlot solo)) = digitFailure := by
    apply branch.observed
    intro x fuel depth
    rw [←overwrite bad]
    cases solo <;> rfl
  have flow : m₂ (.localSlot (digitFlowSlot solo)) = digitFailure := by
    apply tag.observed
    intro x fuel depth
    rw [←overwrite err]
    cases solo <;> rfl
  obtain ⟨p,_,_,valid,pc,rfl,_⟩ := next
  have exec : (source (endpointMethod solo) (digitContinue solo)).bind
      (fun b => localSteps b.body p.mem) = some p.middle := by
    rw [←pc,valid.hit,Option.bind_some,valid.localRun]
  rw [←overwrite flow] at exec
  have no : (source (endpointMethod solo) (digitContinue solo)).bind
      (fun b => localSteps b.body (replace p.mem (.localSlot (digitFlowSlot solo))
        digitFailure)) = none := by cases solo <;> rfl
  rw [no] at exec
  contradiction

def inputTail (solo : Bool) :=
  [digitRowsPC solo,testPC solo,digitBranch solo,digitTag solo,digitContinue solo]

theorem HasQueries.accept (full : HasQueries solo mem tab qs)
    (src : KeyPacket api packet mem) (shape : solo = singleGate api.kind)
    (data : InHeaderPacket packet (digitAddr api) (.vector digits)) (methods : InputChecks lib test)
    (path : Walk lib (endpointMethod solo) (inputTail solo) mem after) :
    test solo tab (.vector qs) (.vector digits) = some true := by
  obtain ⟨_,first,path⟩ := path.uncons
  obtain ⟨_,second,path⟩ := path.uncons
  obtain ⟨_,branch,path⟩ := path.uncons
  obtain ⟨_,tag,last⟩ := path.uncons
  have args := src.read_digits shape data methods full first
  obtain ⟨b,done,reply⟩ := args.reply methods second
  cases b
  · exact (digit_error reply branch tag last.single).elim
  exact done

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
