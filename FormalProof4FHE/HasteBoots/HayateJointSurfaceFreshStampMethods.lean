module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampRun

@[expose] public section
/-! Specify the slice, iterator, PCS context read and vector push used by parameter_contexts. -/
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

def stampAddr (p : Addr) := p.field (.adt 1 none) 2

def stampRead : PureFn := fun m vs =>
  match vs with
  | [.pointer p none] => ((stampAddr p).load m).map (okValue 279)
  | _ => none

def stampLength : PureFn := fun _ vs => Loop.Wiring.Prelude.sliceLength vs

def stampItem (a : Addr) (i : Nat) :=
  Datum.data 484 (some 1) [.pointer (a.element i) none]

def stampEnd := Datum.data 484 (some 0) []

def stampNext (a : Addr) (i n : Nat) : Reply :=
  if i < n then
    ⟨stampItem a i,[.update (.arg 0) (iterator a n (i+1))]⟩
  else ⟨stampEnd,[]⟩

def stampAdvance (mem : Heap) : List Datum → Option Reply
  | [.pointer p none] => do
    let .tuple [.pointer addr (some n),.bits i] ← p.load mem | none
    return stampNext addr i n
  | _ => none

theorem stamp_admissible (ok : stampAdvance mem xs = some ans) :
    Cells.Admissible mem xs ans.changes := by
  unfold stampAdvance at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  cases ok
  rw [stampNext]
  split
  · exact Cells.one rfl
  exact Cells.empty

structure StampMethods (lib : Imports S) : Prop where
  length : ReadOnlyAt lib 46 0 stampLength
  reserve : ReadOnlyAt lib 46 2 emptySources
  iter : ReadOnlyAt lib 46 4 iterSlice
  advance : ∀ x mem req ans y, lib.foreign 46 9 x mem req = some (ans,y) →
    stampAdvance mem req.values = some ans
  context : ReadOnlyAt lib 46 12 stampRead
  append : ∀ x mem req ans y, lib.foreign 46 16 x mem req = some (ans,y) →
    pushSources mem req.values = some ans

def StampSlice (mem : Heap) (p : Addr) (ts : List Digest) :=
  Loop.Wiring.Outer p ∧ ∀ i c, ts[i]? = some c → ∃ ptr, Loop.Wiring.Outer ptr ∧
    (p.element i).load mem = some (.pointer ptr none) ∧ (stampAddr ptr).load mem = some (stampCell c)

theorem StampSlice.kept (stored : StampSlice mem addr ts) (kept : Loop.Wiring.Kept keep mem after) :
    StampSlice after addr ts := by
  refine ⟨stored.1,?_⟩
  intro i c found
  obtain ⟨p,out,read,stamp⟩ := stored.2 _ _ found
  exact ⟨p,out,(kept.load (a₀ := addr.element i) stored.1).trans read,(kept.load (a₀ := stampAddr p) out).trans stamp⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
