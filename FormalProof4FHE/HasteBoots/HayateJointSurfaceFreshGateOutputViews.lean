module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateOutputSingle

@[expose] public section
/-! Recover the individual row addresses returned by accumulator_slices. -/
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
def ViewRows (d : Nat) (m : Heap) (p : Addr) (rs : List Datum) :=
  ∃ views, m (.localSlot d) = .vector views ∧ asSlices p 0 rs = some views

theorem ViewRows.kept (data : ViewRows d mem ptr rows)
    (held : SavedSlots keep mem after) (live : d ∈ keep) :
    ViewRows d after ptr rows := by
  obtain ⟨vs,read,slices⟩ := data
  exact ⟨vs,(held.slot_eq live).trans read,slices⟩

theorem collected_views (load : ptr.load mem = some (.vector rows))
    (reply : Parents.accumulatorSlices mem [.pointer ptr (some rows.length)] = some ans)
    (slot : after (.localSlot d) = ans.value) :
    ViewRows d after ptr rows := by
  simp only [Parents.accumulatorSlices,Addr.load,load,Option.bind_eq_bind,Option.bind_some,
    Datum.elements,le_refl,ite_true,List.take_length] at reply
  obtain ⟨vs,slices,eq⟩ := Option.bind_eq_some_iff.mp reply
  cases eq
  exact ⟨vs,slot,slices⟩

theorem receive_views (tr : Transition lib i j mem after) (slices : Slicing lib)
    (method : Parents.sliceFn i j = some 205) (pc : producer i j = some (d,205))
    (one : Parents.unary i j = true) (arg : carries i j 0 target = true)
    (ref : mem (.localSlot idx) = .pointer ptr (some rows.length))
    (safe : apart i j 0 1 idx target = true)
    (instruction : (source i j).map (fun b => (b.body.drop 0).take 1) =
      some [reborrow idx target sTy rTy mTy tTy])
    (quiet : keeps keep i j = true)
    (src : ∀ m, SavedSlots keep mem m → ptr.load m = some (.vector rows)) :
    ViewRows d after ptr rows := by
  obtain ⟨t,answer,saved,reply,eq⟩ := slice_received tr slices method pc one arg
    (fun _ locals => locals.slice ref safe instruction) quiet
  exact collected_views (src t saved) reply eq

def relayLocal (pre : Bool) (offset : Nat) := (if pre then 730 else 578) + offset
def outputAddress (pre : Bool) : Addr := .root (.localSlot (outputSlot pre))

def rowHead (pre : Bool) := if pre then 524 else 373
def maskHead (pre : Bool) := if pre then 528 else 377
def maskLast (pre : Bool) := if pre then 532 else 381
def relayProof (pre : Bool) (p : Addr) := p.field (.adt (relayTag pre) none) 3

theorem relay_vector (pre : Bool) (load : ptr.load mem = some (.vector rows))
    (ref : mem (.localSlot 4) = .pointer addr none)
    (source₀ : ptr = relayProof pre addr)
    (tr : Transition lib (relayMethod pre) (outputStart pre) mem after) (slices : Slicing lib)
    (out : OuterAddr ptr) :
    after (.localSlot (relayLocal pre 2)) = .pointer ptr (some rows.length) := by
  apply vec_received (target := relayLocal pre 3) (keep := []) (decl := 178) tr slices
    (by cases pre <;> rfl) (by decide) (by cases pre <;> rfl)
    (by cases pre <;> rfl) (by cases pre <;> rfl) _ (by cases pre <;> rfl)
  · exact fun _ held => (held.load out).trans load
  intro m ops
  subst ptr
  apply ops.extract (lo := 5) (len := 2) ref (by cases pre <;> rfl)
  intro m h
  rw [←overwrite h]
  cases pre <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
