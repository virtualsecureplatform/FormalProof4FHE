module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateSourceAdaptView

@[expose] public section
/-! Check that the next frame’s borrowed slice refers to the returned vector in local 6. -/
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
open HayateRustUllbcMirror (Mirror)
open Parents (atCell)
variable {row obj₀ : Datum} {contents : List Datum}
variable {wire : Bool} {response : Conversion} {outputs : List Datum}
    {program : Datum} {vals₀ : List Datum}
def BorrowedResult (mem after : Heap) (rows : List Datum) :=
  ∃ m, SavedSlots [] mem m ∧ m (.localSlot 6) = .vector rows ∧ Mirror m after ∧
    after (.localSlot 3) = .pointer (atCell 12) (some rows.length)

theorem borrow_result (wire : Bool) (safe : Foreign lib) (adapts : Adapts lib ad)
    (control : Walk lib (adapterId wire) [branchPc wire,inspectPc wire,extractPc wire] mem m₀)
    (loan : Transition lib (adapterId wire) (viewPC wire) m₀ mid)
    (sent : Sends (adapterId wire) (forwardPC wire) (forwardedTo wire) mid after)
    (result : mem (.localSlot 8) = response.result (resultDecl wire)) :
    ∃ rows, response = .ok rows ∧ BorrowedResult mem after rows := by
  obtain ⟨rows,ok,held⟩ := conversion_success wire control result
  have saved := walk_kept (keep := []) control safe (by cases wire <;> decide +kernel)
  have view := loan_result wire adapts loan held
  have intact := retain (keep := [6]) loan safe (by cases wire <;> decide +kernel)
  obtain ⟨m,t,ys,ops,last,out,args⟩ := sent.unpack (keep := [6]) (by cases wire <;> rfl)
  have arg₀ := forwarded_loan wire ops view
  have enter₀ := (args 2 (forwardSlot wire) (by cases wire <;> rfl)).trans
    (congrArg (value push) arg₀)
  have kept := intact.trans last
  exact ⟨rows,ok,t,saved.trans (kept.thin (by simp)),(kept.slot_eq (by decide)).trans held,
    by rw [out]; exact mirror _ _ _,enter₀⟩

theorem borrowed_data (stored : mem (.localSlot 6) = .vector rows) :
    Port.load mem (.pointer (.root (.localSlot 6)) (some rows.length)) = some (.array rows) := by
  simp only [Port.load,Datum.target,Option.bind_eq_bind,Option.bind_some,Addr.load,
    stored,Datum.present,Datum.elements,ite_true,le_refl,List.take_length]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
