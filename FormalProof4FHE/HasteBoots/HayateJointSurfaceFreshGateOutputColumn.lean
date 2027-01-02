module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateOutputRead

@[expose] public section
/-! Record the loaded contents of switch arguments across the two calls. -/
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
def inputMode (solo : Bool) : ColumnMode := if solo then .vector else .nested
def scalarMode (solo : Bool) : ColumnMode := if solo then .word else .vector

def HeaderData.outMasks (f : HeaderData) (solo : Bool) :=
  if solo then f.masks.headD .vacant else Datum.vector f.masks

def HeaderData.outBodies (f : HeaderData) (solo : Bool) :=
  if solo then f.bodies.headD .vacant else Datum.vector f.bodies

def hasColumnShape : ColumnMode → Datum → Prop
  | .word, r => ∃ x, r = linkCell x
  | _, r => ∃ p n, r = .pointer p (some n)

structure IncomingColumn (mode : ColumnMode) (m : Heap) (d : Nat) (v : Datum) : Prop where
  typed : hasColumnShape mode (m (.localSlot d))
  fixed : value push v = v
  load : ∀ t, SavedSlots [] m t → readColumn mode t (m (.localSlot d)) = some v

structure CipherColumns (solo : Bool) (m : Heap) (g : HeaderData) : Prop where
  acc : IncomingColumn (inputMode solo) m 4 (g.ends solo)
  masks : IncomingColumn (inputMode solo) m 5 (g.outMasks solo)
  bodies : IncomingColumn (scalarMode solo) m 6 (g.outBodies solo)

theorem IncomingColumn.entered (copy : Mirror mem after)
    (slot : after (.localSlot d) = value push ref₀)
    (shape : hasColumnShape mode ref₀)
    (read : readColumn mode mem ref₀ = some tgt) (fix₀ : value push tgt = tgt) :
    IncomingColumn mode after d tgt := by
  refine ⟨?_,fix₀,?_⟩
  · rw [slot]
    cases mode with
    | word =>
      obtain ⟨x,rfl⟩ := shape
      exact ⟨x,rfl⟩
    | vector | nested =>
      obtain ⟨p,n,rfl⟩ := shape
      exact ⟨migrate push p,n,rfl⟩
  intro t saved
  rw [slot,column_relocate (mirror_kept copy saved) read,fix₀]

theorem IncomingColumn.renew (src : IncomingColumn mode mem d tgt)
    (copy : ambient i mem after)
    (slot : after (.localSlot d) = value push (mem (.localSlot d))) :
    IncomingColumn mode after d tgt := by
  obtain ⟨m,ys,held,rfl⟩ := copy
  exact .entered (mirror i m ys) slot src.typed (src.load m held) src.fixed

theorem IncomingColumn.kept (src : IncomingColumn mode mem d tgt)
    (held : SavedSlots keep mem after) (live : d ∈ keep) :
    IncomingColumn mode after d tgt := by
  have eq := held.slot_eq live
  refine ⟨eq.symm ▸ src.typed,src.fixed,?_⟩
  intro t saved
  rw [eq]
  exact src.load _ ((held.thin (by simp)).trans saved)

theorem CipherColumns.kept (src : CipherColumns solo mem fields₀)
    (held : SavedSlots [4,5,6] mem after) :
    CipherColumns solo after fields₀ :=
  ⟨src.acc.kept held (by decide),src.masks.kept held (by decide),
    src.bodies.kept held (by decide)⟩

theorem IncomingColumn.moved (src : IncomingColumn mode mem d tgt)
    (ops : Locals i j mem mid) (apart₀ : apart i j off 1 d idx = true)
    (read : ∀ (m : Heap) r, hasColumnShape mode r → m (.localSlot d) = r →
      readPart i j off 1 idx m = some r) :
    mid (.localSlot idx) = mem (.localSlot d) :=
  ops.extract (v := mem (.localSlot d)) rfl apart₀ (fun m => read m _ src.typed)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
