module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateSourceInstall

@[expose] public section
/-! Transport all three borrowed masks and every scalar of a NAND statement across a Rust frame. -/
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
theorem mirror_kept (copy : Mirror mem after) (saved : SavedSlots keep after post) :
    Mirror mem post := by
  intro loc
  refine Eq.trans ?_ (copy loc)
  cases loc with
  | global g => exact saved.globals g
  | allocation n => exact saved.allocations (2*n+1)
  | localSlot d => exact saved.allocations (2*d)

theorem gate_mirror (copy : Mirror mem after)
    (read : gateContents mem row = some obj₀) :
    gateContents after (value push row) = some (value push obj₀) := by
  unfold gateContents at read
  split at read <;> try contradiction
  rename_i la lb ra rb oa ob
  obtain ⟨a,first,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨b,middle,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨c,last,read⟩ := Option.bind_eq_some_iff.mp read
  cases read
  change gateContents after (.data 4 none [value push la,value push lb,value push ra,
    value push rb,value push oa,value push ob]) = _
  rw [gateContents,Port.relocate copy,Port.relocate copy,Port.relocate copy,
    first,middle,last]
  rfl

theorem gates_mirror (copy : Mirror mem after)
    (read : rows.mapM (gateContents mem) = some contents) :
    (rows.map (value push)).mapM (gateContents after) = some (contents.map (value push)) := by
  induction rows generalizing contents with
  | nil => cases read; rfl
  | cons h t ih =>
    rw [List.mapM_cons] at read
    obtain ⟨u,first,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨us,later,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    rw [List.map_cons,List.mapM_cons,gate_mirror copy first,Option.bind_eq_bind,
      Option.bind_some,ih later]
    rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
