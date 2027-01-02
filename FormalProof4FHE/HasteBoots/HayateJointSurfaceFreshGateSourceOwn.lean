module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateSourceHandoff

@[expose] public section
/-! Connect the verified borrowed inputs to the statement collection service at each entry. -/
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
def OwnInputs (cells rows : List Datum) : Entry → Prop
  | .direct16 => ∃ cell obj, cells = [cell] ∧ ownGate cell = some obj ∧ rows = [obj]
  | .batch => cells.mapM ownGate = some rows
  | .general17 => cells = rows

theorem own_copies (read : rs₀.mapM (gateContents mem) = some cells)
    (own : cells.mapM ownGate = some rows) :
    rs₀.mapM (copyGate mem) = some rows := by
  induction rs₀ generalizing cells rows with
  | nil => cases read; exact own
  | cons h t ih =>
    rw [List.mapM_cons] at read
    obtain ⟨cell,first,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨cs,tail,read⟩ := Option.bind_eq_some_iff.mp read
    cases read
    rw [List.mapM_cons] at own
    obtain ⟨v,got,own⟩ := Option.bind_eq_some_iff.mp own
    obtain ⟨vs,later,own⟩ := Option.bind_eq_some_iff.mp own
    cases own
    have eq : copyGate mem h = some v := by rw [copyGate,first,Option.bind_some,got]
    rw [List.mapM_cons,eq,Option.bind_eq_bind,Option.bind_some,ih tail later]
    rfl

theorem GateArgument.ready (stored : GateArgument v mem k cells) (own : OwnInputs cells rows v) :
    ReadyGates v mem rows := by
  obtain ⟨ptr,arg,read⟩ := stored
  refine ⟨ptr,k,arg,?_⟩
  intro m xs held ref
  have atCall := read _ held
  rw [collectGates,ref,Option.bind_eq_bind,Option.bind_some]
  cases v with
  | direct16 =>
    obtain ⟨cell,obj,rfl,map,rfl⟩ := own
    obtain ⟨r,u,load,row,e⟩ := atCall
    cases e
    simp only [load,Option.bind_some,copyGate,row,map]
    rfl
  | batch =>
    obtain ⟨rs,load,raw⟩ := atCall
    simp only [load,Option.bind_some,own_copies raw own]
    rfl
  | general17 =>
    rw [GateValuesAt] at atCall
    cases own
    rw [atCall]
    rfl

theorem entered_gates (initial : GateValuesAt mem (Port.pointer 2 (Port.length api k)) cells v)
    (fixed : GatesFixed cells) (size : Port.length api k = gateReference v k) :
    GateArgument v (Port.entered api k mem) k cells := by
  have next := initial.enter (mirror (rootId api) mem (Port.arguments api k)) fixed
  rw [size] at next
  refine GateArgument.mirrored (ptr := atCell 5) next
    (mirror api.id (Port.initial api k mem) (Port.forwarded api k)) fixed ?_
  rw [←size]
  cases api <;> rfl

theorem OwnInputs.present (own : OwnInputs cells rows v) :
    (ownedGates v rows).present = some (ownedGates v rows) := by
  cases v with
  | direct16 =>
    obtain ⟨_,_,_,held,rfl⟩ := own
    unfold ownGate at held
    split at held <;> cases held
    rfl
  | batch | general17 => rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
