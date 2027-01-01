module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsHandoff

@[expose] public section
/-! Track the public setup and the original proof allocation across frame entry. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model)
open HayateRustRun (Run Effects)
open HayateRustAccepted (Surface)
open HayateRustUllbc
open HayateRustUllbcProjection (Code Hook compile statements terminator)
open HayateRustUllbcValidation (blockOK table hookOK endOK)
open HayateRustMir (Block Register SiteRef)
open HayateRustOperands (Normal)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 42000
set_option exponentiation.threshold 1024

namespace MachineCode
variable {α S : Type} {i j : Nat} {raw : BasicBlock} {b : Block} {m : Model α} {fx : Effects α S}
    {a : Call α} {s : Surface} {x y : S}
open HayateRustUllbcHeap (Datum Heap Address Root operand read)
open HayateRustUllbcCall (Function Request Reply prepare resolve)
open HayateRustUllbcEffects (effects Change)
open HayateRustUllbcStore (write replace store root_eq)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcEval (tagOrBits unsigned)
open HayateRustUllbcExit (Dispose)
variable {k d n u fuel depth : Nat} {inv : Invocation} {req : Request} {ref : SiteRef}
    {mem tail post after : Heap} {v val : Datum} {xs : List Datum} {ans : Reply}
    {cleanup : Dispose} {pc : Option Nat} {op : ResultOp}
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcStore (rebuild away)
variable {slot : Root} {r : Register} {ptr : HayateRustUllbcHeap.Address} {src : Place} {arg : HayateRustUllbc.Operand}
    {args : List HayateRustUllbc.Operand} {tag : Nat} {rhs : HayateRustUllbc.Value} {st : HayateRustUllbc.Step} {ss : List HayateRustUllbc.Step}
open HayateRustUllbcRvalue (borrow aggregate)
open HayateRustUllbcHeap (address)
variable {x₀ x₁ : HayateRustUllbc.Operand} {expr : BinOp} {form : Aggregate} {cv : Cast}
open HayateRustMir (Statement Instruction Tick Steps Workers)
open HayateRustUllbcProjection (assignment lower)
variable {D : Type} {mark : D} {hook : Hook} {last : Bool} {stmt : Statement}
open HayateRustUllbcEffects (destination follow)
open HayateRustUllbcExit (leave readBits drop choose)
open HayateRustMir (Arm Method Terminator Exit markers)
open HayateRustJumps (Jump)
variable {code : Method} {term : Terminator} {exit : End} {cond : HayateRustUllbc.Operand}
    {ts us : List (Tick D)} {cs : List Change} {c : Change} {before : Heap}
open HayateRustUllbcResult (Payload transform)
open HayateRustMir (Callee Poll)
open HayateRustUllbcProjection (regular callee)
variable {f : Payload} {id : Nat} {input : Datum} {rest : List Datum}
variable {lib : Imports S} {h : Handler S} {child : Child S} {current updated resultHeap : Heap}
    {z : S} {meth : Callee}
variable {p p' : Passage S} {ps qs : List (Passage S)} {event : Option Receipt}
    {receipt : Receipt} {gas : Nat}
variable {flag : Bool} {data : D}
open HayateRustOperands (Journal Execute Executes Invoke)
open HayateRustRun (Line)
open HayateRustMir (events)
variable {reg reg' reg'' : Journal α} {instr instr' : List (Tick (HayateRustRun.Span α S))}
    {invoke₁ invoke₂ : Invoke α S} {base : S} {log : List (Line α S)}
    {action : Call α}
variable {view : View α S}
open HayateRustCalls (Guard)
namespace Blocks
open HayateRustOperands (Dispatch Ready evaluate)
variable {pick : Decode α S} {entry : Input α S}
namespace Parents
open Loop Loop.Wiring Loop.Wiring.Prelude
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcRelocate (value push)
variable {m₀ m₁ m₂ m₃ : Heap} {a₀ a₁ : Addr} {ev : Receipt} {P : Nat → Heap → Prop}
    {keep : List Nat} {pcs : List Nat}
open HayateRustUllbcEffects (base store_away)
open Scratch (unchanged take_kept writable operation direct prepared_kept write_kept)
variable {fn : Target} {scope : Nat → Bool} {pre : List Nat}
variable {a₂ a₃ : Addr} {ℓ : Nat} {packet : Datum}
open HayateRustUllbcRelocate renaming address → migrate

def switchAddress (a : Addr) := a.field (.adt 21 none) 2

structure Configuration (mem : Heap) (a : Addr) : Prop where
  outside : Wiring.Outer a
  main : (rotationConfig a).load mem = some mainConfig
  switching : (switchingConfig (switchAddress a)).load mem = some keyConfig

theorem outer_push (a : Addr) : Wiring.Outer (migrate push a) := by
  induction a with
  | root r => cases r <;> intro d <;> simp [migrate,push,HayateRustUllbcEffects.base]
  | staticText => intro d;exact nofun
  | field _ _ _ ih | element _ _ ih | metadata _ ih | slice _ _ ih => exact ih

theorem Configuration.enter (cfg : Configuration mem a₀) (copy : ambient i mem after) :
    Configuration after (migrate push a₀) :=
  ⟨outer_push _,copy.load (a₀ := rotationConfig a₀) cfg.outside cfg.main,
    copy.load (a₀ := switchingConfig (switchAddress a₀)) cfg.outside cfg.switching⟩

def atCell (ℓ : Nat) := Addr.root (.allocation ℓ)

def versioned (s : Surface) (ℓ : Nat) : Addr :=
  if s = .wired17 then bundleAddress 15 (atCell ℓ) else atCell ℓ

def rotation (s : Surface) (ℓ : Nat) : Addr :=
  match s with
  | .direct16 => bundleAddress 6 (atCell ℓ)
  | .batch16 => bundleAddress 12 (atCell ℓ)
  | .nand17 | .wired17 => bundleAddress 13 (versioned s ℓ)

def tagFor (s : Surface) : Nat :=
  match s with
  | .direct16 => 30
  | .batch16 => 45
  | .nand17 | .wired17 => 46

def switching (s : Surface) (ℓ : Nat) :=
  Addr.field (rotation s ℓ) (.adt (tagFor s) none) (HayateRustRoles.keySlot s.kind)

theorem versioned_push (s : Surface) (ℓ : Nat) :
    migrate push (versioned s ℓ) = versioned s (2*ℓ+1) := by cases s <;> rfl

theorem rotation_push (s : Surface) (ℓ : Nat) :
    migrate push (rotation s ℓ) = rotation s (2*ℓ+1) := by cases s <;> rfl

theorem switching_push (s : Surface) (ℓ : Nat) :
    migrate push (switching s ℓ) = switching s (2*ℓ+1) := by cases s <;> rfl

def Refers (packet : Datum) (path : Nat → Addr) (mem : Heap) (ptr : Datum) :=
  ∃ ℓ, mem (.allocation ℓ) = packet ∧ ptr = .pointer (path ℓ) none

def Named (s : Surface) (packet : Datum) (left : Bool) :=
  Refers packet (if left then rotation s else switching s)

structure InputKey (packet : Datum) (path : Nat → Addr) (mem : Heap) : Prop where
  setup : ∃ a, mem (.localSlot 2) = .pointer a none ∧ Configuration mem (mainAddress a)
  proof : Refers packet path mem (mem (.localSlot 4))

structure Main (packet : Datum) (s : Surface) (mem : Heap) : Prop where
  setup : ∃ a, mem (.localSlot 2) = .pointer a none ∧ Configuration mem a
  proof : Refers packet (rotation s) mem (mem (.localSlot 4))

abbrev Switched (packet : Datum) (s : Surface) (k : Nat) (mem : Heap) :=
  SwitchStart (Named s packet false) k mem

theorem Main.arguments (ok : Main packet s mem) :
    RotationStart (Named s packet true) mem := by
  obtain ⟨a,ptr,cfg⟩ := ok.setup
  exact ⟨ok.proof,a,ptr,cfg.outside,cfg.main⟩

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
