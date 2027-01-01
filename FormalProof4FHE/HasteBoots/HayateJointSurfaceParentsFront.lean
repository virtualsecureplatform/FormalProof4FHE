module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsAdvance

@[expose] public section
/-! Derive rotation inputs from the real public API and successful private calls. -/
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

structure Seed (s : Surface) (n : Nat) (mem : Heap) (packet : Datum) (k : Nat) : Prop where
  size : n = k
  setup : Configuration (Port.entered s n mem) (mainAddress (atCell 7))
  data : Port.entered s n mem (.allocation 15) = packet

structure Front (s : Surface) (packet : Datum) (k i : Nat) (mem : Heap) : Prop where
  firstDirect : i ≠ 31
  firstBatch : i ≠ 32
  firstPrefix : i ≠ 33
  firstWired : i ≠ 34
  single : i = 0 → s = .direct16 ∧ InputKey packet atCell mem
  batch : i = 1 → s = .batch16 ∧ InputKey packet atCell mem ∧ GateSlice k mem 3
  wired : i = 2 → s = .wired17 ∧ InputKey packet atCell mem
  nand : i = 3 → PrefixSurface s ∧ InputKey packet (versioned s) mem
  general : i = 4 → PrefixSurface s ∧ InputKey packet (versioned s) mem
  direct : i = 5 → s = .direct16 ∧ Main packet s mem
  fused : i = 6 → s = .batch16 ∧ Main packet s mem ∧ GateSlice k mem 3
  prefixed : i = 7 → PrefixSurface s ∧ Main packet s mem

theorem Seed.front (start : Seed s n mem packet k) :
    Front s packet k s.id (Port.entered s n mem) := by
  obtain ⟨rfl,cfg,cell⟩ := start
  have initial : InputKey packet atCell (Port.entered s n mem) :=
    ⟨⟨atCell 7,by cases s <;> rfl,cfg⟩,15,cell,by cases s <;> rfl⟩
  cases s <;> constructor <;> intro h <;> try contradiction
  · exact ⟨rfl,initial⟩
  · exact ⟨rfl,initial,atCell 11,rfl⟩
  · exact ⟨.inl rfl,initial⟩
  exact ⟨rfl,initial⟩

theorem Front.next {callee : Nat}
    (prev : Front s packet k i mem) (admissible : allowed i j callee = true)
    (call : Nested lib i j callee mem after) (safe : Foreign lib)
    (fixed : value push packet = packet) : Front s packet k callee after := by
  constructor
  · rintro rfl
    contradiction
  · rintro rfl
    contradiction
  · rintro rfl
    contradiction
  · rintro rfl
    contradiction
  · rintro rfl
    exact (prev.firstDirect (beq_iff_eq.mp admissible)).elim
  · rintro rfl
    exact (prev.firstBatch (beq_iff_eq.mp admissible)).elim
  · rintro rfl
    exact (prev.firstWired (beq_iff_eq.mp admissible)).elim
  · rintro rfl
    simp only [allowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at admissible
    rcases admissible with ⟨rfl,rfl⟩ | bad
    · obtain ⟨rfl,input⟩ := prev.wired rfl
      exact ⟨.inr rfl,input.wired call safe fixed⟩
    exact (prev.firstPrefix bad).elim
  · rintro rfl
    simp only [allowed,Bool.and_eq_true,beq_iff_eq] at admissible
    obtain ⟨rfl,rfl⟩ := admissible
    obtain ⟨variant,input⟩ := prev.nand rfl
    exact ⟨variant,input.v17 call safe fixed⟩
  · rintro rfl
    simp only [allowed,Bool.and_eq_true,beq_iff_eq] at admissible
    obtain ⟨rfl,rfl⟩ := admissible
    obtain ⟨rfl,input⟩ := prev.single rfl
    exact ⟨rfl,input.direct call safe fixed⟩
  · rintro rfl
    simp only [allowed,Bool.and_eq_true,beq_iff_eq] at admissible
    obtain ⟨rfl,rfl⟩ := admissible
    obtain ⟨rfl,input,bounds⟩ := prev.batch rfl
    exact ⟨rfl,input.batch call bounds safe fixed⟩
  rintro rfl
  simp only [allowed,Bool.and_eq_true,beq_iff_eq] at admissible
  obtain ⟨rfl,rfl⟩ := admissible
  obtain ⟨variant,input⟩ := prev.general rfl
  exact ⟨variant,input.general variant call safe fixed⟩

theorem front_of_reach (start : Seed entry.api entry.gates entry.heap packet k)
    (safe : Foreign lib) (fixed : value push packet = packet)
    (reached : Reach lib pick entry i x mem xs ans y a) :
    Front entry.api packet k i (enter i mem xs) :=
  (invariant (P := Front entry.api packet k) start.front
    (fun _ _ _ _ _ _ edge call prev => prev.next edge call safe fixed) reached).2

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
