module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopSwitching

@[expose] public section
/-! Recover the range, row and fixed comparator inputs from the two entry states. -/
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
namespace Loop
variable {target src dst : Nat}
variable {dgm : Diagram} {reqs : Demand}
open HayateRustMir (Destinations)

namespace Wiring
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {keep : List Nat} {m₀ m₁ m₂ : Heap}

namespace Scratch
open HayateRustUllbc (Operand)
variable {ty : Nat}

theorem RotationEntry.inputs (init : RotationEntry a ps) (path : Path fused.id ps) :
    Inputs fused.id a ps := by
  intro pre p rest eq
  have top : fused.id < count := by decide
  obtain ⟨h,cleanup,ok⟩ := (path.trace top).valid eq
  let n := indexAt (countWith fused.id) pre
  have seen : At fused.id ps p.number n p.mem := ⟨pre,p,rest,eq,rfl,rfl,rfl⟩
  have state := init.closed.result path top seen
  constructor
  · by_cases at93 : p.number = 93
    · rw [at93] at state ⊢
      have data : rotRow a n p.mem := state
      obtain ⟨_,_,db⟩ := data.1.1.1
      exact db.digits
    by_cases at107 : p.number = 107
    · rw [at107] at state ⊢
      have data : rotRow a n p.mem := state
      obtain ⟨_,_,db⟩ := data.1.1.1
      exact db.ring
    by_cases at122 : p.number = 122
    · rw [at122] at state ⊢
      have data : rotRow a n p.mem := state
      exact data.1.1.2
    simp only [fixedAt,fused.id]
    split <;> first | contradiction | exact True.intro
  intro r ev
  by_cases at85 : p.number = 85
  · rw [at85] at state ⊢
    have data : rotCarry a n p.mem := state
    exact range_arguments (it := 94) (keep := rotFixed) fused_next ok at85 ev data.2
  by_cases at90 : p.number = 90
  · rw [at90] at state ⊢
    have data : rotRow a n p.mem ∧ RowRef p.mem 103 ((rotCols a).get n).len := state
    exact data.2.arguments (keep := rotBody) fused_coLen ok at90 ev
  by_cases at103 : p.number = 103
  · rw [at103] at state ⊢
    have data : rotRow a n p.mem ∧ RowRef p.mem 112 ((rotAcc a).get n).len := state
    exact data.2.arguments (keep := rotBody) fused_fiLen ok at103 ev
  by_cases at119 : p.number = 119
  · rw [at119] at state ⊢
    have data : rotRow a n p.mem ∧ RowRef p.mem 120 ((borrows a).get n).len := state
    exact data.2.arguments (keep := rotBody) fused_brLen ok at119 ev
  simp only [operandsAt,fused.id]
  split <;> first | contradiction | exact True.intro

theorem SwitchEntry.inputs (init : SwitchEntry a ps) (path : Path keyBatch.id ps) :
    Inputs keyBatch.id a ps := by
  intro pre p rest eq
  have top : keyBatch.id < count := by decide
  obtain ⟨h,cleanup,ok⟩ := (path.trace top).valid eq
  let n := indexAt (countWith keyBatch.id) pre
  have seen : At keyBatch.id ps p.number n p.mem := ⟨pre,p,rest,eq,rfl,rfl,rfl⟩
  have state := init.closed.result path top seen
  constructor
  · by_cases at133 : p.number = 133
    · rw [at133] at state ⊢
      have data : keyRow a n p.mem := state
      obtain ⟨_,db⟩ := data.1.1.1
      exact db.digits
    by_cases at149 : p.number = 149
    · rw [at149] at state ⊢
      have data : keyRow a n p.mem := state
      exact data.1.1.2
    simp only [fixedAt,keyBatch.id]
    split <;> first | contradiction | exact True.intro
  intro r ev
  by_cases at94 : p.number = 94
  · rw [at94] at state ⊢
    have data : keyCarry a n p.mem := state
    exact range_arguments (it := 100) (keep := keyFixed) keyBatch_next ok at94 ev data.2
  by_cases at129 : p.number = 129
  · rw [at129] at state ⊢
    have data : keyRow a n p.mem ∧ RowRef p.mem 131 ((keyCols a).get n).len := state
    exact data.2.arguments (keep := keyBody) keyBatch_coLen ok at129 ev
  by_cases at144 : p.number = 144
  · rw [at144] at state ⊢
    have data : keyRow a n p.mem ∧ RowRef p.mem 139 ((keyBorrow a).get n).len := state
    exact data.2.arguments (keep := keyBody) keyBatch_brLen ok at144 ev
  simp only [operandsAt,keyBatch.id]
  split <;> first | contradiction | exact True.intro

end Scratch

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
