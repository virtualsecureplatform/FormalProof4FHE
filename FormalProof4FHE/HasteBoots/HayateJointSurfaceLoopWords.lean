module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopBranches

@[expose] public section
/-! Execute the released usize comparisons on the actual slot values, including wrapping digit arithmetic. -/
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

/-- The result of a branch-local calculation in its actual release
block. No imported function may intervene in this block. -/
def signal (i j dest : Nat) (mem : Heap) : Option Nat := do
  let b ← source i j
  if quiet b.exit then
    return observe (← localSteps b.body mem) dest
  else none

theorem quiet_frame (pass : Observed h i j x mem exit current y event)
    (pure : quiet exit = true) : current = mem := by
  cases pass
  · rfl
  contradiction

theorem actual (ok : p.Valid h cleanup i) (pcEq : p.number = j)
    (computed : signal i j d p.mem = some n) : observe p.current d = n := by
  rw [←pcEq,signal,ok.hit] at computed
  simp only [Option.bind_eq_bind,Option.bind_some] at computed
  split at computed
  · rename_i no
    rw [quiet_frame ok.called no]
    simpa only [ok.localRun,Option.bind_some,pure,Option.some.injEq] using computed
  contradiction

def Word (mem : Heap) (slot value : Nat) :=
  mem (.localSlot slot) = .bits value ∧ value < 2^64

def storeBits (mem : Heap) (d n : Nat) := replace mem (.localSlot d) (.bits n)

theorem Word.store (h : Word mem d n) : storeBits mem d n = mem := by
  funext slot
  by_cases eq : slot = .localSlot d
  · subst slot
    exact (root_eq ..).trans h.1.symm
  exact away eq

def unequal (a b : Nat) :=
  (HayateRustWordEval.flag (BitVec.ofNat 64 a != BitVec.ofNat 64 b)).toNat

theorem same_value {l r : Nat} (lo : l < 2^64) (hi : r < 2^64)
    (equal : unequal l r = 0) : l = r := by
  have bv : BitVec.ofNat 64 l = BitVec.ofNat 64 r := by
    by_contra diff
    rw [unequal,bne_iff_ne.mpr diff] at equal
    contradiction
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi] using congrArg BitVec.toNat bv

theorem main_compare (digits : Word mem 68 8) (row : Word mem 101 n) :
    signal fused.id 93 100 mem = some (unequal n 17) := by
  rw [←digits.store,←row.store]
  rfl

theorem key_compare (digits : Word mem 47 13) (row : Word mem 129 n) :
    signal keyBatch.id 133 128 mem = some (unequal n 14) := by
  rw [←digits.store,←row.store]
  rfl

theorem main_carry (first : Word mem 87 k) (row : Word mem 118 n) :
    signal fused.id 122 117 mem = some (unequal n k) := by
  rw [←first.store,←row.store]
  rfl

theorem side_carry (first : Word mem 93 k) (row : Word mem 137 n) :
    signal keyBatch.id 149 136 mem = some (unequal n k) := by
  rw [←first.store,←row.store]
  rfl

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
