module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceRefinement

@[expose] public section
/-! Evaluate the two-block public entries up to the verifier call, including slice metadata, moves and the relocation of all four shared references. -/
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
open HayateRustUllbcRelocate (value push)
namespace Port

/-- Four shared references in the caller's storage. The two NAND slice
parameters keep the actual length from the caller. -/
def length : Surface → Nat → Option Nat
  | .batch16,n | .nand17,n => some n
  | _,_ => none

def pointer (k : Nat) (len : Option Nat := none) : Datum :=
  .pointer (.root (.allocation k)) len

def arguments (s : Surface) (n : Nat) :=
  [pointer 0,pointer 1,pointer 2 (length s n),pointer 3]

def forwarded (s : Surface) (n : Nat) :=
  [pointer 1,pointer 3,pointer 5 (length s n),pointer 7]

def success : Reply := ⟨.data 9 (some 0) [.tuple []],[]⟩

def initial (s : Surface) (n : Nat) (mem : Heap) :=
  enter (rootId s) mem (arguments s n)

theorem rebased (s : Surface) (n : Nat) :
    (arguments s n).map (value push) = forwarded s n := rfl

theorem arity (s : Surface) : (sourceBody (rootId s)).arity = 4 ∧
    (sourceBody s.id).arity = 4 := by cases s <;> exact ⟨rfl,rfl⟩

theorem address (s : Surface) (n : Nat) (mem : Heap) (k : Nat) :
    initial s n mem (.allocation (2*k+1)) = value push (mem (.allocation k)) :=
  mirror (rootId s) mem (arguments s n) (.allocation k)

def overwritten (mem : Heap) (k : Nat) (v : Datum) :=
  replace (replace mem (.localSlot k) .vacant) (.localSlot k) v

def staging (s : Surface) (n : Nat) (mem : Heap) :=
  overwritten (overwritten (overwritten (overwritten
    (replace (initial s n mem) (.localSlot 0) .vacant)
    5 (pointer 1)) 6 (pointer 3)) 7 (pointer 5 (length s n))) 8 (pointer 7)

def moved (mem : Heap) :=
  replace (replace (replace (replace mem (.localSlot 5) .vacant)
    (.localSlot 6) .vacant) (.localSlot 7) .vacant) (.localSlot 8) .vacant

theorem restored (s : Surface) (n : Nat) (mem : Heap) :
    moved (staging s n mem) = initial s n mem := by
  funext z
  cases z with
  | localSlot d =>
    by_cases h : d ≤ 8
    · interval_cases d <;> simp only [moved,staging,overwritten,replace,Root.localSlot.injEq,
        initial,enter,(arity s).1] <;> rfl
    simp [moved,staging,overwritten,replace,show d ≠ 0 by omega,show d ≠ 5 by omega,
      show d ≠ 6 by omega,show d ≠ 7 by omega,show d ≠ 8 by omega]
  | _ => rfl

def first (s : Surface) : BasicBlock :=
  ((sourceBody (rootId s)).blocks.headD ⟨0,[],.ret⟩)

def operation (s : Surface) : Invocation :=
  match (first s).exit with
  | .call inv .. => inv
  | _ => ⟨.slot 0 0,.direct 0 "",[]⟩

def queued (s : Surface) (n : Nat) (mem : Heap) :=
  replace (overwritten (overwritten (replace (initial s n mem) (.localSlot 0) .vacant)
    5 (pointer 1)) 6 (pointer 3)) (.localSlot 7) .vacant

def loadSlice (s : Surface) (n : Nat) (mem : Heap) : Option (Datum × Heap) :=
  if n ≤ n then some (pointer 5 (some n),queued s n mem) else none

def finish (s : Surface) (n : Nat) (mem : Heap) (ty dst : Nat) : Option Heap := do
  let written ← (do
    let (v,after) ← loadSlice s n mem
    write after (.slot 7 985) v)
  localSteps [.live 8,.assign (.slot 8 dst)
    (.ref .shared (.deref (.slot 4 ty) 0) (.lit .unit 603))] written

theorem reborrow (s : Surface) (n : Nat) (mem : Heap) (ty dst : Nat)
    (len : length s n = some n) :
    finish s n mem ty dst = some (staging s n mem) := by
  rw [finish,loadSlice,ite_eq_left le_rfl,staging,len]
  cases s <;> rfl

theorem stage (s : Surface) (n : Nat) (mem : Heap) :
    localSteps (first s).body (initial s n mem) = some (staging s n mem) := by
  cases s with
  | direct16 | wired17 => rfl
  | batch16 => exact reborrow .batch16 n mem 984 986 rfl
  | nand17 => exact reborrow .nand17 n mem 1029 1030 rfl

theorem prepared (s : Surface) (n : Nat) (mem : Heap) :
    prepare (staging s n mem) (operation s) =
      some (⟨operation s,.direct (sourceBody s.id).decl,forwarded s n⟩,initial s n mem) := by
  conv => rhs; rw [←restored s n mem]
  cases s <;> rfl

end Port

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
