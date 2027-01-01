module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopTrace

@[expose] public section
/-! Read individual Rust rows and entire slices from a common matrix representation. -/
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

open HayateRustCalls (Value)
variable {data : Value α} {fn : Nat} {rows : List (List Datum)}

/-- Representation relation for a borrowed vector of vectors. It compares
only row lengths. No condition on commitments or field values is required. -/
def Matrix (mem : Heap) (addr : Addr) (data : Value α) :=
  Outer addr ∧ ∃ rows : List (List Datum),
    addr.load mem = some (.vector (rows.map Datum.vector)) ∧
    rows.map List.length = StdLib.sizes data

def Row (mem : Heap) (addr : Addr) (n : Nat) :=
  Outer addr ∧ ∃ row, addr.load mem = some (.vector row) ∧ row.length = n

theorem Matrix.kept (mat : Matrix mem a₀ data) (h : Kept keep mem after) :
    Matrix after a₀ data := by
  obtain ⟨o,rows,read,widths⟩ := mat
  exact ⟨o,rows,(h.load o).trans read,widths⟩

theorem Row.kept (row : Row mem a₀ n) (h : Kept keep mem after) : Row after a₀ n := by
  obtain ⟨o,xs,read,width⟩ := row
  exact ⟨o,xs,(h.load o).trans read,width⟩

theorem count_rows (widths : rows.map List.length = StdLib.sizes data) :
    rows.length = data.len := by
  simpa only [List.length_map,StdLib.sizes,List.length_range] using congrArg List.length widths

theorem size_row (widths : rows.map List.length = StdLib.sizes data) (lt : n < rows.length) :
    rows[n].length = (data.get n).len := by
  have lt' : n < (List.range data.len).length := by rwa [List.length_range,←count_rows widths]
  have eq := congrArg (fun l : List Nat => l[n]?) widths
  simpa only [StdLib.sizes,List.getElem?_map,List.getElem?_eq_getElem lt,
    List.getElem?_eq_getElem lt',Option.map_some,List.getElem_range,Option.some.injEq] using eq

theorem Matrix.row (mat : Matrix mem a₀ data) (lt : n < data.len) :
    Row mem (.element a₀ n) (data.get n).len := by
  obtain ⟨o,rows,read,widths⟩ := mat
  rw [←count_rows widths] at lt
  refine ⟨o,rows[n],?_,size_row widths lt⟩
  simp only [Addr.load,read,Option.bind_eq_bind,Option.bind_some,Datum.elements,
    List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some]
  rfl

theorem vector_sizes (rows : List (List Datum)) :
    (rows.map Datum.vector).mapM StdLib.vectorSize = some (rows.map List.length) := by
  induction rows with
  | nil => rfl
  | cons _ _ ih => simp [List.mapM_cons,StdLib.vectorSize,ih]

theorem Matrix.slice (mat : Matrix mem a₀ data) :
    ∃ rows, (Addr.slice a₀ data.len).load mem = some (.array rows) ∧
      rows.mapM StdLib.vectorSize = some (StdLib.sizes data) := by
  obtain ⟨o,rows,read,widths⟩ := mat
  refine ⟨rows.map Datum.vector,?_,(vector_sizes rows).trans (congrArg some widths)⟩
  have len : (rows.map Datum.vector).length = data.len :=
    (List.length_map ..).trans (count_rows widths)
  rw [Addr.load,read]
  simp only [Option.bind_eq_bind,Option.bind_some,Datum.elements,len,le_refl,ite_true]
  rw [List.take_of_length_le (le_of_eq len)]

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
