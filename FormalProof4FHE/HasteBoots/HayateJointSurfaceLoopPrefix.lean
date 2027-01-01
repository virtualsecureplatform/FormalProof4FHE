module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopSwitch

@[expose] public section
/-! Check construction of the three v17 slice iterators, closures and captures. -/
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

def preBase : List Nat := [4,37,48]
def preFixed := 114 :: preBase

theorem prefixed_columns
    (input0 : mem (.localSlot 4) = .pointer a₀ none) :
    Wired prefixed.id 89 mem [.pointer (.field a₀ (.adt 46 none) 2) none] preBase := by
  rw [←overwrite input0]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem prefixed_coIt
    (input0 : mem (.localSlot 99) = .pointer a₀ (some n)) :
    Wired prefixed.id 90 mem [.pointer a₀ (some n)] preBase := by
  let m := replace mem (.localSlot 99) (.pointer a₀ (some n))
  let arg := Datum.pointer a₀ (some n)
  let final := replace (replace (replace m (.localSlot 98) arg)
    (.localSlot 100) .vacant) (.localSlot 98) .vacant
  have h : front prefixed.id 90 m = some ([arg],final) := by
    let inv : Invocation := ⟨.slot 97 23589,.direct 568 "core::slice::impl::iter",
          [.move (.slot 98 23593)]⟩
    change (do
      let x ← (do localSteps [.dead 100] (← (do
        let (v,w) ← (if n ≤ n then some (arg,m) else none)
        write w (.slot 98 23593) v)))
      let (req,z) ← prepare x inv
      return (req.values,z)) = _
    rw [ite_eq_left (le_refl n)]
    rfl
  have eq : taken prefixed.id 90 m = final := by rw [taken,h];rfl
  rw [←overwrite input0]
  constructor
  · exact h.trans (congrArg (fun w => some ([arg],w)) eq.symm)
  change Kept _ m (taken prefixed.id 90 m)
  rw [eq]
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem prefixed_coAny :
    Wired prefixed.id 91 mem [.pointer (.root (.localSlot 97)) none,
      .data 388 none [.pointer (.root (.localSlot 48)) none]] (97 :: preBase) := by
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem prefixed_final
    (input0 : mem (.localSlot 4) = .pointer a₀ none) :
    Wired prefixed.id 94 mem [.pointer (.field a₀ (.adt 46 none) 3) none] preBase := by
  rw [←overwrite input0]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem prefixed_fiIt
    (input0 : mem (.localSlot 107) = .pointer a₀ (some n)) :
    Wired prefixed.id 95 mem [.pointer a₀ (some n)] preBase := by
  let m := replace mem (.localSlot 107) (.pointer a₀ (some n))
  let arg := Datum.pointer a₀ (some n)
  let final := replace (replace (replace m (.localSlot 106) arg)
    (.localSlot 108) .vacant) (.localSlot 106) .vacant
  have h : front prefixed.id 95 m = some ([arg],final) := by
    let inv : Invocation := ⟨.slot 105 11194,.direct 401 "core::slice::impl::iter",
          [.move (.slot 106 23630)]⟩
    change (do
      let x ← (do localSteps [.dead 108] (← (do
        let (v,w) ← (if n ≤ n then some (arg,m) else none)
        write w (.slot 106 23630) v)))
      let (req,z) ← prepare x inv
      return (req.values,z)) = _
    rw [ite_eq_left (le_refl n)]
    rfl
  have eq : taken prefixed.id 95 m = final := by rw [taken,h];rfl
  rw [←overwrite input0]
  constructor
  · exact h.trans (congrArg (fun w => some ([arg],w)) eq.symm)
  change Kept _ m (taken prefixed.id 95 m)
  rw [eq]
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem prefixed_fiAny
    (input0 : mem (.localSlot 37) = .pointer a₀ none) :
    Wired prefixed.id 96 mem [.pointer (.root (.localSlot 105)) none,.data 389 none [.pointer a₀ none]] (105 :: preBase) := by
  rw [←overwrite input0]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem prefixed_indexZero
    (input0 : mem (.localSlot 4) = .pointer a₀ none) :
    Wired prefixed.id 99 mem [.pointer (borrowAddress 46 5 a₀) none,.bits 0] preBase := by
  rw [←overwrite input0]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem prefixed_width
    (input0 : mem (.localSlot 116) = .pointer a₀ none) :
    Wired prefixed.id 100 mem [.pointer a₀ none] preBase := by
  rw [←overwrite input0]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem prefixed_borrow
    (input0 : mem (.localSlot 4) = .pointer a₀ none) :
    Wired prefixed.id 101 mem [.pointer (borrowAddress 46 5 a₀) none] preFixed := by
  rw [←overwrite input0]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem prefixed_brIt
    (input0 : mem (.localSlot 122) = .pointer a₀ (some n)) :
    Wired prefixed.id 102 mem [.pointer a₀ (some n)] preFixed := by
  let m := replace mem (.localSlot 122) (.pointer a₀ (some n))
  let arg := Datum.pointer a₀ (some n)
  let final := replace (replace (replace m (.localSlot 121) arg)
    (.localSlot 123) .vacant) (.localSlot 121) .vacant
  have h : front prefixed.id 102 m = some ([arg],final) := by
    let inv : Invocation := ⟨.slot 120 23589,.direct 568 "core::slice::impl::iter",
          [.move (.slot 121 23652)]⟩
    change (do
      let x ← (do localSteps [.dead 123] (← (do
        let (v,w) ← (if n ≤ n then some (arg,m) else none)
        write w (.slot 121 23652) v)))
      let (req,z) ← prepare x inv
      return (req.values,z)) = _
    rw [ite_eq_left (le_refl n)]
    rfl
  have eq : taken prefixed.id 102 m = final := by rw [taken,h];rfl
  rw [←overwrite input0]
  constructor
  · exact h.trans (congrArg (fun w => some ([arg],w)) eq.symm)
  change Kept _ m (taken prefixed.id 102 m)
  rw [eq]
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem prefixed_brAny :
    Wired prefixed.id 103 mem [.pointer (.root (.localSlot 120)) none,
      .data 390 none [.pointer (.root (.localSlot 114)) none]] (120 :: preFixed) := by
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
