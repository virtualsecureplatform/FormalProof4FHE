module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceResultSteps

@[expose] public section
/-! Execute the full projected Rust caller stack from memory. Instruction selection, moves, call operands, replies, writeback and normal edges are independent of the graph and its instrumentation. -/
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

abbrev Handler (S : Type) := Nat → Nat → S → Heap → Request → Option (Reply × S)
abbrev Child (S : Type) := Nat → S → Heap → List Datum → Option (Reply × S)

structure Imports (S : Type) where
  foreign : Handler S
  payload : Payload
  cleanup : Dispose

/-- Each call consumes the evaluated arguments from memory and writes
the returned value through the original Rust destination. -/
def invoke (h : Handler S) (i j : Nat) (x : S) (mem : Heap) (inv : Invocation) :
    Option (Heap × S) := do
  let (req,current) ← prepare mem inv
  let (ans,y) ← h i j x current req
  let v ← ans.value.present
  let updated ← effects current req.values ans.changes
  let out ← write updated inv.dest v
  return (out,y)

def call (h : Handler S) (i j : Nat) (x : S) (mem : Heap) : End → Option (Heap × S)
  | .call inv .. => invoke h i j x mem inv
  | _ => some (mem,x)

/-- A Rust Err is a normal return. The parent decides whether to
propagate or handle it. The only continuation is the evaluated edge. -/
def block (h : Handler S) (cleanup : Dispose) (i : Nat) (raw : BasicBlock) (mem : Heap) (x : S) :
    Option (Option Nat × Heap × S) := do
  let middle ← localSteps raw.body mem
  let (current,y) ← call h i raw.number x middle raw.exit
  let (pc,after) ← leave cleanup false current raw.exit
  return (pc,after,y)

def run (h : Handler S) (cleanup : Dispose) (i : Nat) :
    Nat → Option Nat → Heap → S → Option (Heap × S)
  | _, none, mem, x => some (mem,x)
  | 0, some _, _, _ => none
  | fuel+1, some j, mem, x => do
    let raw ← source i j
    let (pc,after,y) ← block h cleanup i raw mem x
    run h cleanup i fuel pc after y

def dispatch (lib : Imports S) (child : Child S) : Handler S := fun i j x mem req =>
  match implementation i j req.func with
  | some k => child k x mem req.values
  | none =>
    match Results.lookup req.invocation.func with
    | some (id,op) =>
      (Results.evaluate lib.payload id op mem req.values).map fun v => (⟨v,[]⟩,x)
    | none => lib.foreign i j x mem req

/-- Interpret the recursive stack with separate finite bounds on the
height and on block visits per frame. No call schedule is supplied. -/
def children (lib : Imports S) (fuel : Nat) : Nat → Child S
  | 0 => fun _ _ _ _ => none
  | depth+1 => fun i x mem xs =>
    if i < count ∧ xs.length = (sourceBody i).arity then do
      let (post,y) ← run (dispatch lib (children lib fuel depth)) lib.cleanup i fuel
        (some 0) (enter i mem xs) x
      let ans ← reply i mem xs post
      return (ans,y)
    else none

abbrev handler (lib : Imports S) (fuel depth : Nat) := dispatch lib (children lib fuel depth)

variable {lib : Imports S} {h : Handler S}

structure InvocationAt (h : Handler S) (i j : Nat) (x : S) (mem : Heap) (inv : Invocation)
    (req : Request) (current : Heap) (ans : Reply) (updated after : Heap) (y : S) : Prop where
  prepared : prepare mem inv = some (req,current)
  called : h i j x current req = some (ans,y)
  present : ans.value.present = some ans.value
  changed : effects current req.values ans.changes = some updated
  placed : write updated inv.dest ans.value = some after

theorem invoked (ok : invoke h i j x mem inv = some (after,y)) :
    ∃ req current ans updated, InvocationAt h i j x mem inv req current ans updated after y := by
  rw [invoke] at ok
  obtain ⟨⟨req,current⟩,args,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨ans,y'⟩,result,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,seen,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨updated,apply,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨out,write,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  rw [←present seen] at write
  exact ⟨_,_,_,_,args,result,by rwa [←present seen] at seen,apply,write⟩

theorem block_parts (ok : block h cleanup i raw mem x = some (pc,after,y)) :
    ∃ middle current, localSteps raw.body mem = some middle ∧
      call h i raw.number x middle raw.exit = some (current,y) ∧
      leave cleanup false current raw.exit = some (pc,after) := by
  rw [block] at ok
  obtain ⟨middle,localStep,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨current,y'⟩,call,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨next,out⟩,last,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact ⟨_,_,localStep,call,last⟩

theorem ran (ok : run h cleanup i (fuel+1) (some j) mem x = some (post,y)) :
    ∃ raw pc after z, source i j = some raw ∧
      block h cleanup i raw mem x = some (pc,after,z) ∧
      run h cleanup i fuel pc after z = some (post,y) := by
  rw [run] at ok
  obtain ⟨raw,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨pc,after,z⟩,step,rest⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨_,_,_,_,hit,step,rest⟩

structure Frame (lib : Imports S) (fuel depth i : Nat) (x : S) (mem : Heap) (xs : List Datum)
    (post : Heap) (ans : Reply) (y : S) : Prop where
  top : i < count
  size : xs.length = (sourceBody i).arity
  ran : run (handler lib fuel depth) lib.cleanup i fuel (some 0) (enter i mem xs) x = some (post,y)
  returned : reply i mem xs post = some ans

theorem child_iff :
    children lib fuel (depth+1) i x mem xs = some (ans,y) ↔
      ∃ post, Frame lib fuel depth i x mem xs post ans y := by
  rw [children]
  constructor
  · intro ok
    dsimp only at ok
    split at ok
    · rename_i bound
      obtain ⟨⟨post,z⟩,ran,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨ans,ret,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      exact ⟨_,bound.1,bound.2,ran,ret⟩
    contradiction
  · rintro ⟨post,ok⟩
    have ran := ok.ran
    unfold handler at ran
    simp only [ok.top,ok.size,and_self,ite_true,ran,Option.bind_eq_bind,
      Option.bind_some,ok.returned,pure]

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
