module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsDelivery

@[expose] public section
/-! Construct both allocation responses and verify their initialization targets are writable. -/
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
variable {back : Incoming} {dst srcPC : Nat} {zone : Nat → Bool}
variable {outerTy ptrTy idx len target : Nat} {extra fields : List Datum}
open HayateRustUllbcEffects (Path)
open HayateRustUllbcWriteback (Updates)
variable {loans : List Path} {loan : Path}
variable {rows views : List Datum} {decl : Nat}

/-- The ULLBC model stores MaybeUninit with its ManuallyDrop field at
index 1. The last field starts vacant and is the Rust assignment target. -/
def uninit (ty manual dangling : Nat) :=
  Datum.data ty none [.tuple [],.data manual none [.data dangling none [.vacant]]]

def freshBox (mem : Heap) (outerTy ptrTy ty manual dangling : Nat) : Option Reply :=
  if h : ∃ ℓ, mem (.allocation ℓ) = .vacant then
    let ℓ := Nat.find h
    some ⟨handle outerTy ptrTy ℓ [] [],[.allocate ℓ (uninit ty manual dangling)]⟩
  else none

theorem freshBox_valid {ty manual dangling : Nat}
    (ok : freshBox mem outerTy ptrTy ty manual dangling = some ans) :
    BoxReply outerTy ptrTy ans := by
  unfold freshBox at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨_,_,[],[],rfl,rfl⟩

def boxTarget (ℓ ty manual dangling : Nat) : Addr :=
  (((atCell ℓ).field (.adt ty none) 1).field (.adt manual none) 0).field (.adt dangling none) 0

/-- A free cell suffices to allocate the box, write the Rust payload
through the cast, and observe it at the same address. -/
theorem freshBox_usable (free : ∃ ℓ, mem (.allocation ℓ) = .vacant)
    (outerTy ptrTy ty manual dangling : Nat) (v : Datum) :
    ∃ ans ℓ m m', freshBox mem outerTy ptrTy ty manual dangling = some ans ∧
      ans.value = handle outerTy ptrTy ℓ [] [] ∧
      effects mem [] ans.changes = some m ∧
      store m (boxTarget ℓ ty manual dangling) v = some m' ∧
      (boxTarget ℓ ty manual dangling).load m' = v.present := by
  let ℓ := Nat.find free
  let obj := uninit ty manual dangling
  let m := replace mem (.allocation ℓ) obj
  have empty : mem (.allocation ℓ) = .vacant := Nat.find_spec free
  have put : effects mem [] [.allocate ℓ obj] = some m := by
    simp only [effects,List.foldlM_cons,HayateRustUllbcEffects.apply,destination,
      Option.bind_eq_bind,Option.bind_some,empty]
    rfl
  let filled := Datum.data ty none [.tuple [],.data manual none [.data dangling none [v]]]
  let post := replace m (.allocation ℓ) filled
  have live : m (.allocation ℓ) = obj := root_eq ..
  have written : store m (boxTarget ℓ ty manual dangling) v = some post := by
    simp only [boxTarget,atCell,store,Addr.load,live,obj,uninit,Datum.fields,Datum.present,
      Option.bind_eq_bind,Option.bind_some,and_self,ite_true,List.getElem?_cons_succ,
      List.getElem?_cons_zero]
    rfl
  exact ⟨⟨_,_⟩,ℓ,m,post,by rw [freshBox,dite_eq_left free];rfl,rfl,put,written,
    HayateRustUllbcStore.load_store written⟩

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
