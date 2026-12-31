module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBranches

@[expose] public section
/-! Handle Rust's Try and Result calls using the projected declaration numbers. A map or conversion supplies only the new payload. The implementation itself selects the branch and tag. -/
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

namespace Results
/-- The payload operation is shared with the ordinary evaluator.
All source and destination declaration numbers come from this release. -/
def operation : ResultOp → HayateRustSource.ResultOp
  | .branch src flow residual => .branch src flow residual
  | .mapErr src dst => .mapErr src dst
  | .map src dst => .map src dst
  | .residual src dst converts => .residual src dst converts
  | .expect src => .expect src

def receiver (op : ResultOp) := HayateRustUllbcResult.receiver (operation op)

def unpack (src : Nat) : Datum → Option (Except Datum Datum)
  | .data decl (some 0) [x] =>
    if decl = src ∧ releaseLayout.resultDecl decl then x.present.map Except.ok else none
  | .data decl (some 1) [e] =>
    if decl = src ∧ releaseLayout.resultDecl decl then e.present.map Except.error else none
  | _ => none

def evaluate (f : Payload) (id : Nat) (op : ResultOp) (mem : Heap) :
    List Datum → Option Datum
  | x :: rest => (unpack (receiver op) x).bind (transform f id mem (operation op) rest)
  | [] => none

def kind (op : ResultOp) (d : Nat) : Callee :=
  match op with
  | .branch .. => .branch d
  | .map .. | .mapErr .. => .map d
  | .residual .. => .residual
  | .expect .. => .unwrap d

def reflects (tag : Nat) (v : Datum) : ResultOp → Prop
  | .branch .. | .map .. | .mapErr .. => tagOrBits v = some tag
  | .residual .. => tagOrBits v = some 1
  | .expect .. => tag = 0

def indexOf : Except Datum Datum → Nat
  | .ok _ => 0
  | .error _ => 1

theorem read {e : Except Datum Datum} (ok : unpack i input = some e) :
    tagOrBits input = some (indexOf e) := by
  unfold unpack at ok
  split at ok <;> try contradiction
  all_goals
    split at ok <;> try contradiction
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    rfl

theorem applied {e : Except Datum Datum}
    (ok : transform f id mem (operation op) rest e = some v) :
    reflects (indexOf e) v op := by
  unfold transform at ok
  cases op <;> cases e <;> simp only [operation] at ok
  all_goals try contradiction
  all_goals split at ok <;> try contradiction
  all_goals try rfl
  all_goals try split at ok
  all_goals try cases ok; rfl
  all_goals
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    rfl

theorem result_tag (ok : evaluate f id op mem xs = some v) :
    ∃ input rest n, xs = input :: rest ∧ tagOrBits input = some n ∧ reflects n v op := by
  cases xs with
  | nil => contradiction
  | cons x rest =>
    rw [evaluate] at ok
    obtain ⟨e,parsed,got⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨_,_,_,rfl,read parsed,applied got⟩

theorem receiver_value {name : String} (direct : inv.args.head?.bind HayateRustUllbc.Operand.direct = some d)
    (got : prepare mem inv = some (req,after)) (func : inv.func = .direct id name)
    (first : req.values = input :: rest) : mem (.localSlot d) = input := by
  obtain ⟨_,_,cur,resolved,got⟩ := HayateRustUllbcCall.prepared got
  rw [func,resolve] at resolved
  have same := (Prod.mk.inj (Option.some.inj resolved)).2
  subst cur
  cases a : inv.args with
  | nil => rw [a] at direct; contradiction
  | cons x xs =>
    rw [a] at direct got
    obtain ⟨y,mid,ys,read,_,eq⟩ := HayateRustUllbcMove.cons got
    rw [(List.cons.inj (first.symm.trans eq)).1]
    exact operand_direct direct (HayateRustUllbcMove.original read)

end Results

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
