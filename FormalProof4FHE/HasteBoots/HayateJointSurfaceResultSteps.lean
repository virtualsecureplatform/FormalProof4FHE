module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceResultSites

@[expose] public section
/-! The tag read from the moved receiver determines every control step for a Result operation. An expect can return only on Ok. -/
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

theorem outcome (tr : Tracks mem r) (good : reflects (r k) v op) (d : Nat) :
    ∃ t, HayateRustMir.Steps (D := D) ((kind op k).interpret d) r [] t ∧
      Tracks (replace mem (.localSlot d) v) t := by
  cases op with
  | branch | map | mapErr =>
    change tagOrBits v = some (r k) at good
    exact ⟨_,.cons (.put _ _ _ (.read k) rfl) (.nil _),
      tr.stored d (r k) (fun _ h => Option.some.inj (good.symm.trans h))⟩
  | residual =>
    change tagOrBits v = some 1 at good
    exact ⟨_,.cons (.put _ _ _ (.tag 1) rfl) (.nil _),
      tr.stored d 1 (fun _ h => Option.some.inj (good.symm.trans h))⟩
  | expect =>
    change r k = 0 at good
    refine ⟨_,.cons (.unwrap _ k good) (.cons (.put _ _ _ .any trivial) (.nil _)),
      tr.stored d ((tagOrBits v).getD 0) ?_⟩
    intro n h
    rw [h]
    rfl

theorem steps (link : linkedCall i j inv = true)
    (atOp : lookup inv.func = some (id,op))
    (coded : coding i j inv = true) (direct : inv.dest.direct = some d) (tr : Tracks mem r)
    (got : prepare mem inv = some (req,after))
    (ok : evaluate f id op after req.values = some v) (put : write after inv.dest v = some post) :
    ∃ t, HayateRustMir.Steps (D := D)
      ((callee releaseLayout (siteHooks i j) inv).interpret d) r [] t ∧ Tracks post t := by
  obtain ⟨decl,_,silent,_,src,first,mode⟩ := recognized link atOp
  obtain ⟨x,xs,n,cons,tag,good⟩ := result_tag ok
  have seen := receiver_value first got decl cons
  have eq : r src = n := tr src n (by rw [seen,tag])
  rw [←eq] at good
  have h : callee releaseLayout (siteHooks i j) inv = kind op src := by
    have rule := (Bool.and_eq_true_iff.mp coded).2
    cases e : siteHooks i j <;> rw [e] at silent rule <;> try contradiction
    unfold callee
    rw [direct]
    exact mode
  rw [h,direct_write direct put]
  exact outcome (tr.keep (prepared got)) good d

end Results

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
