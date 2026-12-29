module
public import FormalProof4FHE.HasteBoots.HayateRustLeave

@[expose] public section
/-!
# Evaluate the instructions of a Rust basic block
-/
namespace FormalProof4FHE.HasteBoots.HayateRustOperate

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustRun HayateRustOperands HayateRustDataFlow
open HayateRustAvailable (Log)
open HayateRustSnapshots HayateRustCells
open HayateRustFrozen
open HayateRustValueReads
open HayateRustSwitches
open HayateRustControlValues
open HayateRustRegisterView
open HayateRustProjectTags
open HayateRustOutcomes HayateRustJumps
open HayateRustInstructions HayateRustMachinePath
open HayateRustMarshal (Powers Faithful)
open HayateRustSupply
open HayateRustLeave
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {a c : Call α} {m : Method}
    {p : HayateRustAssignments.Program} {pc dst bits n : Nat} {f : Locals}
    {j l : Journal α} {ref : SiteRef} {x y : S} {ts : Log α S} {invoke : Invoke α S}
variable {bank : Bank α} {slot : Option Nat} {returned : Value α} {w : Option Term}
    {op : Instruction} {bits' : Nat}
variable {r t : Register} {bb : Block} {dest : Destinations}
    {xs ys : Log α S} {ops : List Instruction}
variable {code : MethodCode} {k : Certificate} {tag : Option Producer}
    {old : Option Fact} {d i : Nat}
variable {shape : Views} {rhs : Rhs} {n₀ : Nat}
variable {how : Poll} {failed : Bool} {worker : Option SiteRef} {v : Span α S}
variable {cmp : HayateRustComparators.Operations α}
variable {pow : Powers α}
variable {q : Context α} {pick : Choice α S} {o : Offer α S} {checked : Bool}
    {term : Terminator} {z : S}
open HayateRustInstructions (OperandRule general)
variable {g : OperandRule α}

/-- Environment data for one visit to a block. A loop consumes
a fresh set of choices at each visit. The block number, instruction
offsets and destination are all computed by the evaluator. -/
structure Input (α S : Type) where
  choose : Nat → Choice α S
  atExit : Offer α S

def instructions (cmp : HayateRustComparators.Operations α) (m : Method) (q : Context α)
    (shape : Views) (code : MethodCode) (bb : Block) (u : Input α S) :
    List Instruction → Nat → Register → Bank α → Value α → S →
    Option (Register × Bank α × Log α S × S)
  | [],_,r,bank,_,x => some (r,bank,[],x)
  | op :: ops,n,r,bank,prev,x => do
    let src := q.p.write bb.number n
    let tag := code.write bb.number n
    let (t,xs,y) ← execute q shape bank src tag r x (u.choose n) op
    let bank' := assign q.model q.a op src bank (direct prev xs op)
    if HayateRustComparators.instruction cmp m xs (tags shape bank' t) op then
      let (v,final,ys,z) ← instructions cmp m q shape code bb u ops (n+1) t bank' (result xs) y
      return (v,final,xs ++ ys,z)
    else none

variable {u : Input α S} {final : Bank α}

theorem computed (gp : HayateRustMarshal.Respects g q.pow)
    (run : instructions cmp m q shape code bb u ops n r bank returned x = some (t,final,ts,y))
    (children : Children m invoke ts) :
    BlockRun g cmp shape code q.p m q.model q.a invoke bb n ops r bank returned x ts t final y := by
  induction ops generalizing n r bank returned x ts with
  | nil =>
    rw [instructions] at run
    cases run
    exact .nil _ _ _ _ _
  | cons op ops ih =>
    rw [instructions] at run
    obtain ⟨⟨v,xs,z⟩,step,run⟩ := Option.bind_eq_some_iff.mp run
    dsimp only at run
    split at run
    · rename_i comparison
      obtain ⟨⟨v',f,ys,z'⟩,past,hit⟩ := Option.bind_eq_some_iff.mp run
      cases hit
      obtain ⟨single,calls⟩ := executed gp step children.split.1
      exact .more single comparison calls (ih past children.split.2)
    · cases run
def navigate (cmp : HayateRustComparators.Operations α) (m : Method) (q : Context α)
    (shape : Views) (code : MethodCode) :
    List (Input α S) → Nat → Register → Bank α → S → Option (Log α S × S)
  | [],pc,_,_,x => if pc = 0 then some ([],x) else none
  | u :: us,pc,r,bank,x => do
    let bb ← m.blocks.find? (fun b => b.number+1 == pc)
    let (t,bank',xs,y) ←
      instructions cmp m q shape code bb u bb.instructions 0 r bank (.fields []) x
    let values := tags shape bank' t
    let (dst,ys,z) ← leave q bank' m.checked values y u.atExit bb.endOp
    if HayateRustComparators.exit cmp m ys values bb.endOp then
      let (zs,last) ← navigate cmp m q shape code us dst t bank' z
      return (xs ++ ys ++ zs,last)
    else none

theorem navigated {us : List (Input α S)} (gp : HayateRustMarshal.Respects g q.pow)
    (run : navigate cmp m q shape code us pc r bank x = some (ts,y))
    (children : Children m invoke ts) :
    Path g cmp shape code q.p m q.model q.a invoke pc r bank x ts y := by
  induction us generalizing pc r bank x ts with
  | nil =>
    rw [navigate] at run
    split at run
    · subst pc; cases run; exact .done _ _ _
    · cases run
  | cons u us ih =>
    rw [navigate] at run
    obtain ⟨bb,hit,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨t,b,xs,z⟩,steps,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨toPc,ys,z'⟩,jump,run⟩ := Option.bind_eq_some_iff.mp run
    dsimp only at run
    split at run
    · rename_i comparison
      obtain ⟨⟨zs,last⟩,rest,finish⟩ := Option.bind_eq_some_iff.mp run
      cases finish
      have position := List.find?_some hit
      have eq : bb.number + 1 = pc := beq_iff_eq.mp position
      subst pc
      obtain ⟨term,calls⟩ := left gp jump children.split.1.split.2
      exact .enter (List.mem_of_find?_eq_some hit)
        (computed gp steps children.split.1.split.1) term comparison calls
        (ih rest children.split.2)
    · cases run
end
end FormalProof4FHE.HasteBoots.HayateRustOperate
