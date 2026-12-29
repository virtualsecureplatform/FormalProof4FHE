module
public import FormalProof4FHE.HasteBoots.HayateRustOutcomes
public import FormalProof4FHE.HasteBoots.HayateRustComparators
public import FormalProof4FHE.HasteBoots.HayateRustRegisterPath

@[expose] public section
/-!
# Direct register evaluation of a single Rust instruction
-/
namespace FormalProof4FHE.HasteBoots.HayateRustInstructions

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
/-- A concrete field implementation can determine the raw word more
precisely than its field residue. The operand rule states exactly which
representatives the implementation can produce. -/
structure OperandRule (α : Type) where
  generate : Value α → Nat → Value α → Prop
  sound : ∀ {v i y}, generate v i y → Generator v i y

def general : OperandRule α := ⟨Generator,fun h => h⟩

def OperandRule.accepts (g : OperandRule α) (a c : Call α) (i : Nat) : Cell α → Prop
  | .generator p k => g.generate p k (c.arg i)
  | x => x.supplied a c i

def OperandRule.reads (g : OperandRule α) (a c : Call α) : Nat → List (Cell α) → Prop
  | _, [] => True
  | i, x :: xs => g.accepts a c i x ∧ g.reads a c (i+1) xs

variable {g : OperandRule α}

theorem OperandRule.operands {cs : List (Cell α)} (h : g.reads a c i cs) :
    Supplies a c i cs := by
  induction cs generalizing i with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨now,rest⟩ := h
    refine ⟨?_,ih rest⟩
    cases x <;> first | exact now | exact g.sound now

/-- The actual arguments of a successful call are taken from the
    current frame before the destination is overwritten. -/
inductive Calls (g : OperandRule α) (p : HayateRustAssignments.Program) (m : Method) (model : Model α)
    (a : Call α) (invoke : Invoke α S) (bank : Bank α) :
    S → Log α S → S → Prop
  | done (x : _) : Calls g p m model a invoke bank x [] x
  | passed {x t ts y ref c : _}
      (values : g.reads a c 0 ((readArgs p a ref).map (compute model a bank (.fields []))))
      (child : invoke (m.sites ref.letter).target c x t)
      (tail : Calls g p m model a invoke bank t ts y) :
      Calls g p m model a invoke bank x (.call ref true ⟨c,x,t⟩ :: ts) y
  | failed {x t ts y : _} (ref : SiteRef) (c : Call α)
      (tail : Calls g p m model a invoke bank t ts y) :
      Calls g p m model a invoke bank x (.call ref false ⟨c,x,t⟩ :: ts) y

abbrev tags (shape : Views) (bank : Bank α) (r : Register) :=
  HayateRustRegisterView.registers shape bank r

/-- One instruction. The tag of a stored value is computed by the
    instruction itself. A call returns an Ok payload or an error, or
    returns a Boolean directly. A failed check retains its control
    effect and need not carry a successful subderivation. -/
inductive Advance (shape : Views) (model : Model α) (a : Call α) (bank : Bank α)
    (w : Option Term) (tag : Option Producer) (r : Register) :
    Instruction → Log α S → Register → Prop
  | put (d n : Nat) (v : Rhs) :
      Advance shape model a bank w tag r (.put d v) []
        (nextTag model a bank r shape d tag n v)
  | unwrap (i : Nat) (ok : tags shape bank r i = 0) :
      Advance shape model a bank w tag r (.unwrap i) [] r
  | visit (ref : SiteRef) (v : Span α S) :
      Advance shape model a bank w tag r (.visit ref) [.call ref true v] r
  | invoke {worker xs : _} (ref : SiteRef) (d : Nat) (failed : Bool)
      (how : Poll) (v : Span α S) (calls : Workers worker xs) :
      Advance shape model a bank w tag r (.invoke ref d how worker)
        (issued how (outcome model a bank w tag failed v.call how) ref v xs)
        (HayateRustMir.set r d (outcome model a bank w tag failed v.call how))

variable {other : Invoke α S}

theorem Calls.observed (h : Calls g p m model a invoke bank x ts y)
    (tested : HayateRustComparators.Equal m ts)
    (forward : ∀ {target c x y}, invoke target c x y → other target c x y) :
    Observe p m model a other bank x ts y := by
  induction h with
  | done => exact .done _
  | passed args child _ ih =>
    exact .passed (OperandRule.operands args) (tested _ _ List.mem_cons_self) (forward child)
      (ih fun ref z mem => tested ref z (List.mem_cons_of_mem _ mem))
  | failed ref c _ ih =>
    exact .failed ref c (ih fun ref z mem => tested ref z (List.mem_cons_of_mem _ mem))

theorem Advance.registers (h : Advance shape model a bank w tag r op xs t)
    (ok : HayateRustRegisterView.one shape w tag op = true) (ret : Value α) :
    let data := assign model a op w bank (direct ret xs op)
    Step op (tags shape bank r) xs (tags shape data t) ∧
      Capture model a op tag bank data (tags shape data t) := by
  cases h with
  | put => exact HayateRustProjectTags.update ok
  | unwrap i yes => exact ⟨.unwrap _ _ yes,trivial⟩
  | visit => exact ⟨.visit _ _ _,trivial⟩
  | invoke _ _ _ _ _ work => exact recorded ok work
end
end FormalProof4FHE.HasteBoots.HayateRustInstructions
