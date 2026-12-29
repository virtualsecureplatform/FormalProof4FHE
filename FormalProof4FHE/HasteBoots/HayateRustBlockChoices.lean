module
public import FormalProof4FHE.HasteBoots.HayateRustStepChoices

@[expose] public section
/-!
# Reconstruct statement choices through loops and jumps
-/
namespace FormalProof4FHE.HasteBoots.HayateRustBlockChoices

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
open HayateRustOffers (Complete)
open HayateRustCallLists HayateRustOperate
open HayateRustStepChoices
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

variable {final : Bank α}

/-- A visit to a block consumes only choices at or above the current
statement offset. This lets a predecessor restore its own choice without
changing the continuation. -/
theorem from_instructions (gp : Complete g q.pow)
    (steps : BlockRun g cmp shape code q.p m q.model q.a invoke bb n ops r bank returned x ts t final y)
    (good : Successful ts) :
    ∃ f : Nat → Choice α S, ∀ u : Input α S, (∀ j, n ≤ j → u.choose j = f j) →
      instructions cmp m q shape code bb u ops n r bank returned x = some (t,final,ts,y) := by
  induction steps with
  | nil n u z prev x => exact ⟨fun _ => ⟨0,false,⟨q.a,x⟩,[]⟩,fun _ _ => rfl⟩
  | @more op ops n u v w z z' prev x t y xs ys run operation now rest ih =>
    obtain ⟨pick,eq⟩ := select_step gp run now good.parts.1
    obtain ⟨f,hf⟩ := ih good.parts.2
    refine ⟨fun j => if j = n then pick else f j,?_⟩
    intro k hk
    have picked : k.choose n = pick := by simpa using hk n (Nat.le_refl n)
    have tail := hf k (fun j hj => by simpa [show j ≠ n by omega] using hk j (by omega))
    simp [instructions,picked,eq,operation,tail]

theorem from_path (gp : Complete g q.pow) (ok : HayateRustAddresses.ordered 0 m.blocks = true)
    (path : Path g cmp shape code q.p m q.model q.a invoke pc r bank x ts y)
    (good : Successful ts) :
    ∃ us, navigate cmp m q shape code us pc r bank x = some (ts,y) := by
  induction path with
  | done => exact ⟨[],rfl⟩
  | @enter b u v f f' x t z y dst xs ys zs mem run term operation localStep next ih =>
    obtain ⟨_,distinct,find⟩ := HayateRustAddresses.block ok mem
    obtain ⟨o,exitEq⟩ := select_jump gp distinct term localStep
    obtain ⟨g,simulate⟩ := from_instructions gp run good.parts.1.parts.1
    obtain ⟨us,cont⟩ := ih good.parts.2
    let k : Input α S := ⟨g,o⟩
    have evaluated := simulate k (fun _ _ => rfl)
    change leave q f' _ _ t k.atExit _ = some _ at exitEq
    refine ⟨k :: us,?_⟩
    rw [navigate,find]
    simp [evaluated,exitEq,operation,cont]
end
end FormalProof4FHE.HasteBoots.HayateRustBlockChoices
