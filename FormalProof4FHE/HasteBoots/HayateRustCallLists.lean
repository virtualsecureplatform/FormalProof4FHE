module
public import FormalProof4FHE.HasteBoots.HayateRustOffers

@[expose] public section
/-!
# Recover all call offers and the parallel callback list of a successful path
-/
namespace FormalProof4FHE.HasteBoots.HayateRustCallLists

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

def Successful (log : Log α S) : Prop :=
  ∀ ref v, Tick.call ref false v ∉ log

theorem Successful.parts (h : Successful (xs ++ ys)) :
    Successful xs ∧ Successful ys :=
  ⟨fun ref v mem => h ref v (List.mem_append_left _ mem),
    fun ref v mem => h ref v (List.mem_append_right _ mem)⟩

theorem returned_success (reflect : HayateRustComparators.Reflects cmp)
    (run : Path g cmp (HayateRustSource.tags i) (HayateRustSource.producers i) (HayateRustSource.registers i) (HayateRustSource.methods i)
      model a invoke 1 r (initial (HayateRustSource.registers i) a) x ts y) : Successful ts := by
  have order := (HayateRustAtFrame.facts reflect run).order
  intro ref v mem
  have impossible := order.passed ⟨ref.letter,false,v⟩
    (List.mem_flatMap.mpr ⟨_,mem,List.mem_cons_self⟩)
  cases impossible

theorem divide (cs : Calls g p m model a invoke bank x (xs ++ ys) y) :
    ∃ t, Calls g p m model a invoke bank x xs t ∧ Calls g p m model a invoke bank t ys y := by
  induction xs generalizing x with
  | nil => exact ⟨_,.done _,cs⟩
  | cons u xs ih =>
    rw [List.cons_append] at cs
    cases cs with
    | passed values child tail =>
      obtain ⟨t,prefixCalls,rest⟩ := ih tail
      exact ⟨t,.passed values child prefixCalls,rest⟩
    | failed ref c tail =>
      obtain ⟨t,prefixCalls,rest⟩ := ih tail
      exact ⟨t,.failed ref c prefixCalls,rest⟩

theorem one (gp : Complete g q.pow)
    (cs : Calls g q.p m q.model q.a invoke bank x [.call ref true v] y) :
    ∃ o, q.issue bank ref x o = some v ∧ v.stop = y := by
  cases cs with
  | passed values _ tail =>
    cases tail
    exact ⟨⟨_,y⟩,Option.map_eq_some_iff.mpr ⟨_,HayateRustOffers.restore values gp,rfl⟩,rfl⟩

theorem tasks {vs : List (Span α S)} (gp : Complete g q.pow)
    (cs : Calls g q.p m q.model q.a invoke bank x (visits ref vs) y) :
    ∃ os, callbacks q bank ref x os = some (vs,y) := by
  induction vs generalizing x with
  | nil =>
    cases cs
    exact ⟨[],rfl⟩
  | cons v vs ih =>
    obtain ⟨t,h,rest⟩ := divide (xs := [.call ref true v]) (ys := visits ref vs) cs
    obtain ⟨o,eq,rfl⟩ := one gp h
    obtain ⟨os,remaining⟩ := ih rest
    refine ⟨o :: os,?_⟩
    rw [HayateRustSupply.callbacks,eq]
    simp [remaining]

theorem schedule (gp : Complete g q.pow) (ws : Workers worker ts)
    (cs : Calls g q.p m q.model q.a invoke bank x ts y) :
    ∃ os, jobs q bank worker x os = some (ts,y) := by
  cases ws with
  | none => cases cs; exact ⟨[],rfl⟩
  | callbacks _ _ =>
    obtain ⟨os,remaining⟩ := tasks gp cs
    exact ⟨os,Option.map_eq_some_iff.mpr ⟨_,remaining,rfl⟩⟩
end
end FormalProof4FHE.HasteBoots.HayateRustCallLists
