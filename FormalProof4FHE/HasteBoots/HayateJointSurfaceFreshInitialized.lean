module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLocal
public import FormalProof4FHE.HasteBoots.HayateRustAvailable

@[expose] public section
/-! Read initialized result slots at an actual probe or operand. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model Guard Expr)
open HayateRustMir (Method Tick Register SiteRef events Walk)
open HayateRustOperands (Journal Ready evaluate)
open HayateRustAvailable (Timely Timeline Available Needed)
open HayateRustDataFlow (Stable Mode)
open HayateRustSimulation (Permitted accepting)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n fuel depth : Nat} {a c : Call α} {m : Model α}
    {reg : Journal α} {ref : SiteRef} {r : Register} {code : Method}
    {ticks before rest more : StepsOf α S} {g : Guard} {mode : Mode}
    {span : HayateRustRun.Span α S} {es : List Expr}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {pre ps tail : List (Passage S)}

/-- The instruction view and the projected event view refer to the
same journal. On a successful walk, every recorded event passed. -/
structure Initialized (code : Method) (m : Model α) (a : Call α)
    (reg : Journal α) (ticks : StepsOf α S) : Prop where
  tests : Timely code m a reg ticks
  args : Timeline code m a reg (events ticks)
  success : ∀ e ∈ events ticks, e.passed = true

theorem Initialized.drop (ok : Initialized code m a reg (before ++ rest)) :
    Initialized code m a (scan code reg before) rest := by
  induction before generalizing reg with
  | nil => exact ok
  | cons step before ih =>
    cases step with
    | test g => exact ih ⟨ok.tests.2,ok.args,ok.success⟩
    | call ref flag data =>
      have yes : flag = true := ok.success _ List.mem_cons_self
      subst flag
      exact ih ⟨ok.tests,ok.args.2,fun e he => ok.success e (List.mem_cons_of_mem _ he)⟩

theorem Initialized.test (ok : Initialized code m a reg
    (ticks ++ rest)) (cut : ticks = before ++ .test g :: more) :
    Ready m a (scan code reg before) g.expr := by
  rw [cut,List.append_assoc] at ok
  exact ok.drop.tests.1

theorem Initialized.call (ok : Initialized code m a reg (ticks ++ rest))
    (sparse : Sparse span ticks) (hit : Tick.call ref true span ∈ ticks) :
    Available code m a reg ref.letter := by
  obtain ⟨pre,post,mid,one,rfl⟩ := sparse
  simp only [List.mem_append,List.mem_map] at hit
  have inside : Tick.call ref true span ∈ mid := by
    rcases hit with ((⟨g,_,bad⟩|h)|⟨g,_,bad⟩)
    · contradiction
    · exact h
    contradiction
  rcases one with rfl | ⟨s,flag,rfl⟩
  · contradiction
  simp only [List.mem_singleton] at inside
  cases inside
  rw [List.append_assoc,List.append_assoc] at ok
  have h := ok.drop
  rw [scan_tests] at h
  exact h.args.1

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
