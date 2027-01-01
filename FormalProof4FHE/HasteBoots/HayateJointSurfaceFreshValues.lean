module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFromWalk
public import FormalProof4FHE.HasteBoots.HayateRustEvaluation

@[expose] public section
/-! Discharge readiness in branch tests and the selected argument form. -/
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

/-- The selected expression list is fixed by the compiler's call site.
Only the projected values of the actual arguments enter this condition. -/
def Values (i : Nat) (m : Model α) (a : Call α) (reg : Journal α)
    (ref : SiteRef) (c : Call α) :=
  (∀ es, (site i ref).operands[ref.form]? = some es →
    HayateRustCalls.inputs m a (HayateRustOperands.fetch reg) c 0 es) ∧
  ((site i ref).equal = true → c.arg 0 = c.arg 1)

theorem listed (ok : HayateRustOperands.Operands m a reg c n es) :
    Fields m a reg c n es := by
  induction es generalizing n with
  | nil =>
    intro idx e atIdx
    simp at atIdx
  | cons first rest ih =>
    intro idx e atIdx active
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atIdx
      subst e
      exact ok.1
    | succ idx =>
      rw [←Nat.add_assoc,Nat.add_right_comm n idx 1]
      exact ih ok.2 idx e (by simpa using atIdx) active

theorem Values.inputs (values : Values i m a reg ref c)
    (ok : Available (methods i) m a reg ref.letter) :
    Inputs i m a reg ref c := by
  refine ⟨?_,values.2⟩
  intro es atSlot
  exact listed (HayateRustEvaluation.present (values.1 es atSlot)
    (ok.2 es (List.mem_of_getElem? atSlot)))

def Comparisons (code : Method) (m : Model α) (a : Call α) (reg : Journal α)
    (ticks : StepsOf α S) :=
  ∀ before g after, ticks = before ++ Tick.test g :: after →
    HayateRustOperands.evaluate m a (scan code reg before) g = true

theorem Comparisons.probes (ok : Comparisons code m a reg ticks)
    (avail : Initialized code m a reg (ticks ++ rest)) :
    Probes code m a reg ticks :=
  fun pre g post pos => ⟨avail.test pos,ok pre g post pos⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
