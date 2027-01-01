module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshAssembly

@[expose] public section
/-! Successful primitive evaluation supplies the operand and model conditions. -/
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
open HayateRustCalls (Value eval inputs)
open HayateRustOperands (fetch Preserved)
variable {env : Nat → Value α} {loose : Nat → Value α}
    {e : Expr} {idx : Nat} {out : Value α} {info : α}
variable {q : Projection α S} {letter : Nat} {name : String} {h : Handler S}
    {cleanup : HayateRustUllbcExit.Dispose}

variable {u : Assembly α S}

structure Assembly.Sound (u : Assembly α S) (m : Model α) : Prop where
  primitive : ∀ i name info args c, u.run i name info args = some c → m.primitive name c
  faithful : ∀ i name info args c, u.run i name info args = some c →
    ∀ j v, args[j]? = some v → c.arg j = v

theorem first_form (ok : orderedForm i ref = true)
    (get : (site i ref).operands[ref.form]? = some es) :
    formula i ref.letter = es := by
  have zero := (beq_iff_eq ..).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  rw [zero] at get
  change (site i ref).operands.headD [] = es
  cases h : (site i ref).operands <;> simp [h] at get ⊢
  exact get

theorem Assembly.executed (sound : u.Sound m)
    (same : SameCalls (u.projection m) m pick)
    (tag : label i p.number = some ref) (dest : (site i ref).target = .foreign name)
    (service : name ∈ primitiveNames) (ok : orderedForm i ref = true)
    (live : (u.atSite m i a ref.letter name).isSome = true) :
    m.primitive name ((u.projection m).service i a ref.letter name) ∧
    ∀ env, Allowed (u.projection m) i a env →
      Fits (u.projection m) m i a p ref (pick i a p) env := by
  obtain ⟨c,run⟩ := Option.isSome_iff_exists.mp live
  have checks := Bool.and_eq_true_iff.mp ok
  have made := Assembly.made checks.2 run
  rw [made]
  refine ⟨sound.primitive _ _ _ _ _ run,?_⟩
  intro env allowed
  have plain : wrapper i = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    have eq := serviceName.named dest service
    rw [wrapper_ordinary bad] at eq
    contradiction
  have eq := allowed.resolve_left (by simp [plain])
  rw [same.service tag dest service,made,eq]
  refine ⟨?_,?_,?_⟩
  · intro held
    have different := (Bool.and_eq_true_iff.mp checks.1).2
    rw [held] at different
    contradiction
  · intro es get e mem
    apply earlier_value (i := i) (letter := ref.letter)
    exact List.all_eq_true.mp checks.2 e (by rw [first_form ok get];exact mem)
  intro _ es get j e read kept
  apply sound.faithful _ _ _ _ _ run
  exact arguments_kept checks.2 (by rw [first_form ok get];exact read) kept

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
