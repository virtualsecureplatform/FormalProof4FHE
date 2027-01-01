module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPrevious

@[expose] public section
/-! Recover operand values while retaining just result, equality and service checks. -/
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

/-- A port or a translated helper supplies its own call arguments.
All other retained argument fields are reconstructed by the projection. -/
def supplied (i : Nat) (ref : SiteRef) :=
  wrapper i = true ∨ (serviceName i ref.letter).isSome = true

structure Fits (q : Projection α S) (m : Model α) (i : Nat) (a : Call α) (p : Passage S)
    (ref : SiteRef) (c : Call α) (env : Nat → Value α) : Prop where
  equal : (site i ref).equal = true → c.arg 0 = c.arg 1
  returned : ∀ es, (site i ref).operands[ref.form]? = some es →
    ∀ e ∈ es, returnsValue m a env e
  supplied : Fresh.supplied i ref → ∀ es, (site i ref).operands[ref.form]? = some es →
    ∀ j e, es[j]? = some e → e ≠ .hole →
      c.arg j = materialize m a env ((q.residual i a p).arg j) e

theorem Fits.argument (ok : Fits q m i a p ref c env)
    (allowed : Allowed q i a env) (tag : label i p.number = some ref)
    (ordinary : wrapper i = false → c = q.point m i a p)
    (atSlot : (site i ref).operands[ref.form]? = some es)
    (read : es[idx]? = some e) (kept : e ≠ .hole) :
    c.arg idx = materialize m a env ((q.residual i a p).arg idx) e := by
  by_cases known : Fresh.supplied i ref
  · exact ok.supplied known es atSlot idx e read kept
  have plain : wrapper i = false := Bool.eq_false_iff.mpr (fun h => known (.inl h))
  have raw : serviceName i ref.letter = none := by
    cases s : serviceName i ref.letter
    · rfl
    exact (known (.inr (by rw [s];rfl))).elim
  have actual := allowed.resolve_left (by simp [plain])
  rw [ordinary plain,q.ordinary tag raw,actual]
  simp only [Projection.build,atSlot,Option.getD_some]
  exact at_index read

theorem Fits.values (ok : Fits q m i a p ref c env)
    (allowed : Allowed q i a env) (tag : label i p.number = some ref)
    (ordinary : wrapper i = false → c = q.point m i a p)
    (prior : Preserved reg (complete env))
    (live : Available (methods i) m a reg ref.letter) :
    Values i m a reg ref c := by
  refine ⟨?_,ok.equal⟩
  intro es get
  have copied : Fields m a reg c 0 es := by
    intro j e read active
    have avail := live.2 es (List.mem_of_getElem? get) e (List.mem_of_getElem? read)
    rw [Nat.zero_add]
    exact materialized prior avail (ok.returned es get e (List.mem_of_getElem? read))
      (ok.argument allowed tag ordinary get read active)
  exact copied.list.inputs (Preserved.self _)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
