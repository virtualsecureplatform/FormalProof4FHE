module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSelection

@[expose] public section
/-! A frame condition with no per-operand witness for ordinary invocations. -/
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

/-- These checks only inspect the selected comparisons, return values,
equalities and supplied method arguments. The caller can specialize
the remaining obligation on live foreign calls. -/
abbrev Requirement (α S : Type) := Nat → Call α → Passage S → Nat → String → Prop

variable {need : Requirement α S}

structure Matches (q : Projection α S) (m : Model α) (pick : Decode α S)
    (need : Requirement α S) (i : Nat) (a : Call α) (p : Passage S) : Prop where
  test : ∀ g, Tick.test g ∈ p.notes i (markAt pick i a p) →
    ∀ env, Allowed q i a env → g.admits (eval m a env g.expr).tag = true
  values : ∀ ref, Tick.call ref true (markAt pick i a p) ∈ p.notes i (markAt pick i a p) →
    ∀ env, Allowed q i a env → Fits q m i a p ref (pick i a p) env
  service : ∀ ref, Tick.call ref true (markAt pick i a p) ∈ p.notes i (markAt pick i a p) →
    ∀ name, (site i ref).target = .foreign name → name ∈ primitiveNames →
      need i a p ref.letter name

def Reconstructed (q : Projection α S) (lib : Imports S) (pick : Decode α S)
    (entry : Input α S) (m : Model α) (need : Requirement α S) :=
  ∀ fuel depth i x mem xs post ans y a ps,
    VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps →
      ∀ p ∈ ps, Matches q m pick need i a p

theorem Reconstructed.initialized (data : Reconstructed q lib pick entry m need)
    (boundary : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps) :
    Initialized (methods i) m a (fun _ => none) (journal i (markAt pick i a) ps) := by
  apply from_walk (slots_checked i) (frame_walk boundary visit) _ x
  intro g hit
  obtain ⟨step,member,test⟩ := List.mem_flatMap.mp hit
  have read := data _ _ _ _ _ _ _ _ _ _ _ visit step member
  exact ⟨complete (q.results i a),read.test g test _ (.inr rfl)⟩

theorem Matches.comparisons (data : Matches q m pick need i a p)
    (same : SameCalls q m pick) (valid : p.Valid h cleanup i) (top : i < count)
    (prior : wrapper i = false → Preserved reg (complete (q.results i a)))
    (avail : Initialized (methods i) m a reg (p.notes i (markAt pick i a p) ++ rest)) :
    Comparisons (methods i) m a reg (p.notes i (markAt pick i a p)) := by
  intro before g after cut
  obtain ⟨env,allowed,known⟩ := Allowed.extend q i a _
    (same.probe valid top prior cut)
  have checked := data.test g (by rw [cut];exact List.mem_append_right _ List.mem_cons_self)
    env allowed
  rw [HayateRustOperands.evaluate,(avail.test cut).stable known,as_total]
  exact checked

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
