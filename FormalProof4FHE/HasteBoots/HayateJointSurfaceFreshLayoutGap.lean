module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLocalRun

@[expose] public section
/-! The layout slice is the only erased argument of any selected primitive. -/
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

def holeAt (es : List Expr) (idx : Nat) : Bool :=
  match es[idx]? with
  | some .hole => true
  | _ => false

def admissibleGap (name : String) (j : Nat) : Bool :=
  name == HayateRustSchedule.checker && j == 11

def gapBlock (i : Nat) (b : HayateRustMir.Block) :=
  match label i b.number with
  | none => true
  | some ref =>
    match serviceName i ref.letter with
    | none => true
    | some k =>
      let es := formula i ref.letter
      (List.range es.length).all fun j => !holeAt es j || admissibleGap k j

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 120000 in
theorem gap_blocks :
    (List.range count).all (fun i => (methods i).blocks.all (gapBlock i)) = true := by
  decide +kernel

theorem only_layout (top : i < count) (valid : p.Valid h cleanup i)
    (tag : label i p.number = some ref) (service : serviceName i ref.letter = some name)
    (read : (formula i ref.letter)[idx]? = some .hole) :
    name = HayateRustSchedule.checker ∧ idx = 11 := by
  have cert := List.all_eq_true.mp (List.all_eq_true.mp gap_blocks i (List.mem_range.mpr top))
    p.code (List.mem_of_find?_eq_some valid.project)
  have eq := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  simp only [gapBlock,← eq,tag,service] at cert
  have inside : idx < (formula i ref.letter).length :=
    (List.getElem?_eq_some_iff.mp read).choose
  have legal := List.all_eq_true.mp cert idx (List.mem_range.mpr inside)
  simpa [holeAt,read,admissibleGap] using legal

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
