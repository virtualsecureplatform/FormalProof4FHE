module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshReconstructed

@[expose] public section
/-! Check the dependency order of the primitives in every generated normal block. -/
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

/-- Syntax of the argument forms at the fifteen primitive methods.
A saved return may be used only after its producing block. -/
def fromEarlier (i letter : Nat) : Expr → Bool
  | .hole | .arg _ | .named _ | .size _ | .flag _ | .absent => true
  | .ret j => decide (prior i j < prior i letter)
  | .field _ v | .length v | .someValue v => fromEarlier i letter v
  | .add x y | .mul x y => fromEarlier i letter x && fromEarlier i letter y
  | _ => false

def formula (i letter : Nat) := ((methods i).sites letter).operands.headD []

def orderedForm (i : Nat) (ref : SiteRef) :=
  ref.form == 0 && !(site i ref).equal && (formula i ref.letter).all (fromEarlier i ref.letter)

def orderedBlock (i : Nat) (b : HayateRustMir.Block) :=
  match label i b.number with
  | none => true
  | some ref => !(serviceName i ref.letter).isSome || orderedForm i ref

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 120000 in
theorem ordered_blocks :
    (List.range count).all (fun i => (methods i).blocks.all (orderedBlock i)) = true := by
  decide +kernel

theorem ordered_block (top : i < count) (valid : p.Valid h cleanup i)
    (tag : label i p.number = some ref) (service : serviceName i ref.letter = some name) :
    orderedForm i ref = true := by
  have cert := List.all_eq_true.mp (List.all_eq_true.mp ordered_blocks i (List.mem_range.mpr top))
    p.code (List.mem_of_find?_eq_some valid.project)
  have eq := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  simpa [orderedBlock,← eq,tag,service] using cert

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
