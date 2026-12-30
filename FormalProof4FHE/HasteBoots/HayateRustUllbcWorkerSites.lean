module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerInputs

@[expose] public section
/-!
# Check all parallel input conversions and disjointness from Result dispatch
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerSites

open HayateRustSource (sourceBody siteHooks count resultImplementation workerImplementation
  workerRange workerResult workerProducer Producer releaseLayout)
open HayateRustUllbc (BasicBlock Invocation Target Operand)
open HayateRustUllbcCall (Request Reply Service Function prepare)
open HayateRustUllbcHeap (Datum Heap Address Root)
open HayateRustUllbcStore (replace)
open HayateRustUllbcStack (Child Imports Frame handler children)
open HayateRustUllbcExit (Dispose success)
open HayateRustUllbcLocalLibrary (Local library observer)
open HayateRustUllbcWorkerTargets (resolve)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcTargets (implementation)
open HayateRustMir (SiteRef)
open HayateRustUllbcWorkerInputs
open HayateRustUllbcResultSites (fn external)
open HayateRustUllbcInput (call)
open HayateRustUllbcProjection (Hook)
open HayateRustUllbcMove (take takeAll cons moved)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d u n c fuel depth : Nat} {bb : BasicBlock} {inv : Invocation}
    {mem after out : Heap} {s t : S} {req : Request} {ans : Reply}
    {lib : Imports S} {cleanup : Dispose} {child : Child S} {ref job : SiteRef}
    {enumerated : Bool} {p : Local} {op : Producer}
variable {xs : List Datum}
variable {a : Plan} {f : Function} {l : Nat}
def raw : Target → Option Producer
  | .direct d _ => workerProducer d
  | _ => none

def adapter : Producer → String
  | .borrow => "rayon::iter::impl::par_iter"
  | .enumerate => "rayon::iter::IndexedParallelIterator::enumerate"
  | .range => "rayon::range::impl::into_par_iter"

def movedPair : List Operand → Bool
  | [.move (.slot i _),.move (.slot j _)] => i != j
  | _ => false
def valid (i : Nat) (b : BasicBlock) :=
  match b.exit with
  | .call inv .. =>
    let site := siteHooks i b.number
    let worker := match site with | .worker .. => movedPair inv.args | _ => true
    let active := (primary site).isSome
    let input := match raw inv.func with
      | some op =>
        !active && (fn inv.func).isNone && external (call inv) &&
          inv.func.path == adapter op && inv.args.length == 1
      | none => ![Producer.borrow,.enumerate,.range].any (fun op => inv.func.path == adapter op)
    worker && (!active || (fn inv.func).isNone) && input
  | _ => true

def sites :=
  (List.range count).flatMap fun i => (sourceBody i).blocks.filterMap fun b =>
    match b.exit with
    | .call inv .. => (raw inv.func).map (fun op => (i,b.number,op))
    | _ => none

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 180000 in
theorem verified :
    (List.range count).all (fun i => (sourceBody i).blocks.all (valid i)) = true ∧
    sites = [(35,260,.borrow),(35,263,.enumerate),(39,260,.borrow),(39,263,.enumerate),
      (125,260,.borrow),(125,263,.enumerate),(132,2,.range)] ∧
    releaseLayout.resultDecl workerResult = true := by decide +kernel
theorem block (top : i < count) (hit : bb ∈ (sourceBody i).blocks) :
    valid i bb = true :=
  List.all_eq_true.mp (List.all_eq_true.mp verified.1 i (List.mem_range.mpr top)) bb hit

theorem clean (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (onSite : primary (siteHooks i bb.number) = some ref) :
    fn inv.func = none := by
  have h := block top hit
  simp only [valid,term,onSite,Option.isSome_some,Bool.not_true,Bool.false_or,
    Bool.and_eq_true] at h
  exact Option.isNone_iff_eq_none.mp h.1.2

theorem off (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (selected : raw inv.func = some op) :
    primary (siteHooks i bb.number) = none ∧ fn inv.func = none ∧
      inv.func.path = adapter op ∧ inv.args.length = 1 := by
  have h := block top hit
  simp only [valid,term,selected,Bool.and_eq_true,Bool.not_eq_true',
    beq_iff_eq,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at h
  exact ⟨h.2.1.1.1.1,h.2.1.1.1.2,h.2.1.2,h.2.2⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerSites
