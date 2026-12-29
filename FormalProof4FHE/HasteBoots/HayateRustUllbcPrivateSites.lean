module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcCallPrefix

@[expose] public section
/-!
# Every primary reference to a private body is a raw call
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPrivateSites

open HayateRustSource (sourceBody count siteHooks releaseLayout)
open HayateRustUllbcHeap (Heap Datum Address)
open HayateRustUllbcCall (Request Service)
open HayateRustUllbc (BasicBlock Invocation End)
open HayateRustUllbcPhases (Phase Action invocation phases instructions ending localStep)
open HayateRustUllbcProjection (callee terminator statements regular Hook)
open HayateRustUllbcSchedule (schedule clear)
open HayateRustUllbcBlock (tick)
open HayateRustUllbcCallSites (primary)
open HayateRustWordFlow (calls)
open HayateRustMir (Callee Instruction Statement SiteRef Poll)
open HayateRustUllbcCallPosition (Head located)
open HayateRustUllbcDriver (Next Handler invoke block)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcCallPrefix (name)
open HayateRustUllbc (Value Place Step)
open HayateRustUllbcProjection (assignment lower)
open HayateRustReturnValues (target)
open HayateRustUllbcCallSites (body)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {p : Phase} {op : Instruction} {inv : Invocation} {f : Callee}
    {i d j k u : Nat} {bb : BasicBlock} {ds : List Nat} {ref : SiteRef}
    {lib : Service} {mem after : Heap} {how : Poll} {job : Option SiteRef}
variable {S : Type} {h : Handler S} {s : S} {dis : Dispose} {step : Next S}
    {init out : Heap} {label : Hook}
/-- A comparison or return annotation cannot designate an internal
    callee. Such a call would have no raw Rust terminator to run. -/
def virtual (i : Nat) : Hook → Bool
  | .comparison r | .result r | .trailer r => (body i r).isNone
  | _ => true

set_option maxHeartbeats 76000000 in
set_option maxRecDepth 94000 in
theorem verified :
    (List.range count).all (fun i => (sourceBody i).blocks.all fun b =>
      virtual i (siteHooks i b.number)) = true := by decide +kernel

theorem real (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (internal : target i ref = .body j) :
    siteHooks i bb.number ≠ .comparison ref ∧ siteHooks i bb.number ≠ .result ref ∧
      siteHooks i bb.number ≠ .trailer ref := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp verified i (List.mem_range.mpr top)) bb hit
  refine ⟨?_,?_,?_⟩
  all_goals
    intro e
    simp only [e,virtual,body,internal] at h
    contradiction

theorem compared (last : Bool) (dst : Place) (v : Value)
    (h : name (assignment releaseLayout label last dst v).interpret = some ref) :
    label = .comparison ref := by
  unfold assignment at h
  dsimp only at h
  repeat' first | contradiction | split at h | cases h; rfl

theorem local_name (xs : List Step)
    (hit : op ∈ (statements releaseLayout label xs).map Statement.interpret)
    (h : name op = some ref) : label = .comparison ref := by
  induction xs with
  | nil => contradiction
  | cons st xs ih =>
    rw [statements] at hit
    cases st <;> simp only [lower,List.map_cons,List.mem_cons] at hit
    all_goals first
      | exact ih hit
      | rcases hit with rfl | more
        · first | contradiction | exact compared _ _ _ h
        · exact ih more

theorem terminal {ds : List Nat}
    (ph : (invocation ds inv f)[k]? = some p) (pos : (f.interpret d)[k]? = some op)
    (h : name op = some ref) : Head p op inv := by
  cases k with
  | zero =>
    cases f <;> cases ph <;> cases pos <;> first
      | contradiction
      | exact .inspect rfl
      | exact .invoke rfl
  | succ k =>
    cases k <;> cases f <;> first | contradiction | cases pos; contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPrivateSites
