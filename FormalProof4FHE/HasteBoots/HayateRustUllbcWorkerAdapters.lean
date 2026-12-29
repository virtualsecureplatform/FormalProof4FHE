module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerSites

@[expose] public section
/-!
# Route iterator adapters to the local evaluator and preserve monitored calls
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerAdapters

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
open HayateRustUllbcWorkerSites
open HayateRustUllbcLocalLibrary (replay restrict local_call)
open HayateRustUllbcCall (prepared)
open HayateRustUllbcResult (imports)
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
theorem direct (args : prepare mem inv = some (req,after)) :
    (match req.func with
     | .direct d => some d
     | _ => none) =
    (match inv.func with
     | .direct d _ => some d
     | _ => none) := by
  obtain ⟨_,_,cur,ok,_⟩ := prepared args
  rcases req with ⟨call,f,values⟩
  cases e : inv.func <;> rw [e,HayateRustUllbcCall.resolve] at ok <;>
    first | cases ok; rfl | skip
  obtain ⟨⟨value,_⟩,_,got⟩ := Option.bind_eq_some_iff.mp ok
  cases value <;> first | contradiction | cases got; rfl

theorem not_result (args : prepare mem inv = some (req,after)) (free : fn inv.func = none)
    (actual : req.func = .direct d) : resultImplementation d = none := by
  have h := direct args
  rw [actual] at h
  cases e : inv.func <;> rw [e] at h free <;> try contradiction
  cases h
  simpa [fn] using free
theorem active (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (onSite : primary (siteHooks i bb.number) = some ref)
    (args : prepare mem inv = some (req,after)) :
    library p lib child i bb.number s after req = lib child i bb.number s after req := by
  have free := clean top hit term onSite
  cases actual : req.func <;> simp only [library,imports,restrict,onSite,actual]
  rw [not_result args free actual]

theorem converted (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (label : raw inv.func = some op)
    (args : prepare mem inv = some (req,after)) :
    handler (library (producing p) lib) cleanup fuel depth i bb.number s after req =
      (producer op after req.values).map (fun v => (v,s)) := by
  obtain ⟨idle,free,_⟩ := off top hit term label
  rw [local_call top hit idle term args]
  have h := direct args
  cases e : inv.func <;> rw [e] at h label <;> try contradiction
  cases actual : req.func <;> rw [actual] at h <;> try contradiction
  cases h
  unfold raw at label
  simp only [replay,actual,not_result args free actual,producing,label]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerAdapters
