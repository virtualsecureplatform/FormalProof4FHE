module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcCallPosition

@[expose] public section
/-!
# Recover a stateful invocation from the prefix of a monitored block
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcCallPrefix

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
def name : Instruction → Option SiteRef
  | .visit ref | .invoke ref .. => some ref
  | _ => none

theorem unnamed (inv : Invocation) (d : Nat) :
    (((regular inv).interpret d)[0]?).bind name = none := by
  unfold regular
  dsimp only
  repeat' first | rfl | split

theorem callee_label (inv : Invocation) (label : Hook) (d : Nat)
    (first : ((callee releaseLayout label inv).interpret d)[0]? = some op)
    (site : name op = some ref) : primary label = some ref := by
  have read :
      (((callee releaseLayout label inv).interpret d)[0]?).bind name = some ref := by
    rw [first]; exact site
  unfold callee at read
  split at read
  · contradiction
  cases label <;> try exact read
  all_goals first
    | exact ((Option.some_ne_none ref) (read.symm.trans (unnamed inv d))).elim
    | simp only at read; split at read <;> exact read

theorem site (ph : (phases i bb)[k]? = some p) (pos : (instructions i bb)[k]? = some op)
    (seen : Head p op inv) (label : name op = some ref) :
    primary (siteHooks i bb.number) = some ref := by
  obtain ⟨_,_,_,_,_,first⟩ := located ph pos seen
  exact callee_label _ _ _ first label

/-- Replay all local instructions followed by the pending StorageDead
    operations, right up to the prepared call. -/
theorem before_call (ph : (phases i bb)[k]? = some p)
    (pos : (instructions i bb)[k]? = some op) (seen : Head p op inv)
    (prior : ((phases i bb).take k).foldlM (tick lib) init = some mem) :
    bb.body.foldlM HayateRustUllbcRvalue.step init = some (clear mem p.dead) := by
  obtain ⟨n,dead,_⟩ := located ph pos seen
  have width : k = ((schedule bb.body).groups.map localStep).length :=
    by rw [List.length_map,n]
  simp only [phases] at prior
  rw [width,List.take_left,HayateRustUllbcBlock.locals] at prior
  rw [← HayateRustUllbcSchedule.complete,HayateRustUllbcSchedule.run,prior,dead]
  rfl

theorem executed (ph : (phases i bb)[k]? = some p)
    (pos : (instructions i bb)[k]? = some op) (seen : Head p op inv)
    (prior : ((phases i bb).take k).foldlM (tick lib) init = some mem)
    (done : block h dis i bb init s = some step) :
    ∃ j u, bb.exit = .call inv j u ∧
      invoke h i bb.number s (clear mem p.dead) inv = some (step.heap,step.state,step.receipt) ∧
      step.pc = some j := by
  obtain ⟨_,_,j,u,term,_⟩ := located ph pos seen
  rw [block,before_call ph pos seen prior,term] at done
  simp only [Option.bind_eq_bind,Option.bind_some] at done
  obtain ⟨⟨post,t,ev⟩,call,done⟩ := Option.bind_eq_some_iff.mp done
  cases done
  exact ⟨j,u,term,call,rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcCallPrefix
