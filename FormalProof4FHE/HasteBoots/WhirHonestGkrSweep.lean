module
public import FormalProof4FHE.HasteBoots.WhirHonestGkrLayer
public import Mathlib.Data.List.Sort

@[expose] public section
/-! Execute the layers in increasing order. Replay uses the completed
chain even for the earliest requests. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGkrSweep
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain Index)
open WhirOtp (Memory)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags write)
open WhirHonestGkrPrefix (Prefix)
open WhirHonestGkrFrames (wires)
open WhirGkrExecution (run)
open WhirForkExecution (Check next)
open WhirHonestLoop (Run parts pure_run)
noncomputable section

variable {s : Setup} {n m r : ℕ} (pr : Digest) (fuel : ℕ)
    (a : Memory) (x : Plan s r) (f : Flags s)

def sweep : List (Index s) → Chain s n m → Input → Check (Input × Chain s n m)
  | [], c, pre => .pure (some (pre,c))
  | j :: js, c, pre =>
    next (WhirHonestGkrLayer.generate pr fuel c a x f j pre) fun out =>
    sweep js out.2 out.1

variable {w : World} {obs : List Observation} {pre post : Input} {c d : Chain s n m}
    (js : List (Index s))

theorem preserves (k : ℕ) (bound : ∀ i ∈ js, k ≤ i.val)
    (h : Run w (sweep pr fuel a x f js c pre) (post,d) obs) : Prefix c d k := by
  induction js generalizing c pre obs with
  | nil =>
    rw [sweep] at h
    obtain ⟨eq,_⟩ := WhirHonestLoop.done h
    cases eq
    exact WhirHonestGkrPrefix.refl _ _
  | cons j js ih =>
    rw [sweep] at h
    obtain ⟨⟨mid,b⟩,_,_,one,more,rfl⟩ := parts h
    have early := WhirHonestGkrLayer.preserves pr fuel c a x f j one
    exact WhirHonestGkrPrefix.trans
      (WhirHonestGkrPrefix.shorten early (bound j (List.mem_cons_self ..)))
      (ih (fun i hi => bound i (List.mem_cons_of_mem _ hi)) more)

theorem replay (order : js.Pairwise (· < ·))
    (h : Run w (sweep pr fuel a x f js c pre) (post,d) obs) :
    ∃ layers, Run w (run pr fuel (wires d a x f) js pre) (post,layers) obs ∧
      ∀ j ∈ js, layers j = (write d a x f).layers j := by
  induction js generalizing c pre obs with
  | nil =>
    rw [sweep] at h
    obtain ⟨eq,rfl⟩ := WhirHonestLoop.done h
    cases eq
    rw [run]
    exact ⟨_,pure_run _ _,by simp⟩
  | cons j js ih =>
    obtain ⟨lt,ord⟩ := List.pairwise_cons.mp order
    rw [sweep] at h
    obtain ⟨⟨mid,b⟩,xs,ys,one,more,rfl⟩ := parts h
    have before := preserves pr fuel a x f js (j.val+1) (fun i hi => lt i hi) more
    have first := WhirHonestGkrLayer.replay pr fuel c a x f j one
    rw [WhirHonestGkrLayer.matching pr fuel j
      (WhirHonestGkrFrames.unchanged b a x f j before),
      WhirHonestGkrPrefix.layer a x f j before] at first
    obtain ⟨tail,ok,eq⟩ := ih ord more
    refine ⟨Function.update tail j ((write d a x f).layers j),?_,?_⟩
    · rw [run,← List.append_nil ys]
      exact WhirHonestLoop.join first (WhirHonestLoop.join ok (pure_run _ _))
    · intro i hi
      by_cases same : i = j
      · subst i
        rw [Function.update_self]
      rw [Function.update_of_ne same]
      exact eq i ((List.mem_cons.mp hi).resolve_left same)

theorem all_layers
    (h : Run w (sweep pr fuel a x f (List.finRange s.layers) c pre) (post,d) obs) :
    Run w (run pr fuel (wires d a x f) (List.finRange s.layers) pre)
      (post,(write d a x f).layers) obs := by
  obtain ⟨ls,ok,eq⟩ := replay pr fuel a x f _ (List.sortedLT_finRange _).pairwise h
  rw [show (write d a x f).layers = ls from funext fun i => (eq i (by simp)).symm]
  exact ok

end
end FormalProof4FHE.HasteBoots.WhirHonestGkrSweep
