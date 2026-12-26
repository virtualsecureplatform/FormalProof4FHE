module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionReplay

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionEvents
open InputIndexedOracle (Input World)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGkrLayout (Chain Index Layer)
open WhirGkrExecution (Wires muTag zkTag alphaTag rhoTag)
open WhirLookupRegistration (Setup)
open WhirForkExecution (Step Series scalar)
open WhirHonestLoop (Run parts done)
noncomputable section

open WhirNativeFractionReplay (Event Replay one concat)
variable {pr : Digest} {fuel : ℕ} {w : World} {a b : Input} {log : List Observation}

def rounds {k : ℕ} (steps : Fin k → Step) (rho : Fin k → K) :=
  List.ofFn fun i => (⟨(steps i).extra,rhoTag,rho i⟩ : Event)

theorem fromLoop {k : ℕ} {steps : Fin k → Step} {claim : K} {out : Series k}
    (h : Run w (WhirForkExecution.loop pr fuel rhoTag k steps a claim) out log) :
    Replay pr fuel w a (rounds steps out.xs) out.post log := by
  induction k generalizing a claim log with
  | zero =>
    rw [WhirForkExecution.loop] at h
    obtain ⟨rfl,rfl⟩ := done h
    rw [rounds,List.ofFn_zero]; exact .nil _
  | succ k ih =>
    rw [WhirForkExecution.loop,WhirForkExecution.guard] at h
    split at h
    · obtain ⟨⟨mid,x⟩,_,_,draw,h2,rfl⟩ := parts h
      obtain ⟨tail,_,_,rest,h3,rfl⟩ := parts h2
      obtain ⟨rfl,rfl⟩ := done h3
      simp only [rounds,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.append_nil]
      exact .next draw (ih rest)
    · change (none,[]) = (some out,log) at h
      cases h

variable {s : Setup} (wire : Wires s)

def alpha (x : K) : Event := ⟨[],alphaTag,x⟩
def fold (j : Index s) (mu : K) : Event := ⟨WhirGkrExecution.frame wire j,muTag,mu⟩
def layer (j : Index s) (l : Layer s (j.val+1)) :=
  alpha l.alpha :: (rounds (WhirGkrExecution.step wire j) l.rho ++ [fold wire j l.mu])

def layers (is : List (Index s)) (ls : WhirGkrExecution.Layers s) :=
  (is.map (fun j => layer wire j (ls j))).flatten

theorem fromLayer (j : Index s) {l : Layer s (j.val+1)}
    (h : Run w (WhirGkrExecution.layer pr fuel wire j a) (b,l) log) :
    Replay pr fuel w a (layer wire j l) b log := by
  unfold WhirGkrExecution.layer at h
  obtain ⟨⟨start,x⟩,_,_,draw,h1,rfl⟩ := parts h
  obtain ⟨series,_,_,loop,h2,rfl⟩ := parts h1
  obtain ⟨⟨last,mu⟩,_,_,endDraw,h3,rfl⟩ := parts h2
  obtain ⟨eq,rfl⟩ := done h3
  cases eq
  simp only [layer,List.append_nil]
  exact .next (by rw [show (alpha x).extra = [] from rfl,List.append_nil]; exact draw)
    (concat (fromLoop loop) (one (x := fold wire j mu) endDraw))

theorem fromLayers (js : List (Index s)) (nd : js.Nodup) {ls}
    (h : Run w (WhirGkrExecution.run pr fuel wire js a) (b,ls) log) :
    Replay pr fuel w a (layers wire js ls) b log := by
  induction js generalizing a ls log with
  | nil =>
    rw [WhirGkrExecution.run] at h
    obtain ⟨eq,rfl⟩ := done h
    cases eq; exact .nil _
  | cons j js ih =>
    rw [WhirGkrExecution.run] at h
    obtain ⟨⟨mid,x⟩,_,_,head,h1,rfl⟩ := parts h
    obtain ⟨⟨last,ls⟩,_,_,rest,h2,rfl⟩ := parts h1
    obtain ⟨eq,rfl⟩ := done h2
    cases eq
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    have tail : js.map (fun k => layer wire k (Function.update ls j x k)) =
        js.map (fun k => layer wire k (ls k)) := by
      apply List.map_congr_left
      intro k mem
      rw [Function.update_of_ne (show k ≠ j from fun e => fresh (e ▸ mem))]
    simp only [layers,List.map_cons,List.flatten_cons,Function.update_self,tail,List.append_nil]
    exact concat (fromLayer wire j head) (ih nodup rest)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionEvents
