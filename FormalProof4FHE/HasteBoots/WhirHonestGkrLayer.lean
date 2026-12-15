module
public import FormalProof4FHE.HasteBoots.WhirHonestGkrFrames

@[expose] public section
/-! Sample alpha, the rho coordinates and the fold challenge in order.
The completed layer replays with exactly the same observations. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGkrLayer
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain Index)
open WhirOtp (Memory)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags write)
open WhirHonestGkrPrefix (Prefix)
open WhirHonestGkrFrames (wires put current frames)
open WhirGkrExecution (alphaTag rhoTag muTag step frame layer Wires)
open WhirGateWire (values)
open WhirGateSteps (boolean)
open WhirForkExecution (Check next scalar prior Series)
open WhirHonestLoop (Run parts done draw pure_run)
noncomputable section

variable {s : Setup} {n m r : ℕ} (pr : Digest) (fuel : ℕ) (c : Chain s n m)
    (a : Memory) (x : Plan s r) (f : Flags s) (j : Index s)

def generate (pre : Input) : Check (Input × Chain s n m) :=
  next (scalar pr fuel alphaTag pre) fun alpha =>
  next (draw pr fuel rhoTag _ (frames c a x f j alpha.2) alpha.1) fun t =>
  let tmp := put c j alpha.2 t.xs 0
  next (scalar pr fuel muTag (t.post ++ frame (wires tmp a x f) j)) fun mu =>
  .pure (some (mu.1,put c j alpha.2 t.xs mu.2))

variable {w : World} {obs : List Observation} {pre post : Input} {d : Chain s n m}

theorem preserves (h : Run w (generate pr fuel c a x f j pre) (post,d) obs) :
    Prefix c d j.val := by
  unfold generate at h
  obtain ⟨_,_,_,_,h1,rfl⟩ := parts h
  obtain ⟨_,_,_,_,h2,rfl⟩ := parts h1
  obtain ⟨_,_,_,_,h3,rfl⟩ := parts h2
  obtain ⟨eq,_⟩ := done h3
  cases eq
  exact WhirHonestGkrFrames.earlier _ _ _ _ _

theorem series (alpha mu : K) {t : Series (j.val+1)}
    (h : Run w (draw pr fuel rhoTag _ (frames c a x f j alpha) pre) t obs) :
    let wire := wires (put c j alpha t.xs mu) a x f
    Run w (WhirForkExecution.loop pr fuel rhoTag _ (step wire j) pre
      (boolean (values ((wire j).poly 0)))) t obs := by
  intro wire
  have eq : step wire j = frames c a x f j alpha t.xs :=
    funext fun i => WhirHonestGkrFrames.steps _ _ _ _ _ _ _ _ _ i (fun _ _ => rfl)
  rw [eq]
  apply WhirHonestLoop.replay pr fuel rhoTag (WhirHonestGkrFrames.causal _ _ _ _ _ _) h
  intro i
  rw [← eq]
  have ok := WhirHonestGkrFrames.valid (put c j alpha t.xs mu) a x f j i
  dsimp only at ok
  rw [current] at ok
  exact ok

theorem matching {v v' : Wires s} (eq : v j = v' j) :
    layer pr fuel v j pre = layer pr fuel v' j pre := by
  have st : step v j = step v' j := by funext i; simp only [step,eq]
  simp only [layer,st,frame,eq]

theorem replay (h : Run w (generate pr fuel c a x f j pre) (post,d) obs) :
    Run w (layer pr fuel (wires d a x f) j pre) (post,(write d a x f).layers j) obs := by
  unfold generate at h
  obtain ⟨alpha,_,_,ha,h1,rfl⟩ := parts h
  obtain ⟨t,_,_,ht,h2,rfl⟩ := parts h1
  obtain ⟨mu,_,_,hm,h3,rfl⟩ := parts h2
  obtain ⟨eq,rfl⟩ := done h3
  cases eq
  have run := series pr fuel c a x f j alpha.2 mu.2 ht
  rw [← WhirHonestGkrFrames.child_frame c a x f j alpha.2 t.xs mu.2] at hm
  unfold layer
  refine WhirHonestLoop.join ha (WhirHonestLoop.join run (WhirHonestLoop.join hm ?_))
  have pol : (fun i => values ((wires (put c j alpha.2 t.xs mu.2) a x f j).poly i)) =
      ((write (put c j alpha.2 t.xs mu.2) a x f).layers j).poly :=
    funext fun i => WhirHonestBatch.unpack _
  rw [pol]
  generalize hd : put c j alpha.2 t.xs mu.2 = tmp
  have now := current c j alpha.2 t.xs mu.2
  rw [hd] at now
  have ea : ((write tmp a x f).layers j).alpha = alpha.2 :=
    congrArg (fun l : WhirGkrLayout.Layer s (j.val+1) => l.alpha) now
  have er : ((write tmp a x f).layers j).rho = t.xs :=
    congrArg (fun l : WhirGkrLayout.Layer s (j.val+1) => l.rho) now
  have em : ((write tmp a x f).layers j).mu = mu.2 :=
    congrArg (fun l : WhirGkrLayout.Layer s (j.val+1) => l.mu) now
  rw [← ea,← er,← em]
  exact pure_run _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestGkrLayer
