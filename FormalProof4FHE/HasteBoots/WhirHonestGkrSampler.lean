module
public import FormalProof4FHE.HasteBoots.WhirHonestGkrSweep

@[expose] public section
/-! Derive the initial mu, mask challenge and full sequence of layer
coordinates. The input chain supplies no GKR challenge values. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGkrSampler
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirOtp (Memory)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags write)
open WhirHonestGkrFrames (wires)
open WhirHonestGkrSweep (sweep)
open WhirGkrExecution (muTag zkTag maskFrame execute draws)
open WhirForkExecution (Check next scalar Passed)
open WhirHonestLoop (Run parts pure_run)
noncomputable section

variable {s : Setup} {n m r : ℕ} (pr : Digest) (fuel : ℕ) (c : Chain s n m)
    (a : Memory) (x : Plan s r) (f : Flags s)

def seed (mu zk : K) : Chain s n m :=
  { c with mu, zk, layers := fun _ => ⟨0,fun _ _ => 0,fun _ => 0,fun _ _ _ => 0,0⟩ }

def generate (pre : Input) : Check (Input × Chain s n m) :=
  next (scalar pr fuel muTag pre) fun first =>
  next (scalar pr fuel zkTag (first.1 ++ maskFrame s)) fun zk =>
  sweep pr fuel a x f (List.finRange s.layers) (seed c first.2 zk.2) zk.1

variable {w : World} {obs : List Observation} {pre post : Input} {d : Chain s n m}

theorem stage (h : Run w (generate pr fuel c a x f pre) (post,d) obs) : c.stage = d.stage := by
  unfold generate at h
  obtain ⟨_,_,_,_,h1,rfl⟩ := parts h
  obtain ⟨_,_,_,_,h2,rfl⟩ := parts h1
  exact (WhirHonestGkrSweep.preserves pr fuel a x f _ 0 (fun _ _ => Nat.zero_le _) h2).stage

theorem replay (h : Run w (generate pr fuel c a x f pre) (post,d) obs) :
    Run w (execute pr fuel (wires d a x f) pre) (post,draws (write d a x f)) obs := by
  unfold generate at h
  obtain ⟨first,_,_,hmu,h1,rfl⟩ := parts h
  obtain ⟨zk,_,ys,hzk,h2,rfl⟩ := parts h1
  have prefixEq := WhirHonestGkrSweep.preserves pr fuel a x f _ 0 (fun _ _ => Nat.zero_le _) h2
  have e : first.2 = (write d a x f).mu := prefixEq.mu
  have g : zk.2 = (write d a x f).zk := prefixEq.zk
  have layers := WhirHonestGkrSweep.all_layers pr fuel a x f h2
  rw [execute,← List.append_nil ys]
  refine WhirHonestLoop.join hmu (WhirHonestLoop.join hzk (WhirHonestLoop.join layers ?_))
  rw [e,g]
  exact pure_run _ _

theorem passed (h : Run w (generate pr fuel c a x f pre) (post,d) obs) :
    Passed w obs (execute pr fuel (wires d a x f) pre) (post,draws (write d a x f)) := by
  have ok := replay pr fuel c a x f h
  unfold Run at ok
  rw [Passed,ok]
  exact ⟨rfl,List.Sublist.refl _⟩

theorem extends_input (h : Run w (generate pr fuel c a x f pre) (post,d) obs) :
    pre <+: post :=
  (WhirGkrExecution.executed pr fuel _ (passed pr fuel c a x f h)).1

theorem package {data : WhirGkrTerminal.Data s} {cfg : WhirStageReader.Spec data.shape.extra r}
    (b : WhirStageReader.Branch d data cfg) (msg : WhirTerminalWire.Message data)
    (h : Run w (generate pr fuel c a x f pre) (post,d) obs) :
    Run w (execute pr fuel (WhirHonestPackageWriter.terminal a b x f msg).layers pre)
      (post,draws (write d a x f)) obs :=
  replay pr fuel c a x f h

end
end FormalProof4FHE.HasteBoots.WhirHonestGkrSampler
