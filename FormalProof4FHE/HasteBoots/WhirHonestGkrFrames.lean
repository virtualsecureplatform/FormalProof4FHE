module
public import FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix

@[expose] public section
/-! Construct each sumcheck request before drawing its coordinate.
Use the verifier's encoding and recurrence. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGkrFrames
open WhirGoldFour (K)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain Index Layer)
open WhirGateCubic (Vec)
open WhirOtp (Memory)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags write)
open WhirHonestGkrPrefix (Prefix)
open WhirHonestBatch (pack unpack)
open WhirGkrExecution (Wire Wires step frame)
open WhirGateWire (values)
open WhirGateSteps (boolean)
open WhirForkExecution (prior)
open WhirHonestLoop (Frames Causal)
noncomputable section

variable {s : Setup} {n m r : ℕ} (c : Chain s n m) (a : Memory) (x : Plan s r)
    (f : Flags s) (j : Index s)

def encode {k : ℕ} (l : Layer s k) : Wire s k :=
  ⟨fun i => pack (l.poly i),l.children⟩

def wires : Wires s := fun i => encode ((write c a x f).layers i)

def put (alpha : K) (rho : Vec (j.val+1)) (mu : K) : Chain s n m :=
  {c with layers := Function.update c.layers j {c.layers j with alpha, rho, mu}}

variable (alpha : K) (rho : Vec (j.val+1)) (mu : K)

theorem earlier : Prefix c (put c j alpha rho mu) j.val := by
  refine ⟨rfl,rfl,rfl,fun i lt => ?_⟩
  exact (Function.update_of_ne (show i ≠ j from ne_of_lt lt) _ _).symm

theorem current :
    (put c j alpha rho mu).layers j = {c.layers j with alpha, rho, mu} :=
  Function.update_self _ _ _

theorem unchanged {d : Chain s n m} (h : Prefix c d (j.val+1)) :
    wires c a x f j = wires d a x f j :=
  congrArg encode (WhirHonestGkrPrefix.layer a x f j h)

def frames : Frames (j.val+1) := fun z => step (wires (put c j alpha z 0) a x f) j

theorem steps (v : Vec (j.val+1)) (i : Fin (j.val+1)) (h : ∀ l < i, rho l = v l) :
    step (wires (put c j alpha rho mu) a x f) j i = frames c a x f j alpha v i := by
  have eq : Prefix (put c j alpha rho mu) (put c j alpha v 0) j.val := by
    refine ⟨rfl,rfl,rfl,fun l lt => ?_⟩
    exact ((earlier c j alpha rho mu).layers l lt).symm.trans
      ((earlier c j alpha v 0).layers l lt)
  have poly := WhirHonestGkrPrefix.poly a x f j eq (by rw [current,current]) i
    (by rw [current,current]; exact h)
  simp only [frames,step,wires,encode,poly]

theorem causal : Causal (frames c a x f j alpha) :=
  fun u v i h => steps c a x f j alpha u 0 v i h

theorem child_frame :
    frame (wires (put c j alpha rho mu) a x f) j =
      frame (wires (put c j alpha rho 0) a x f) j := by
  have eq : Prefix (put c j alpha rho mu) (put c j alpha rho 0) j.val := by
    refine ⟨rfl,rfl,rfl,fun l lt => ?_⟩
    exact ((earlier c j alpha rho mu).layers l lt).symm.trans
      ((earlier c j alpha rho 0).layers l lt)
  have kids := WhirHonestGkrPrefix.children a x f j eq (by rw [current,current])
  simp only [frame,wires,encode,kids]

theorem valid (i : Fin (j.val+1)) :
    let w := wires c a x f
    let z := (c.layers j).rho
    (step w j i).valid (prior (step w j) z (boolean (values ((w j).poly 0))) i) := by
  let d := write c a x f
  have eq := WhirHonestLayerMessages.checks d j a _ (WhirHonestChainWriter.polys c a x f j) i
  simp only [step,wires,encode,unpack,prior]
  rw [eq]
  split
  next h => rw [h,WhirGkrLayout.claim]
  next h =>
    let u : Fin (j.val+1) := ⟨i.val-1,by omega⟩
    have hi : i.val = u.val+1 := by dsimp [u]; omega
    conv => lhs; rw [hi,WhirGkrLayout.transition]
    rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestGkrFrames
