module
public import FormalProof4FHE.HasteBoots.WhirHonestPhysical

@[expose] public section
/-! Generate normalized cubic messages for each GKR layer.
For a fixed oracle the current and later coordinates are unused. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLayerMessages
open WhirGoldFour (K two)
open WhirGateCubic (Low Vec cut)
open WhirGateSteps (Msg horner boolean line total split_sum)
open WhirGateMessages (coeff read)
open WhirGateMask (Cube)
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain Index claim)
open WhirGkrRewind (Level oracle)
noncomputable section

variable {k : ℕ} (f : Vec k → K) (z : Vec k)

def normalized (i : Fin k) (x : K) := ((2 : K)^(i.val+1))⁻¹ * line f z i x

def Cubic := ∀ i, Low 3 (normalized f z i)

def message (h : Cubic f z) (i : Fin k) := coeff _ (h i)

theorem causal (z' : Vec k) (h : Cubic f z) (h' : Cubic f z') (i : Fin k)
    (prior : ∀ j < i, z j = z' j) : message f z h i = message f z' h' i := by
  have eq (b : Cube k) (x : K) : cut z i b x = cut z' i b x := by
    funext j
    by_cases lt : j < i
    · rw [cut,cut,ite_eq_left lt,ite_eq_left lt,prior j lt]
    · rw [cut,cut,ite_eq_right lt,ite_eq_right lt]
  have same : normalized f z i = normalized f z' i := by
    funext x
    simp only [normalized,line,eq]
  unfold message
  exact (show ∀ (u v : K → K) (a : Low 3 u) (b : Low 3 v), u = v → coeff u a = coeff v b
    from fun _ _ _ _ e => by subst_vars; rfl) _ _ _ _ same

def partialSum (j : ℕ) := ((2 : K)^j)⁻¹ * total f z j

theorem eval (h : Cubic f z) (i : Fin k) (x : K) :
    2^(i.val+1) * horner (message f z h i) x = line f z i x := by
  rw [message,read,normalized,mul_inv_cancel_left₀ (pow_ne_zero _ two)]

theorem before (h : Cubic f z) (i : Fin k) :
    boolean (message f z h i) = partialSum f z i.val := by
  apply mul_left_cancel₀ (pow_ne_zero (i.val+1) two)
  rw [← WhirGateSteps.endpoints,mul_add,eval,eval,split_sum,partialSum,pow_succ,
    mul_comm _ (2 : K),mul_assoc,mul_inv_cancel_left₀ (pow_ne_zero _ two)]

theorem after (h : Cubic f z) (i : Fin k) :
    horner (message f z h i) (z i) = partialSum f z (i.val+1) := by
  rw [message,read,normalized,partialSum]
  simp only [total,WhirGateSteps.next,line]

theorem finish : partialSum f z k = f z := by
  simp [partialSum,total,WhirGateSteps.full,Cube,inv_mul_cancel_left₀ (pow_ne_zero _ two)]

variable {n m : ℕ} {s : Setup} (c : Chain s n m) (j : Index s) (a : Memory)
    (t : Level s (j.val+1+1))

theorem degree : Cubic (oracle c j a t) (c.layers j).rho := fun i =>
  WhirGateCubic.mul (WhirGateCubic.const (d := 0) _)
    (WhirGateCubic.sums (fun u x => oracle c j a t (cut (c.layers j).rho i u x))
      (WhirGkrRewind.degree c j a t i))

def polys := message _ _ (degree c j a t)

theorem state (eq : (c.layers j).poly = polys c j a t) (i : ℕ) (le : i ≤ j.val+1) :
    claim c j i = partialSum (oracle c j a t) (c.layers j).rho i := by
  cases i with
  | zero =>
    rw [claim,eq,polys,before]
    rfl
  | succ i =>
    rw [WhirGkrLayout.transition c j ⟨i,le⟩,eq,polys,after]

theorem checks (eq : (c.layers j).poly = polys c j a t) : WhirGkrLayout.Checks c j := by
  intro i
  rw [state c j a t eq _ i.isLt.le,eq,polys,before]

end
end FormalProof4FHE.HasteBoots.WhirHonestLayerMessages
