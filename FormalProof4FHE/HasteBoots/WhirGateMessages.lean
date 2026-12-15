module
public import FormalProof4FHE.HasteBoots.WhirGateHonest

@[expose] public section
/-! Honest cubic messages depend only on the challenges preceding
their own round. Normalize by the repeated Boolean coordinates. -/
namespace FormalProof4FHE.HasteBoots.WhirGateMessages
open WhirGoldFour (K two)
open WhirGateCubic (Low Vec cut masked cubic)
open WhirGateSteps (Msg horner boolean endpoints line total split_sum)
open WhirGateLayout (Circuit)
open WhirOtp (Memory)
open Finset
noncomputable section

variable {k n m : ℕ}

theorem represent {f : K → K} (h : Low 3 f) : ∃ p : Msg, ∀ x, horner p x = f x := by
  obtain ⟨q,degree,eq⟩ := h
  refine ⟨fun i => q.coeff i.val,fun x => ?_⟩
  rw [← eq,q.eval_eq_sum_range' (show q.natDegree < 4 from Nat.lt_succ_of_le degree)]
  change q.coeff 0 + x * (q.coeff 1 + x * (q.coeff 2 + x * q.coeff 3)) = _
  simp only [sum_range_succ,sum_range_zero]
  ring

def coeff (f : K → K) (h : Low 3 f) : Msg := Classical.choose (represent h)

theorem read (f : K → K) (h : Low 3 f) (x : K) : horner (coeff f h) x = f x :=
  Classical.choose_spec (represent h) x

private theorem same {f g : K → K} (h : Low 3 f) (t : Low 3 g) (e : ∀ x, f x = g x) :
    coeff f h = coeff g t := by
  obtain rfl := funext e
  rfl

variable (c : Circuit n m k) (a g : Memory) (r : Vec k) (rho : K) (z : Vec k)

def normalized (i : Fin k) (x : K) :=
  ((2 : K)^(i.val+1))⁻¹ * line (masked c a g r rho) z i x

theorem degree (i : Fin k) : Low 3 (normalized c a g r rho z i) :=
  WhirGateCubic.mul (WhirGateCubic.const (d := 0) _)
    (WhirGateCubic.sums (fun u x => masked c a g r rho (cut z i u x))
      (fun u => cubic z i u c a g r rho))

def message (i : Fin k) := coeff _ (degree c a g r rho z i)

theorem causal (z' : Vec k) (i : Fin k) (prior : ∀ j < i, z j = z' j) :
    message c a g r rho z i = message c a g r rho z' i := by
  apply same
  intro x
  have eq (b : WhirGateMask.Cube k) : cut z i b x = cut z' i b x := by
    funext j
    by_cases lt : j < i
    · rw [cut,cut,ite_eq_left lt,ite_eq_left lt,prior j lt]
    · rw [cut,cut,ite_eq_right lt,ite_eq_right lt]
  simp only [normalized,line,eq]

theorem eval (i : Fin k) (x : K) :
    2^(i.val+1) * horner (message c a g r rho z i) x = line (masked c a g r rho) z i x := by
  rw [message,read,normalized,mul_inv_cancel_left₀ (pow_ne_zero _ two)]

def claim (j : ℕ) := ((2 : K)^j)⁻¹ * total (masked c a g r rho) z j

theorem before (i : Fin k) :
    boolean (message c a g r rho z i) = claim c a g r rho z i.val := by
  apply mul_left_cancel₀ (pow_ne_zero (i.val+1) two)
  rw [← endpoints,mul_add,eval,eval,split_sum,claim,pow_succ,mul_comm _ (2 : K),
    mul_assoc,mul_inv_cancel_left₀ (pow_ne_zero _ two)]

theorem after (i : Fin k) :
    horner (message c a g r rho z i) (z i) = claim c a g r rho z (i.val+1) := by
  apply mul_left_cancel₀ (pow_ne_zero (i.val+1) two)
  rw [eval,claim,mul_inv_cancel_left₀ (pow_ne_zero _ two)]
  simp only [total,WhirGateSteps.next,line]

theorem finish : claim c a g r rho z k = masked c a g r rho z := by
  simp [claim,total,WhirGateSteps.full,WhirGateMask.Cube,inv_mul_cancel_left₀ (pow_ne_zero _ two)]

theorem start : claim c a (WhirPbsWord.memory c a) r rho z 0 =
    rho * WhirGateLayout.maskValue a c.gm (WhirGateLayout.sw (k := k)) := by
  simp only [claim,total,WhirGateSteps.empty_point,pow_zero,inv_one,one_mul,WhirGateHonest.start]

end
end FormalProof4FHE.HasteBoots.WhirGateMessages
