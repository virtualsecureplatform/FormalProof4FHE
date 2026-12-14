module
public import FormalProof4FHE.HasteBoots.WhirGateLayout

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGateMask
open WhirGoldFour (K)
open WhirGateLayout WhirOtp Finset
noncomputable section

variable {k : ℕ}
abbrev Cube (k : ℕ) := Fin k → Bool

def point (b : Cube k) : Fin k → K := fun i => if b i then 1 else 0

def flip (k : ℕ) : Equiv.Perm (Cube k) :=
  ⟨fun b i => !(b i),fun b i => !(b i),by intro b; simp,by intro b; simp⟩

theorem half (i : Fin k) : (∑ b : Cube k, if b i then 1 else 0 : ℕ) = 2^(k-1) := by
  let f : Cube k → ℕ := fun b => if b i then 1 else 0
  have one (b : Cube k) : f b + f (flip k b) = 1 := by
    simp only [f,flip,Equiv.coe_fn_mk]
    by_cases h : b i = true <;> simp [h]
  have h := sum_congr (s₁ := univ) rfl (fun b _ => one b)
  rw [sum_add_distrib,Equiv.sum_comp (flip k) f] at h
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    smul_eq_mul,mul_one] at h
  have eq : 2^k = 2^(k-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by have := i.isLt; omega : 1 ≤ k)]
  change ∑ b, f b = _
  omega

theorem moment (i : Fin k) (p : ℕ) : (∑ b : Cube k, point b i ^ (p+1)) = 2^(k-1) := by
  have h := congrArg (fun x : ℕ => (x : K)) (half i)
  simpa [point,ite_pow] using h

theorem weights (j : Fin (1+3*k)) :
    ∑ b : Cube k, ew (point b) j = sw j := by
  by_cases h : j.val = 0
  · simp [ew,sw,h]
  · simp [ew,sw,h,moment]

theorem boolean_sum (a : Memory) (off : ℕ) :
    ∑ b : Cube k, maskValue a off (ew (point b)) = maskValue a off (sw (k := k)) := by
  unfold maskValue
  rw [sum_comm]
  simp only [← sum_mul,weights]

theorem initial {n m : ℕ} (c : Circuit n m k) (t : Round k) (a g : Memory)
    (ok : ((terminal c t).bind a g).Consistent) :
    t.initial = ∑ b : Cube k, t.rho * maskValue a c.gm (ew (point b)) := by
  rw [← mul_sum,boolean_sum]
  exact (concrete c t a g ok).2.2.2.2.1

end
end FormalProof4FHE.HasteBoots.WhirGateMask
