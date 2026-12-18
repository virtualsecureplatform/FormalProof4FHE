module

public import FormalProof4FHE.TFHE.PBSButterfly

@[expose] public section

/-!
# Propagation of local butterfly error

Each butterfly output, including its twiddle multiplication, has an
absolute error at most δ times the sum of its input magnitudes. A
radix-r pass amplifies the relative energy-norm error by at most
sqrt(r) δ on a block, hence by at most 2δ for radix 2 or 4. The same
recursion also controls the pointwise error by the input 1-norm.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham

noncomputable section

variable {n r q d : ℕ} {w : ℤ} {δ : ℝ} {x y : Vec n}

def Stage (δ : ℝ) (w : ℤ) (x : Vec (r*q)) (z : Fin r → Vec q) : Prop :=
  ∀ m j, ‖z m j - pass w x m j‖ ≤ δ * total (block x j)

/-- A witness lists the actual intermediate values. Grouping by the
first frequency digit m turns the remaining passes into shorter transforms. -/
inductive Network (δ : ℝ) : {n : ℕ} → ℕ → ℤ → Vec n → Vec n → Prop
  | done (w : ℤ) (x : Vec 1) : Network δ 0 w x x
  | step {r q d : ℕ} {w : ℤ} {x y : Vec (r*q)} (z : Fin r → Vec q)
      (radix : r = 4 ∨ r = 2) (stage : Stage δ w x z)
      (next : ∀ m, Network δ d (w*r) (z m) (fun v => y (dest r q (m,v)))) :
      Network δ (d+1) w x y

def growth (δ : ℝ) (d : ℕ) := (1+2*δ)^d - 1

theorem growth_nonneg (hd : 0 ≤ δ) (d : ℕ) : 0 ≤ growth δ d :=
  sub_nonneg.mpr (one_le_pow₀ (by linarith))

theorem growth_succ (δ : ℝ) (d : ℕ) :
    growth δ (d+1) = growth δ d * (1+2*δ) + 2*δ := by
  unfold growth
  rw [pow_succ]
  ring

theorem dft_one (x : Vec 1) (w : ℤ) : dft w x = x := by
  funext k
  rw [Subsingleton.elim k 0]
  simp [dft, turn]

theorem power_rows {x y : Fin r → Vec q} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : ∑ m, power (x m) ≤ a^2*c) (hy : ∑ m, power (y m) ≤ b^2*c) :
    ∑ m, power (x m + y m) ≤ (a+b)^2*c := by
  have hx' : power (Function.uncurry x) ≤ a^2*c := by
    simpa only [power, Fintype.sum_prod_type, Function.uncurry_apply_pair] using hx
  have hy' : power (Function.uncurry y) ≤ b^2*c := by
    simpa only [power, Fintype.sum_prod_type, Function.uncurry_apply_pair] using hy
  simpa only [power, Fintype.sum_prod_type, Function.uncurry_apply_pair, Pi.add_apply] using
    power_add ha hb hc hx' hy'

section Stage

variable {a : Vec (r*q)} {z : Fin r → Vec q}

theorem Stage.row (s : Stage δ w a z) (m : Fin r) :
    total (z m - pass w a m) ≤ δ * total a := by
  calc
    _ ≤ ∑ j : Fin q, δ * total (block a j : Vec r) :=
      Finset.sum_le_sum fun j _ => s m j
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg (δ * ·) (block_sum a (fun x => ‖x‖))

theorem Stage.size (s : Stage δ w a z) (hd : 0 ≤ δ) (m : Fin r) :
    total (z m) ≤ (1+2*δ) * total a := by
  have h := s.row m
  have ht : total (pass w a m) ≤ total a := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => pass_le w a m j)).trans_eq ?_
    exact block_sum a (fun x => ‖x‖)
  have hs : total (z m) ≤ total (z m - pass w a m) + total (pass w a m) := by
    unfold total
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => norm_le_norm_sub_add _ _
  linarith only [h,ht,hs,mul_nonneg hd (total_nonneg a)]

theorem Stage.error (s : Stage δ w a z) (hr : r ≤ 4) :
    (∑ m, power (z m - pass w a m)) ≤ (2*δ)^2 * (r * power a) := by
  have h (m : Fin r) (j : Fin q) :
      ‖(z m - pass w a m) j‖^2 ≤ δ^2 * (r * power (block a j : Vec r)) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (s m j) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (total_sq _) (sq_nonneg _)
  calc
    _ ≤ ∑ _m : Fin r, ∑ j : Fin q, δ^2 * (r * power (block a j : Vec r)) :=
      Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun j _ => h m j
    _ = r * (δ^2 * (r * power a)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      rw [show (∑ j : Fin q, power (block a j : Vec r)) = power a from
        block_sum a (fun v => ‖v‖^2)]
    _ ≤ 4 * (δ^2 * (r * power a)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hr)
      (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (power_nonneg _)))
    _ = _ := by ring

theorem Stage.energy (s : Stage δ w a z) (hw : Stride w (r*q)) (hd : 0 ≤ δ) (hr : r ≤ 4) :
    (∑ m, power (z m)) ≤ (1+2*δ)^2 * (r * power a) := by
  have hp : (∑ m, power (pass w a m : Vec q)) ≤ 1^2 * (r * power a) := by
    rw [pass_energy hw, one_pow, one_mul]
  have h := power_rows (x := pass w a) (y := fun m => z m - pass w a m)
    zero_le_one (by positivity) (mul_nonneg (by positivity) (power_nonneg _)) hp (s.error hr)
  simpa only [add_sub_cancel] using h

end Stage

theorem Network.pointwise (h : Network δ d w x y) (hw : Stride w n) (hd : 0 ≤ δ) :
    ∀ k, ‖y k - dft w x k‖ ≤ growth δ d * total x := by
  induction h with
  | done w x => simp [growth, dft_one]
  | @step r q d w x y z hr s _ ih =>
    intro k
    obtain ⟨⟨m,v⟩,rfl⟩ := (dest r q).surjective k
    rw [factorization hw]
    have hn := growth_nonneg hd d
    have ha := (ih m hw.factor v).trans (mul_le_mul_of_nonneg_left (s.size hd m) hn)
    have hb : ‖dft (w*r) (z m) v - dft (w*r) (pass w x m) v‖ ≤ δ * total x := by
      simpa only [dft_sub, Pi.sub_apply] using
        (dft_le (w*r) (z m - pass w x m) v).trans (s.row m)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (dft (w*r) (z m) v) _).trans
      ((add_le_add ha hb).trans ?_)
    rw [growth_succ]
    linarith only [mul_nonneg hd (total_nonneg x)]

theorem Network.energy (h : Network δ d w x y) (hw : Stride w n) (hd : 0 ≤ δ) :
    power (y - dft w x) ≤ (growth δ d)^2 * (n * power x) := by
  induction h with
  | done w x => simp [growth, dft_one, power]
  | @step r q d w x y z hr s _ ih =>
    have hr' : r ≤ 4 := by omega
    have hp := power_nonneg x
    let e (m : Fin r) := (fun v => y (dest r q (m,v))) - dft (w*r) (z m)
    let f (m : Fin r) := dft (w*r) (z m - pass w x m)
    have he : ∑ m, power (e m) ≤
        (growth δ d * (1+2*δ))^2 * (((r*q:ℕ):ℝ) * power x) := by
      refine (Finset.sum_le_sum (s := Finset.univ) (fun m _ => ih m hw.factor)).trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (s.energy hw hd hr') (by positivity))
        (sq_nonneg _)).trans_eq ?_
      push_cast
      ring
    have hf : ∑ m, power (f m) ≤ (2*δ)^2 * (((r*q:ℕ):ℝ) * power x) := by
      simp only [f, hw.factor.energy, ← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (s.error hr') (by positivity : 0 ≤ (q:ℝ))).trans_eq ?_
      push_cast
      ring
    rw [growth_succ]
    refine Eq.trans_le ?_ (power_rows (x := e) (y := f)
      (mul_nonneg (growth_nonneg hd d) (by positivity)) (by positivity) (by positivity) he hf)
    unfold power
    rw [← (dest r q).sum_comp, Fintype.sum_prod_type]
    simp only [Pi.sub_apply, factorization hw, Pi.add_apply, e, f, dft_sub, sub_add_sub_cancel]

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham
