module
public import FormalProof4FHE.TFHE.PBSFringeWideCertAC
public import FormalProof4FHE.TFHE.PBSFringeWideBranchLF2
public import FormalProof4FHE.TFHE.PBSNarrowQuality
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.FringeWide
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 40000

/-!
# Real-valued `AngleCount` decay, tight `Smooth.norm2 ≤ 1117/100`, and `Sym^d` Fourier identities
-/

/-! ## Section 1: Tight `Smooth.norm2 ≤ 1117 / 100` -/

theorem smooth_price_tight :
    (Fintype.card Space : ℝ) * (1 / (Fintype.card Offset : ℝ) * AngleCount.cost (1 / 2 ^ 6914)) ≤
      1117 / 100 := by
  rw [Smooth.space_card, Smooth.offset_card]
  norm_num [AngleCount.cost]

theorem light_tight (s : Setup stock) (t : Twiddles) (r : RowWords) (i : Fin 2048) :
    (𝔼 R, Smooth.norm2 (sample s t r i R)) ≤ 1117 / 100 := by
  refine le_trans ?_ smooth_price_tight
  apply AngleCount.bound (fun R => Smooth.blur (sample s t r i R))
  intro v e
  rw [Finset.expect_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (AngleCount.unfolded s t r i i v (fun j => (e j).val)) (by positivity))
  simp only [Finset.mul_expect, Smooth.blur]
  refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ => ?_
  exact Smooth.one_offset ((refTrial s t r u i).state R stock.n)
    ((refTrial s t r v i).state R stock.n) e

theorem uniform_light_tight : (𝔼 _ : RingTape, Smooth.norm2 (id : Space → Space)) ≤ 1117 / 100 := by
  have hu (x : Space) : Smooth.density (id : Space → Space) x = 1 := by
    rw [Smooth.density, Smooth.weight, Rectangle.pair_avg, Finset.expect_comm, Finset.mul_expect]
    have hh (d : Offset) : (𝔼 y, flag (Smooth.blur (id : Space → Space) (y, d) = x)) =
        𝔼 y, flag (y = x) :=
      Fintype.expect_equiv (Equiv.addRight (widen d)) _ _ fun _ => rfl
    simp only [hh, Fintype.expect_const]
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_eq_single x]
    · rw [flag_true rfl, mul_one_div, div_self]
      exact_mod_cast Fintype.card_ne_zero
    · exact fun _ _ h => flag_false h
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  simp only [Smooth.norm2, hu, one_pow, Fintype.expect_const]
  norm_num

/-! ## Section 2: Real-valued `AngleCount.final_real` and `scatter_real` -/

/-- A real-valued test function on mask differences (`0 ≤ G ≤ 1`) with a one-block expectation bound. -/
structure TestReal (G : Poly → ℝ) (c : ℝ) : Prop where
  respects : ∀ x y : Poly, (∀ j, x j ≡ y j [ZMOD 2 ^ 32]) → G x = G y
  nonneg_val : ∀ x : Poly, 0 ≤ G x
  le_one : ∀ x : Poly, G x ≤ 1
  spread : ∀ f : Block → Poly, Spreads f → (𝔼 W, G (f W)) ≤ c
  nonneg : 0 ≤ c

def apartReal (p q : Trial) (k : RoundIdx) (G : Poly → ℝ) (R : RingTape) : ℝ :=
  flag (¬equalDigits p q k (p.state R k.val) (q.state R k.val)) *
    G (diffMask p q R (k.val + 1))

theorem separated_real {G : Poly → ℝ} {c : ℝ} (ha : TestReal G c) (p q : Trial) (k : RoundIdx) :
    (𝔼 R, apartReal p q k G R) ≤ c := by
  rw [refresh _ k]
  apply Finset.expect_le Finset.univ_nonempty
  intro R _
  simp only [apartReal, diffMask, Trial.state_resample, Trial.state_update _ _ _ _ le_rfl]
  by_cases h : equalDigits p q k (p.state R k.val) (q.state R k.val)
  · simp only [h, not_true_eq_false, flag_false not_false, zero_mul, Fintype.expect_const]
    exact ha.nonneg
  · simp only [h, not_false_eq_true, flag_true trivial, one_mul]
    exact ha.spread _ (difference_spread p q k _ _ h)

theorem point_real (s : Setup stock) (t : Twiddles) (r : RowWords) (i : Fin 2048)
    (q : Trial) (R : RingTape) (k : RoundIdx) (u : Vector)
    {G : Poly → ℝ} {c : ℝ} (ha : TestReal G c) (hc : Common (refTrial s t r u i) q) :
    G (diffMask (refTrial s t r u i) q R (k.val + 1)) ≤
      apartReal (refTrial s t r u i) q k G R + flag (Coincide.periodic (refTrial s t r u i) R) +
      G (diffMask (refTrial s t r u i) q R k.val) * flag (AngleCount.matchAt s t r i q R k u) := by
  set P := refTrial s t r u i
  have h1 : 0 ≤ apartReal P q k G R := mul_nonneg (flag_nonneg _) (ha.nonneg_val _)
  have h2 : 0 ≤ flag (Coincide.periodic P R) := flag_nonneg _
  have h3 : 0 ≤ G (diffMask P q R k.val) * flag (AngleCount.matchAt s t r i q R k u) :=
    mul_nonneg (ha.nonneg_val _) (flag_nonneg _)
  by_cases he : equalDigits P q k (P.state R k.val) (q.state R k.val)
  · have hcong : ∀ j, diffMask P q R (k.val + 1) j ≡ diffMask P q R k.val j [ZMOD 2 ^ 32] := fun j => by
      unfold diffMask
      rw [P.state_step R k, q.state_step R k]
      exact exact_difference P q hc k _ _ he _ _ _
    rw [ha.respects _ _ hcong]
    by_cases hp : Coincide.periodic P R
    · rw [flag_true hp]
      linarith [ha.le_one (diffMask P q R k.val)]
    · have hm : AngleCount.matchAt s t r i q R k u := ⟨he, hp⟩
      rw [flag_true hm, mul_one]
      linarith
  · unfold apartReal
    rw [flag_true he, one_mul]
    linarith

private theorem expect_layer_cake {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → ℝ) (P : ι → Prop) (c : ℝ)
    (hg : ∀ u, 0 ≤ g u)
    (hc : ∀ y : ℝ, (𝔼 u, flag (g u = y ∧ P u)) ≤ (𝔼 u, flag (g u = y)) * c) :
    (𝔼 u, g u * flag (P u)) ≤ (𝔼 u, g u) * c := by
  classical
  let S : Finset ℝ := Finset.univ.image g
  have hS_nn : ∀ y ∈ S, 0 ≤ y := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩; exact hg u
  have hL : ∀ u : ι, g u * flag (P u) = ∑ y ∈ S, y * flag (g u = y ∧ P u) := by
    intro u
    rw [Finset.sum_eq_single (g u)]
    · by_cases hp : P u <;> simp [flag, hp]
    · intro y _ hy; rw [flag_false (fun h => hy h.1.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩) h
  have hR : ∀ u : ι, g u = ∑ y ∈ S, y * flag (g u = y) := by
    intro u
    rw [Finset.sum_eq_single (g u)]
    · simp [flag]
    · intro y _ hy; rw [flag_false (fun h => hy h.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩) h
  conv_lhs => arg 2; ext u; rw [hL u]
  conv_rhs => arg 1; arg 2; ext u; rw [hR u]
  rw [Finset.expect_sum_comm, Finset.expect_sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [← Finset.mul_expect, ← Finset.mul_expect, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc y) (hS_nn y hy)

theorem thin_real (s : Setup stock) (t : Twiddles) (r : RowWords) (i : Fin 2048) (q : Trial)
    (R : RingTape) (k : RoundIdx) (f : Stored → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (𝔼 u, f ((refTrial s t r u i).state R k.val) * flag (AngleCount.matchAt s t r i q R k u)) ≤
      (𝔼 u, f ((refTrial s t r u i).state R k.val)) / 2048 := by
  rw [div_eq_mul_inv]
  exact expect_layer_cake (fun u => f ((refTrial s t r u i).state R k.val))
    (fun u => AngleCount.matchAt s t r i q R k u) (2048 : ℝ)⁻¹ (fun _ => hf _)
    (fun y => by rw [← div_eq_mul_inv]; exact AngleCount.thin s t r i q R k (fun st => f st = y))

def hitsReal (s : Setup stock) (t : Twiddles) (r : RowWords) (i : Fin 2048) (q : Trial)
    (G : Poly → ℝ) (n : ℕ) : ℝ :=
  𝔼 u, 𝔼 R, G (diffMask (refTrial s t r u i) q R n)

theorem recur_real (s : Setup stock) (t : Twiddles) (r : RowWords) (i : Fin 2048) (q : Trial)
    (k : RoundIdx) {G : Poly → ℝ} {c : ℝ} (ha : TestReal G c)
    (hc : ∀ v, Common (refTrial s t r v i) q) :
    hitsReal s t r i q G (k.val + 1) ≤ c + 1 / 2 ^ 8169 + hitsReal s t r i q G k.val / 2048 := by
  have he := add_le_add
    (add_le_add
      (Finset.expect_le Finset.univ_nonempty fun v _ => separated_real ha (refTrial s t r v i) q k)
      (Finset.expect_le Finset.univ_nonempty fun v _ => Coincide.periodic_bound (refTrial s t r v i)))
    (Finset.expect_le_expect (s := Finset.univ) fun R _ =>
      thin_real s t r i q R k (fun x => G (x false - q.state R k.val false))
        (fun x => ha.nonneg_val _))
  rw [← Finset.expect_div,
      Finset.expect_comm (f := fun R v => G ((refTrial s t r v i).state R k.val false - q.state R k.val false)),
      Finset.expect_comm (f := fun R v =>
        G ((refTrial s t r v i).state R k.val false - q.state R k.val false) *
        flag (AngleCount.matchAt s t r i q R k v))] at he
  simp only [← Finset.expect_add_distrib] at he
  refine le_trans ?_ he
  refine Finset.expect_le_expect fun v _ => Finset.expect_le_expect fun R _ => ?_
  exact point_real s t r i q R k v ha (hc v)

theorem final_real (s : Setup stock) (t : Twiddles) (r : RowWords) (i : Fin 2048) (q : Trial)
    {G : Poly → ℝ} {c : ℝ} (ha : TestReal G c) (hc : ∀ v, Common (refTrial s t r v i) q) :
    hitsReal s t r i q G stock.n ≤ AngleCount.cost c := by
  have h := AngleCount.geometric (a := hitsReal s t r i q G) (add_nonneg ha.nonneg (by positivity))
    (fun l => recur_real s t r i q l ha hc) stock.n le_rfl
  unfold AngleCount.cost
  refine h.trans (add_le_add ?_ le_rfl)
  have he : (2048 : ℝ) ^ stock.n = 2 ^ 6930 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, ← pow_mul]; rfl
  rw [he]
  have hu : hitsReal s t r i q G 0 ≤ 1 :=
    Finset.expect_le Finset.univ_nonempty fun _ _ =>
      Finset.expect_le Finset.univ_nonempty fun _ _ => ha.le_one _
  exact div_le_div_of_nonneg_right hu (by positivity)

theorem scatter_real {α : Type} [Fintype α] [Nonempty α] (f : α → Poly) (hf : Spreads f)
    (G : Poly → ℝ) (H : Space → ℝ) (c : ℝ)
    (hG : ∀ z w, (∀ i : Suffix, ∃ δ : ℤ, |δ| ≤ 98 ∧ ((w i).val : ℤ) ≡ z (ix i) + δ [ZMOD 2 ^ 32]) → G z ≤ H w)
    (hH : (𝔼 w : Space, H w) ≤ c) :
    (𝔼 a, G (f a)) ≤ c := by
  classical
  obtain ⟨g, hg⟩ := hf
  have hi : Function.Injective ix := by
    intro i j hij
    have hu := congrArg Fin.val hij
    simp only [ix] at hu
    exact Fin.ext (Nat.succ.inj hu)
  let Gmap := fun w : Space => Function.extend ix (fun i => Narrow.round (w i)) (0 : Poly)
  have hp (w : Space) (i : Suffix) : Gmap w (ix i) = Narrow.round (w i) := hi.extend_apply _ _ i
  choose e he using fun w => hg (Gmap w)
  have hperm (w : Space) : (𝔼 a, G (f a)) = 𝔼 a, G (f (e w a)) :=
    (Fintype.expect_equiv (e w) _ _ fun _ => rfl).symm
  have havg : (𝔼 a, G (f a)) = 𝔼 a, 𝔼 w : Space, G (f (e w a)) := by
    rw [Finset.expect_comm]
    simp only [← hperm, Fintype.expect_const]
  rw [havg]
  refine Finset.expect_le Finset.univ_nonempty fun a _ => ?_
  refine le_trans ?_ ((Fintype.expect_equiv (Equiv.addRight (Narrow.project (g a)))
    (fun w => H (w + Narrow.project (g a))) H (fun _ => rfl)).le.trans hH)
  refine Finset.expect_le_expect fun w _ => hG _ _ fun i => Narrow.close (w i) (g a (ix i)) _ ?_
  have hu := he w a (ix i)
  rw [hp] at hu
  exact hu

/-! ## Section 3: Generic `k`-fold Fourier convolution identity & Cauchy-Schwarz for `k = 5` -/

theorem chi_sum_fin {β : Type*} [Fintype β] {k : ℕ} (ξ : β → ZMod 2) (z : Fin k → (β → ZMod 2)) :
    chi ξ (∑ j : Fin k, z j) = ∏ j : Fin k, chi ξ (z j) := by
  induction k with
  | zero => simp [chi_zero_right]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, chi_add_right, ih]

theorem sum_chi_eq_card_flag {β : Type*} [Fintype β] [DecidableEq β] (x : β → ZMod 2) :
    (∑ ξ : β → ZMod 2, chi ξ x) = (Fintype.card (β → ZMod 2) : ℝ) * flag (x = 0) := by
  by_cases hx : x = 0
  · subst hx
    rw [flag_true rfl]
    simp only [chi_zero_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [flag_false hx, mul_zero]
    obtain ⟨b, hb⟩ : ∃ b, x b ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    have hxb : x b = 1 := by
      have hlt : (x b).val < 2 := ZMod.val_lt (x b)
      have hne : (x b).val ≠ 0 := fun h => hb ((ZMod.val_eq_zero (x b)).mp h)
      have h1 : (x b).val = 1 := by omega
      rw [← ZMod.natCast_zmod_val (x b), h1]; rfl
    let δ : β → ZMod 2 := fun j => if j = b then 1 else 0
    have hchiδ : chi δ x = -1 := by
      unfold chi dot
      have hsum : (∑ j : β, δ j * x j) = 1 := by
        rw [Finset.sum_eq_single b]
        · simp [δ, hxb]
        · intro j _ hj; simp [δ, hj]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [hsum]; norm_num
    have hneg : ∀ ξ : β → ZMod 2, chi (ξ + δ) x = -chi ξ x := fun ξ => by
      rw [chi_add_left, hchiδ, mul_neg_one]
    have hshift : (∑ ξ : β → ZMod 2, chi ξ x) = ∑ ξ : β → ZMod 2, chi (ξ + δ) x :=
      (Fintype.sum_equiv (Equiv.addRight δ) _ _ fun _ => rfl).symm
    have h2 : (∑ ξ : β → ZMod 2, chi ξ x) = -(∑ ξ : β → ZMod 2, chi ξ x) := by
      conv_lhs => rw [hshift]
      simp only [hneg, Finset.sum_neg_distrib]
    linarith

theorem conv_eq_fourier {β : Type*} [Fintype β] [DecidableEq β] (k : ℕ)
    (f : (β → ZMod 2) → ℝ) (L : β → ZMod 2) :
    (∑ z : Fin k → (β → ZMod 2), flag ((∑ j : Fin k, z j) = L) * ∏ j : Fin k, f (z j)) =
      (1 / (Fintype.card (β → ZMod 2) : ℝ)) *
        ∑ ξ : β → ZMod 2, (∑ z0 : β → ZMod 2, f z0 * chi ξ z0) ^ k * chi ξ L := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (β → ZMod 2) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hflag : ∀ z : Fin k → (β → ZMod 2),
      flag ((∑ j : Fin k, z j) = L) =
        (1 / (Fintype.card (β → ZMod 2) : ℝ)) *
          ∑ ξ : β → ZMod 2, (∏ j : Fin k, chi ξ (z j)) * chi ξ L := by
    intro z
    have heq : ((∑ j : Fin k, z j) = L) ↔ ((∑ j : Fin k, z j) + L = 0) := by
      constructor
      · intro h; rw [h]; funext b; exact CharTwo.add_self_eq_zero (L b)
      · intro h; funext b
        have hb := congrFun h b
        simp only [Pi.add_apply, Pi.zero_apply] at hb
        have h1 : (∑ j : Fin k, z j) b + L b + L b = L b := by rw [hb, zero_add]
        rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero] at h1
    have h1 := sum_chi_eq_card_flag ((∑ j : Fin k, z j) + L)
    rw [show flag ((∑ j : Fin k, z j) = L) = flag ((∑ j : Fin k, z j) + L = 0) from by
      by_cases h : (∑ j : Fin k, z j) = L
      · rw [flag_true h, flag_true (heq.mp h)]
      · rw [flag_false h, flag_false (mt heq.mpr h)]]
    have hdiv : flag ((∑ j : Fin k, z j) + L = 0) =
        (1 / (Fintype.card (β → ZMod 2) : ℝ)) * ∑ ξ : β → ZMod 2, chi ξ ((∑ j : Fin k, z j) + L) := by
      rw [h1]; field_simp
    rw [hdiv]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [chi_add_right, chi_sum_fin]
  simp_rw [hflag, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have hpow : (∑ z0 : β → ZMod 2, f z0 * chi ξ z0) ^ k =
      ∑ z : Fin k → (β → ZMod 2), ∏ j : Fin k, (f (z j) * chi ξ (z j)) := by
    rw [Fintype.sum_pow]
  rw [hpow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem conv4_eq_fourier (f : (Fin 7 × Bool → ZMod 2) → ℝ) :
    (∑ z : Fin 4 → (Fin 7 × Bool → ZMod 2), flag ((∑ j : Fin 4, z j) = 0) * ∏ j : Fin 4, f (z j)) =
      (1 / 16384 : ℝ) * ∑ ξ : Fin 7 × Bool → ZMod 2, (∑ z0 : Fin 7 × Bool → ZMod 2, f z0 * chi ξ z0) ^ 4 := by
  have h := conv_eq_fourier 4 f 0
  have hcard : (Fintype.card (Fin 7 × Bool → ZMod 2) : ℝ) = 16384 := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]
    norm_num
  simpa only [hcard, chi_zero_right, mul_one] using h

theorem conv6_eq_fourier (f : (Fin 7 × Bool → ZMod 2) → ℝ) :
    (∑ z : Fin 6 → (Fin 7 × Bool → ZMod 2), flag ((∑ j : Fin 6, z j) = 0) * ∏ j : Fin 6, f (z j)) =
      (1 / 16384 : ℝ) * ∑ ξ : Fin 7 × Bool → ZMod 2, (∑ z0 : Fin 7 × Bool → ZMod 2, f z0 * chi ξ z0) ^ 6 := by
  have h := conv_eq_fourier 6 f 0
  have hcard : (Fintype.card (Fin 7 × Bool → ZMod 2) : ℝ) = 16384 := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]
    norm_num
  simpa only [hcard, chi_zero_right, mul_one] using h

theorem conv5_le_sqrt_conv4_conv6 (f : (Fin 7 × Bool → ZMod 2) → ℝ) (L : Fin 7 × Bool → ZMod 2) :
    (∑ z : Fin 5 → (Fin 7 × Bool → ZMod 2), flag ((∑ j : Fin 5, z j) = L) * ∏ j : Fin 5, f (z j)) ≤
      Real.sqrt ((1 / 16384 : ℝ) * ∑ ξ : Fin 7 × Bool → ZMod 2, (∑ z0, f z0 * chi ξ z0) ^ 4) *
      Real.sqrt ((1 / 16384 : ℝ) * ∑ ξ : Fin 7 × Bool → ZMod 2, (∑ z0, f z0 * chi ξ z0) ^ 6) := by
  have h := conv_eq_fourier 5 f L
  have hcard : (Fintype.card (Fin 7 × Bool → ZMod 2) : ℝ) = 16384 := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]
    norm_num
  rw [h, hcard]
  let g (ξ : Fin 7 × Bool → ZMod 2) : ℝ := ∑ z0, f z0 * chi ξ z0
  have habs : (1 / 16384 : ℝ) * ∑ ξ, (g ξ) ^ 5 * chi ξ L ≤
      (1 / 16384 : ℝ) * ∑ ξ, ((g ξ) ^ 2 * |(g ξ) ^ 3|) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (by norm_num)
    calc (g ξ) ^ 5 * chi ξ L ≤ |(g ξ) ^ 5 * chi ξ L| := le_abs_self _
      _ = |(g ξ) ^ 5| * |chi ξ L| := abs_mul _ _
      _ = |(g ξ) ^ 5| := by rw [chi_abs, mul_one]
      _ = |(g ξ) ^ 2 * (g ξ) ^ 3| := by ring_nf
      _ = |(g ξ) ^ 2| * |(g ξ) ^ 3| := abs_mul _ _
      _ = (g ξ) ^ 2 * |(g ξ) ^ 3| := by rw [abs_of_nonneg (sq_nonneg _)]
  refine habs.trans ?_
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 7 × Bool → ZMod 2))
    (fun ξ => (g ξ) ^ 2) (fun ξ => |(g ξ) ^ 3|)
  have hsq4 : ∀ ξ, ((g ξ) ^ 2) ^ 2 = (g ξ) ^ 4 := fun ξ => by ring
  have hsq6 : ∀ ξ, (|(g ξ) ^ 3|) ^ 2 = (g ξ) ^ 6 := fun ξ => by
    rw [sq_abs]; ring
  simp_rw [hsq4, hsq6] at hcs
  have h1 : (1 / 16384 : ℝ) * (Real.sqrt (∑ ξ, (g ξ) ^ 4) * Real.sqrt (∑ ξ, (g ξ) ^ 6)) =
      Real.sqrt ((1 / 16384 : ℝ) * ∑ ξ, (g ξ) ^ 4) * Real.sqrt ((1 / 16384 : ℝ) * ∑ ξ, (g ξ) ^ 6) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
    have hrt : Real.sqrt (1 / 16384 : ℝ) * Real.sqrt (1 / 16384 : ℝ) = 1 / 16384 :=
      Real.mul_self_sqrt (by norm_num)
    calc (1 / 16384 : ℝ) * (Real.sqrt (∑ ξ, g ξ ^ 4) * Real.sqrt (∑ ξ, g ξ ^ 6))
        = (Real.sqrt (1 / 16384 : ℝ) * Real.sqrt (1 / 16384 : ℝ)) *
          (Real.sqrt (∑ ξ, g ξ ^ 4) * Real.sqrt (∑ ξ, g ξ ^ 6)) := by rw [hrt]
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left hcs (by norm_num)).trans_eq h1

/-! ## Section 4: `Sym^d` averaged monomial induction (`v4Step5`, `v6Step6`) -/

private theorem foldl_range_add {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) (init : α) :
    (List.range n).foldl (fun acc k => acc + f k) init = init + ∑ k ∈ Finset.range n, f k := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih, Finset.sum_range_succ, add_assoc]

private theorem symEntry_spec (deg : ℕ) (m00 m01 m10 m11 : ℤ) (v0 v1 : ℝ) (i : Fin (deg + 1)) :
    ((m00 : ℝ) * v0 + (m01 : ℝ) * v1) ^ (deg - i.val) *
      ((m10 : ℝ) * v0 + (m11 : ℝ) * v1) ^ i.val =
      ∑ j : Fin (deg + 1),
        (symEntry deg m00 m01 m10 m11 i.val j.val : ℝ) * v0 ^ (deg - j.val) * v1 ^ j.val := by
  set a := deg - i.val
  set b := i.val
  have hab : a + b = deg := by omega
  have hbin1 : ((m00 : ℝ) * v0 + (m01 : ℝ) * v1) ^ a =
      ∑ p ∈ Finset.range (a + 1), (Nat.choose a p : ℝ) * ((m00 : ℝ) * v0) ^ p * ((m01 : ℝ) * v1) ^ (a - p) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hbin2 : ((m10 : ℝ) * v0 + (m11 : ℝ) * v1) ^ b =
      ∑ q ∈ Finset.range (b + 1), (Nat.choose b q : ℝ) * ((m10 : ℝ) * v0) ^ q * ((m11 : ℝ) * v1) ^ (b - q) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hbin1, hbin2, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hsym : ∀ j : Fin (deg + 1),
      (symEntry deg m00 m01 m10 m11 b j.val : ℝ) =
      ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
        if (a - p) + (b - q) = j.val then
          (Nat.choose a p : ℝ) * (Nat.choose b q : ℝ) *
            (m00 : ℝ) ^ p * (m01 : ℝ) ^ (a - p) * (m10 : ℝ) ^ q * (m11 : ℝ) ^ (b - q)
        else 0 := by
    intro j
    have hfold : ∀ (f : ℕ → ℕ → ℤ) (init : ℤ),
        (List.range (a + 1)).foldl (fun acc p =>
          (List.range (b + 1)).foldl (fun acc2 q => acc2 + f p q) acc) init =
        init + ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1), f p q := by
      intro f init
      have h1 : ∀ p acc, (List.range (b + 1)).foldl (fun acc2 q => acc2 + f p q) acc =
          acc + ∑ q ∈ Finset.range (b + 1), f p q := fun p acc => foldl_range_add (b + 1) (f p) acc
      simp_rw [h1]
      exact foldl_range_add (a + 1) (fun p => ∑ q ∈ Finset.range (b + 1), f p q) init
    unfold symEntry
    have heq : (List.range (a + 1)).foldl (fun acc p =>
          (List.range (b + 1)).foldl (fun acc2 q =>
            if (a - p) + (b - q) = j.val then
              acc2 + chooseNat a p * chooseNat b q * m00 ^ p * m01 ^ (a - p) * m10 ^ q * m11 ^ (b - q)
            else acc2) acc) 0 =
        (List.range (a + 1)).foldl (fun acc p =>
          (List.range (b + 1)).foldl (fun acc2 q =>
            acc2 + if (a - p) + (b - q) = j.val then
              chooseNat a p * chooseNat b q * m00 ^ p * m01 ^ (a - p) * m10 ^ q * m11 ^ (b - q)
            else 0) acc) 0 := by
      congr 1; funext acc p; congr 1; funext acc2 q; split_ifs <;> simp
    rw [heq, hfold, zero_add, Int.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hc : (a - p) + (b - q) = j.val
    · simp only [hc, ↓reduceIte]; unfold chooseNat; push_cast; rfl
    · simp only [hc, ↓reduceIte, Int.cast_zero]
  simp_rw [hsym, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hp' : p ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hq' : q ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have hjlt : (a - p) + (b - q) < deg + 1 := by omega
  let j0 : Fin (deg + 1) := ⟨(a - p) + (b - q), hjlt⟩
  rw [Finset.sum_eq_single j0]
  · simp only [j0, ↓reduceIte]
    have hdeg_j : deg - ((a - p) + (b - q)) = p + q := by omega
    rw [hdeg_j, pow_add, pow_add, mul_pow, mul_pow, mul_pow, mul_pow]
    ring
  · intro j _ hj
    have hne : (a - p) + (b - q) ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ j0) h

def avgMonomial (deg k : ℕ) (i : Fin (deg + 1)) : ℝ :=
  𝔼 q : Fin (4 ^ k), (1 / (4 : ℝ) ^ k) *
    ∑ η : Fin k → Fin 4,
      (wordT2Vec k q.val η).1 ^ (deg - i.val) * (wordT2Vec k q.val η).2 ^ i.val

theorem avgMonomial_zero (deg : ℕ) (i : Fin (deg + 1)) : avgMonomial deg 0 i = 1 := by
  unfold avgMonomial
  simp [wordT2Vec]

theorem avgMonomial_succ (deg k : ℕ) (i : Fin (deg + 1)) :
    avgMonomial deg (k + 1) i =
      ∑ j : Fin (deg + 1),
        ((ADegInt deg i.val j.val : ℝ) / (16 * (4 : ℝ) ^ deg)) * avgMonomial deg k j := by
  unfold avgMonomial
  let eqQ : Fin (4 ^ (k + 1)) ≃ Fin 4 × Fin (4 ^ k) :=
    { toFun := fun q => (⟨q.val % 4, Nat.mod_lt _ (by decide)⟩,
                         ⟨q.val / 4, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact q.isLt)⟩)
      invFun := fun p => ⟨p.1.val + 4 * p.2.val, by
        have := p.1.isLt; have := p.2.isLt; rw [pow_succ']; omega⟩
      left_inv := fun q => Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨d, q'⟩ => by
        have := d.isLt; have := q'.isLt
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)) }
  let eqEta : (Fin (k + 1) → Fin 4) ≃ Fin 4 × (Fin k → Fin 4) :=
    { toFun := fun η => (η 0, fun r => η r.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun η => by funext r; refine Fin.cases rfl (fun _ => rfl) r
      right_inv := fun ⟨a, f⟩ => Prod.ext rfl (by funext r; rfl) }
  have hQ := Fintype.expect_equiv eqQ
    (fun q : Fin (4 ^ (k + 1)) => (1 / (4 : ℝ) ^ (k + 1)) *
      ∑ η : Fin (k + 1) → Fin 4, (wordT2Vec (k + 1) q.val η).1 ^ (deg - i.val) * (wordT2Vec (k + 1) q.val η).2 ^ i.val)
    (fun p : Fin 4 × Fin (4 ^ k) => (1 / (4 : ℝ) ^ (k + 1)) *
      ∑ ηp : Fin 4 × (Fin k → Fin 4),
        (t2Apply p.1.val ηp.1 (wordT2Vec k p.2.val ηp.2)).1 ^ (deg - i.val) *
        (t2Apply p.1.val ηp.1 (wordT2Vec k p.2.val ηp.2)).2 ^ i.val)
    (fun q => by
      congr 1
      refine Fintype.sum_equiv eqEta _ _ fun η => ?_
      rfl)
  rw [hQ, ← Finset.univ_product_univ, Finset.expect_product]
  have hstep : ∀ (d : Fin 4) (q' : Fin (4 ^ k)) (xir : Fin 4) (η' : Fin k → Fin 4),
      (t2Apply d.val xir (wordT2Vec k q'.val η')).1 ^ (deg - i.val) *
      (t2Apply d.val xir (wordT2Vec k q'.val η')).2 ^ i.val =
      (1 / (4 : ℝ) ^ deg) *
        ∑ j : Fin (deg + 1),
          (symEntry deg (T2Int d.val xir.val 0 0) (T2Int d.val xir.val 0 1)
                        (T2Int d.val xir.val 1 0) (T2Int d.val xir.val 1 1) i.val j.val : ℝ) *
          (wordT2Vec k q'.val η').1 ^ (deg - j.val) * (wordT2Vec k q'.val η').2 ^ j.val := by
    intro d q' xir η'
    have ht := symEntry_spec deg (T2Int d.val xir.val 0 0) (T2Int d.val xir.val 0 1)
      (T2Int d.val xir.val 1 0) (T2Int d.val xir.val 1 1)
      (wordT2Vec k q'.val η').1 (wordT2Vec k q'.val η').2 i
    have hm : t2Mat d.val xir.val = (T2Int d.val xir.val 0 0, T2Int d.val xir.val 0 1,
        T2Int d.val xir.val 1 0, T2Int d.val xir.val 1 1) := by
      fin_cases d <;> fin_cases xir <;> decide
    unfold t2Apply
    rw [hm]
    dsimp only
    rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, show deg - i.val + i.val = deg by omega,
        ht, one_div, inv_mul_eq_div]
  have hinner : ∀ d : Fin 4,
      (𝔼 q' : Fin (4 ^ k), (1 / (4 : ℝ) ^ (k + 1)) *
        ∑ ηp : Fin 4 × (Fin k → Fin 4),
          (t2Apply d.val ηp.1 (wordT2Vec k q'.val ηp.2)).1 ^ (deg - i.val) *
          (t2Apply d.val ηp.1 (wordT2Vec k q'.val ηp.2)).2 ^ i.val) =
      ∑ j : Fin (deg + 1),
        ((∑ xir : Fin 4, (symEntry deg (T2Int d.val xir.val 0 0) (T2Int d.val xir.val 0 1)
          (T2Int d.val xir.val 1 0) (T2Int d.val xir.val 1 1) i.val j.val : ℝ)) / (4 * (4 : ℝ) ^ deg)) *
        (𝔼 q' : Fin (4 ^ k), (1 / (4 : ℝ) ^ k) *
          ∑ η' : Fin k → Fin 4, (wordT2Vec k q'.val η').1 ^ (deg - j.val) * (wordT2Vec k q'.val η').2 ^ j.val) := by
    intro d
    have hpt : ∀ q' : Fin (4 ^ k),
        (1 / (4 : ℝ) ^ (k + 1)) *
          ∑ ηp : Fin 4 × (Fin k → Fin 4),
            (t2Apply d.val ηp.1 (wordT2Vec k q'.val ηp.2)).1 ^ (deg - i.val) *
            (t2Apply d.val ηp.1 (wordT2Vec k q'.val ηp.2)).2 ^ i.val =
        ∑ j : Fin (deg + 1),
          ((∑ xir : Fin 4, (symEntry deg (T2Int d.val xir.val 0 0) (T2Int d.val xir.val 0 1)
            (T2Int d.val xir.val 1 0) (T2Int d.val xir.val 1 1) i.val j.val : ℝ)) / (4 * (4 : ℝ) ^ deg)) *
          ((1 / (4 : ℝ) ^ k) *
            ∑ η' : Fin k → Fin 4, (wordT2Vec k q'.val η').1 ^ (deg - j.val) * (wordT2Vec k q'.val η').2 ^ j.val) := by
      intro q'
      rw [← Finset.univ_product_univ, Finset.sum_product]
      simp_rw [hstep d q', ← Finset.mul_sum]
      rw [Finset.mul_sum]
      have hswap : ∀ xir : Fin 4,
          (∑ η' : Fin k → Fin 4, ∑ j : Fin (deg + 1),
            (symEntry deg (T2Int d.val xir.val 0 0) (T2Int d.val xir.val 0 1)
              (T2Int d.val xir.val 1 0) (T2Int d.val xir.val 1 1) i.val j.val : ℝ) *
            (wordT2Vec k q'.val η').1 ^ (deg - j.val) * (wordT2Vec k q'.val η').2 ^ j.val) =
          ∑ j : Fin (deg + 1),
            (symEntry deg (T2Int d.val xir.val 0 0) (T2Int d.val xir.val 0 1)
              (T2Int d.val xir.val 1 0) (T2Int d.val xir.val 1 1) i.val j.val : ℝ) *
            (∑ η' : Fin k → Fin 4, (wordT2Vec k q'.val η').1 ^ (deg - j.val) * (wordT2Vec k q'.val η').2 ^ j.val) := by
        intro xir
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun η' _ => by ring
      simp_rw [hswap, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η' _ => ?_
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xir _ => ?_
      rw [pow_succ']
      ring
    simp_rw [hpt]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_expect]
  simp_rw [hinner]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.expect_mul]
  congr 1
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat]
  rw [← Finset.sum_div, div_div, mul_comm (4 * (4 : ℝ) ^ deg) 4, ← mul_assoc, show (4 : ℝ) * 4 = 16 by norm_num]
  congr 1
  have hADeg : (ADegInt deg i.val j.val : ℝ) =
      ∑ dr : Fin 4, ∑ xir : Fin 4,
        (symEntry deg (T2Int dr.val xir.val 0 0) (T2Int dr.val xir.val 0 1)
          (T2Int dr.val xir.val 1 0) (T2Int dr.val xir.val 1 1) i.val j.val : ℝ) := by
    unfold ADegInt
    have h1 : ∀ dr acc, (List.range 4).foldl (fun acc2 xir =>
        acc2 + symEntry deg (T2Int dr xir 0 0) (T2Int dr xir 0 1)
          (T2Int dr xir 1 0) (T2Int dr xir 1 1) i.val j.val) acc =
        acc + ∑ xir ∈ Finset.range 4, symEntry deg (T2Int dr xir 0 0) (T2Int dr xir 0 1)
          (T2Int dr xir 1 0) (T2Int dr xir 1 1) i.val j.val :=
      fun dr acc => foldl_range_add 4 _ acc
    simp_rw [h1]
    rw [foldl_range_add, zero_add, Int.cast_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun dr _ => ?_
    rw [Int.cast_sum, ← Fin.sum_univ_eq_sum_range]
  exact hADeg.symm

private theorem stepADeg_spec (deg : ℕ) (v : List ℚ) (i : Fin (deg + 1)) :
    ((stepADeg deg v).getD i.val 0 : ℝ) =
      ∑ j : Fin (deg + 1),
        ((ADegInt deg i.val j.val : ℝ) / (16 * (4 : ℝ) ^ deg)) * (v.getD j.val 0 : ℝ) := by
  unfold stepADeg
  have hget : ((List.range (deg + 1)).map (fun ii =>
      (List.range (deg + 1)).foldl (fun acc j =>
        acc + ((ADegInt deg ii j : ℚ) / (16 * 4 ^ deg : ℕ)) * v.getD j 0) 0)).getD i.val 0 =
      (List.range (deg + 1)).foldl (fun acc j =>
        acc + ((ADegInt deg i.val j : ℚ) / (16 * 4 ^ deg : ℕ)) * v.getD j 0) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
    rfl
  rw [hget, foldl_range_add, zero_add, Rat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; rfl

theorem avgMonomial_iter (deg k : ℕ) (i : Fin (deg + 1)) :
    avgMonomial deg k i = (((stepADeg deg)^[k] (List.replicate (deg + 1) (1 : ℚ))).getD i.val 0 : ℝ) := by
  induction k generalizing i with
  | zero =>
    rw [avgMonomial_zero, Function.iterate_zero_apply]
    have h1 : (List.replicate (deg + 1) (1 : ℚ)).getD i.val 0 = 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp only [i.isLt, ↓reduceIte]; rfl
    rw [h1, Rat.cast_one]
  | succ k ih =>
    rw [avgMonomial_succ, Function.iterate_succ_apply', stepADeg_spec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih j]

theorem avgMonomial_v4Step5 (i : Fin 5) : avgMonomial 4 5 i = (v4Step5.getD i.val 0 : ℝ) :=
  avgMonomial_iter 4 5 i

theorem avgMonomial_v6Step6 (i : Fin 7) : avgMonomial 6 6 i = (v6Step6.getD i.val 0 : ℝ) :=
  avgMonomial_iter 6 6 i

end Circuit.FringeWide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
