import FormalProof4FHE.LWE.GSWOneCircularSwitchEdges
import FormalProof4FHE.LWE.GSWOneCircularSwitchMany

/-! # Preserving the signed mean by translations along secret bits -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction Ball Ball.Many

variable {n d q t : ℕ} [NeZero q]

def unit (i : Fin n) : Bits n := fun j ↦ decide (j = i)

theorem unit_eq (s : Bits n) (i : Fin n) :
    Parity.combine s (unit i) = Prediction.toggle i s := by
  funext j
  by_cases h : j = i <;> simp [unit,Parity.combine,Prediction.toggle,h]

theorem unit_sign (i : Fin n) (z : Bits n) :
    (Parity.walsh z (unit i) : ℝ) = if z i then -1 else 1 := by
  unfold Parity.walsh
  rw [Finset.prod_eq_single i]
  · cases z i <;> simp [Parity.bitSign,unit]
  · intro j _ hj
    simp [unit,hj,Parity.bitSign]
  simp

def moved (F : Bits n → ℝ) (s x : Bits n) := F (Parity.combine s x)

theorem translate (F : Bits n → ℝ) (s z : Bits n) :
    coefficient (moved F s) z = (Parity.walsh z s : ℝ) * coefficient F z := by
  have hw (x : Bits n) : Parity.walsh z (Parity.combine s x) =
      Parity.walsh z s * Parity.walsh z x := by
    unfold Parity.walsh
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    unfold Parity.combine
    cases z i <;> cases s i <;> cases x i <;> rfl
  rw [coefficient,coefficient,Finset.mul_expect]
  refine Fintype.expect_equiv (Parity.flipBy s) _ _ fun x ↦ ?_
  change _ = (Parity.walsh z s : ℝ) * ((Parity.walsh z (Parity.combine s x) : ℝ) * _)
  rw [hw,Int.cast_mul]
  rcases Parity.unit z s with h|h <;> simp [h,moved,Parity.flipBy]

noncomputable def mode (F : Bits n → ℝ) (ys : List (Bits n)) (t : ℕ) (z : Bits n) :=
  Ball.Many.remaining t (coefficient F) ys z

theorem moved_mode (F : Bits n → ℝ) (ys : List (Bits n)) (t : ℕ) (s z : Bits n) :
    mode (moved F s) ys t z = (Parity.walsh z s : ℝ) * mode F ys t z := by
  induction ys with
  | nil => exact translate F s z
  | cons y ys ih =>
    simp only [mode,Ball.Many.remaining,shrink] at ih ⊢
    rw [ih,mul_assoc]

noncomputable def maskWeight (w : Fin n → ℝ) (z : Bits n) :=
  1 - 2 * ∑ i, if z i then w i else 0

noncomputable def filtered (F : Bits n → ℝ) (ys : List (Bits n)) (t : ℕ) (w : Fin n → ℝ) :=
  ∑ z, maskWeight w z * mode F ys t z

noncomputable def mix (x : ℝ) (y w : Fin n → ℝ) := x + ∑ i, w i * (y i - x)

theorem formula (F : Bits n → ℝ) (ys : List (Bits n)) (t : ℕ) (w : Fin n → ℝ) :
    filtered F ys t w = mix (Ball.Many.residual t F ys)
      (fun i ↦ Ball.Many.residual t (moved F (unit i)) ys) w := by
  have h (G : Bits n → ℝ) : Ball.Many.residual t G ys = ∑ z, mode G ys t z := rfl
  simp only [mix,h,moved_mode,unit_sign,← Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [maskWeight,sub_mul,one_mul,mul_assoc,Finset.sum_mul,Finset.mul_sum,sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases z i <;> simp; ring

def balanced (w : Bits n → Fin n → ℝ) :=
  ∀ s, (∑ i, w (Prediction.toggle i s) i) = ∑ i, w s i

theorem preserve (Z : Bits n → ℝ) (w : Bits n → Fin n → ℝ) (hw : balanced w) :
    (𝔼 s, mix (Z s) (fun i ↦ Z (Prediction.toggle i s)) (w s)) = 𝔼 s, Z s := by
  have h (i : Fin n) : (𝔼 s, w s i * Z (Prediction.toggle i s)) =
      𝔼 s, w (Prediction.toggle i s) i * Z s := by
    refine Fintype.expect_equiv (Prediction.toggle i) _ _ fun s ↦ ?_
    have he : Prediction.toggle i (Prediction.toggle i s) = s := by
      funext j
      by_cases h : j = i <;> simp [Prediction.toggle,h]
    rw [he]
  simp only [mix,mul_sub,Finset.expect_add_distrib,Finset.expect_sum_comm,
    Finset.expect_sub_distrib,h]
  rw [Finset.sum_sub_distrib,← Finset.expect_sum_comm,← Finset.expect_sum_comm]
  simp only [← Finset.sum_mul,hw _,sub_self,add_zero]

theorem mix_bound (x y : ℝ) (u v w : Fin n → ℝ) {b : ℝ} (h : |x-y| ≤ b)
    (hu : ∀ i, |u i - v i| ≤ b) :
    |mix x u w - mix y v w| ≤ (1 + 2 * ∑ i, |w i|) * b := by
  rw [mix,mix,add_sub_add_comm,← Finset.sum_sub_distrib,add_mul,one_mul]
  refine (abs_add_le _ _).trans (add_le_add h ?_)
  rw [mul_comm (2:ℝ),mul_assoc,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← mul_sub,sub_sub_sub_comm,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hu i) h)

variable (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)

noncomputable def chart (r : Bits n) :=
  moved (affine g p χ D (exactTable g p r)) r

theorem base (r : Bits n) : chart g p χ D r Parity.emptyBits = response g p χ D r 0 := by
  have he : Parity.combine r Parity.emptyBits = r := by funext i; simp [Parity.combine,Parity.emptyBits]
  rw [chart,moved,he]
  exact exact_star g p χ D _ (Or.inl rfl)

theorem neighbor (r : Bits n) (i : Fin n) :
    moved (chart g p χ D r) (unit i) Parity.emptyBits =
      response g p χ D (Prediction.toggle i r) 0 := by
  have he : Parity.combine (unit i) Parity.emptyBits = unit i := by
    funext j; simp [Parity.combine,Parity.emptyBits]
  rw [moved,he,chart,moved,unit_eq]
  exact exact_star g p χ D _ (Or.inr ⟨i,rfl⟩)

local notation "BlockE" => Fin d ⊕ Fin (n-d) ≃ Fin n

def smallOn (d : ℕ) (b : ℝ) (F : Bits n → ℝ) :=
  ∀ (e : Fin d ⊕ Fin (n-d) ≃ Fin n) (c : Bits (n-d)),
    (𝔼 x, |F (join e Bool (x,c))|) ≤ b

theorem shift {b : ℝ} {F : Bits n → ℝ} (hf : smallOn d b F) (s : Bits n) :
    smallOn d b (moved F s) := by
  intro e c
  obtain ⟨⟨u,v⟩,rfl⟩ := (join e Bool).surjective s
  simp only [moved,join_xor]
  exact le_trans (Fintype.expect_equiv (Parity.flipBy u) _
    (fun x ↦ |F (join e Bool (x,Parity.combine v c))|) (fun _ ↦ rfl)).le (hf e _)

theorem chart_small {b : ℝ} (hc : ∀ e : BlockE, Controlled g p e χ D b) (r : Bits n) :
    smallOn d b (chart g p χ D r) := by
  apply shift
  intro e c
  simp_rw [Edges.restrict]
  exact exterior_bound g p χ D _ (hc e) _ _

theorem chart_bound (r x : Bits n) : |chart g p χ D r x| ≤ 1 := by
  have hp (X : ProbComp Bool) : (Pr[= true | X]).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  unfold chart moved affine response complete score
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (hp _),
    (sub_le_self _ ENNReal.toReal_nonneg).trans (hp _)⟩

noncomputable def error (t d m : ℕ) (b : ℝ) :=
  ((1 + (t:ℝ)^8)^m - 1) * (b + (1/2)^d)

theorem local_bound (ht : 2 ≤ t) (hn : n = t^2*(2*d)) {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ e : BlockE, Controlled g p e χ D b)
    (r : Bits n) (ys : List (Bits n)) (w : Fin n → ℝ) :
    |mix (response g p χ D r 0) (fun i ↦ response g p χ D (Prediction.toggle i r) 0) w -
      filtered (chart g p χ D r) ys t w| ≤
      (1 + 2 * ∑ i, |w i|) * error t d ys.length b := by
  rw [formula]
  apply mix_bound
  · rw [← base]
    exact Ball.Many.reduction ht hn hb _ (chart_bound g p χ D r) (chart_small g p χ D hc r) _
  intro i
  rw [← neighbor]
  exact Ball.Many.reduction ht hn hb _ (fun _ ↦ chart_bound g p χ D r _)
    (shift (chart_small g p χ D hc r) (unit i)) _

noncomputable def result (t : ℕ) (Y : Bits n → List (Bits n)) (w : Bits n → Fin n → ℝ) :=
  |𝔼 r, filtered (chart g p χ D r) (Y r) t (w r)|

theorem reduction (ht : 2 ≤ t) (hn : n = t^2*(2*d)) {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ e : BlockE, Controlled g p e χ D b)
    (Y : Bits n → List (Bits n)) (w : Bits n → Fin n → ℝ) (hw : balanced w)
    {m : ℕ} (hm : ∀ s, (Y s).length ≤ m) {B : ℝ} (hB : ∀ s, ∑ i, |w s i| ≤ B) :
    |advantage g n p χ D - result g p χ D t Y w| ≤
      (1 + 2 * B) * ((1 + (t:ℝ)^8)^m * (b + (1/2)^d)) := by
  rw [genuine_gap,← preserve (fun s ↦ response g p χ D s 0) w hw,result]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
  refine (local_bound g p χ D ht hn hb hc s (Y s) (w s)).trans ?_
  have h0 : 0 ≤ B := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hB s)
  have ha : 1 ≤ 1 + (t:ℝ)^8 := by simp
  unfold error
  apply mul_le_mul (by gcongr; exact hB s) _ (mul_nonneg
    (sub_nonneg.mpr (one_le_pow₀ ha)) (by positivity)) (by positivity)
  exact mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans
    (pow_le_pow_right₀ ha (hm s))) (by positivity)

noncomputable def layer (S : Finset (Fin n)) (j : ℕ) (_ : Bits n) (i : Fin n) : ℝ :=
  if i ∈ S then (2 * (j:ℝ))⁻¹ else 0

theorem layer_balanced (S : Finset (Fin n)) (j : ℕ) : balanced (layer S j) := fun _ ↦ rfl

theorem layer_price (S : Finset (Fin n)) (j : ℕ) (s : Bits n) :
    ∑ i, |layer S j s i| ≤ (n:ℝ) := by
  refine le_trans (b := ∑ _i : Fin n, (1:ℝ)) (Finset.sum_le_sum fun i _ ↦ ?_) (by simp)
  unfold layer
  split
  · rw [abs_of_nonneg (by positivity)]
    by_cases hj : j = 0
    · simp [hj]
    have h : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    exact inv_le_one_of_one_le₀ (by linarith)
  simp

theorem layer_weight (S : Finset (Fin n)) (j : ℕ) (s z : Bits n) :
    maskWeight (layer S j s) z =
      1 - ((S.filter fun i ↦ z i = true).card:ℝ) / j := by
  have he : (∑ i, if z i then layer S j s i else 0) =
      ∑ _i ∈ S.filter (fun i ↦ z i = true), (2 * (j:ℝ))⁻¹ := by
    rw [Finset.sum_filter,← Finset.sum_filter_of_ne (s := Finset.univ)
      (p := fun i ↦ i ∈ S) (by intro i _ hi; by_contra h; simp [layer,h] at hi)]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [layer,hi]
  rw [maskWeight,he,Finset.sum_const,nsmul_eq_mul]
  by_cases hj : j = 0
  · simp [hj]
  field_simp

theorem layer_sum (S : Finset (Fin n)) (j : ℕ) (hj : j ≠ 0) (s : Bits n)
    (F : Bits n → ℝ) (ys : List (Bits n)) :
    filtered F ys t (layer S j s) =
      ∑ z ∈ Finset.univ.filter (fun z : Bits n ↦
        (S.filter fun i ↦ z i = true).card ≠ j ∧
        ∀ y ∈ ys, reach t < (diffSet y z).card),
        (1 - ((S.filter fun i ↦ z i = true).card:ℝ) / j) * mode F ys t z := by
  simp only [filtered,layer_weight]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro z hz hn
  by_cases h : (S.filter fun i ↦ z i = true).card = j
  · simp [h,hj]
  have he : ¬ ∀ y ∈ ys, reach t < (diffSet y z).card :=
    fun hy ↦ hn (Finset.mem_filter.mpr ⟨hz,h,hy⟩)
  push Not at he
  rw [mode,Ball.Many.outside _ _ _ he,mul_zero]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)
  (Y : ∀ k, Bits (dimension k) → List (Bits (dimension k)))
  (w : ∀ k, Bits (dimension k) → Fin (dimension k) → ℝ)

noncomputable def target (k : ℕ) :=
  result (native k) (publicSamples k) (fresh k) (D k) (k+1) (Y k) (w k)

theorem approximation (hl : Hard cubic) (hd : Small D P)
    (m : ℕ) (hm : ∀ k s, (Y k s).length ≤ m) (hw : ∀ k, balanced (w k))
    (B : Polynomial ℕ) (hB : ∀ k s, ∑ i, |w k s i| ≤ B.eval k) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        target D Y w k|) := by
  obtain ⟨b,hb,hu⟩ := uniform_menu P 1 hl
  have hsmall : negligible (fun k ↦ ENNReal.ofReal ((1/2)^cubic k)) := by
    refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
    intro k
    have hc : k ≤ cubic k := (Nat.le_succ k).trans (Nat.le_self_pow (by decide) _)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul
    (negligible_ofReal_add hb hsmall) ((1+2*B)*(1+(Polynomial.X+1)^8)^m))
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hc : ∀ e : LayoutAt cubic k,
      Controlled (native k) (publicSamples k) e (fresh k) (D k) (b k) := by
    intro e a t
    exact hu k _ (hd k) e (fun _ ↦ a) (fun _ ↦ t) (fun _ ↦ ⟨0,by simp⟩)
  have hb0 := (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans
    (hc (Prefix.splitAt (Block.fits k)) 0 0)
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
    Nat.cast_one,Nat.cast_ofNat,mul_assoc]
  simpa only [target,Nat.cast_add,Nat.cast_one,mul_assoc] using
    reduction _ _ _ _ (t := k+1) (by omega) (full_span k) hb0 hc
      (Y k) (w k) (hw k) (hm k) (hB k)

theorem circular_iff (hl : Hard cubic) (hd : Small D P)
    (m : ℕ) (hm : ∀ k s, (Y k s).length ≤ m) (hw : ∀ k, balanced (w k))
    (B : Polynomial ℕ) (hB : ∀ k s, ∑ i, |w k s i| ≤ B.eval k) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (target D Y w k)) := by
  have h := approximation D Y w hl hd m hm hw B hB
  constructor
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp
      ((le_abs_self _).trans (abs_sub_comm _ _).le))
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_abs_self _))

theorem layer_iff (hl : Hard cubic) (hd : Small D P)
    (m : ℕ) (hm : ∀ k s, (Y k s).length ≤ m)
    (S : ∀ k, Finset (Fin (dimension k))) (j : ℕ → ℕ) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal
      (target D Y (fun k ↦ layer (S k) (j k)) k)) := by
  refine circular_iff D Y _ hl hd m hm (fun k ↦ layer_balanced _ _) Flip.Original.size ?_
  intro k s
  rw [Flip.Original.size_eq]
  exact layer_price _ _ _

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux
