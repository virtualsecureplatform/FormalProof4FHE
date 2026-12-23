import FormalProof4FHE.LWE.GSWOneCircularSwitchSupport

/-! # Orthogonality of one-column responses at fixed exterior bodies -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Profile
open GSWSampling Restriction Prediction Extrapolate Interaction Security
  RecursiveQuadraticParameters GSWQuadraticPreimageParameters GSWSelfKey

section Finite
variable {n m q : ℕ} [NeZero q] (j : Fin m)
local notation "Mat" => Masks q n m
local notation "V" => (Fin m → ZMod q)
local notation "Phase" => (Bits n → V)

variable (a c : Bits n → ZMod q)

def pos (s : Bits n) (B : Mat) := vecMul (binaryEmbed s) B j + a s

noncomputable def diff (s : Bits n) (B : Mat) (b : ZMod q) : ℝ :=
  (if pos j a s B = b then 1 else 0) - (if pos j c s B = b then 1 else 0)

theorem evaluate (s : Bits n) (B : Mat) (H : ZMod q → ℝ) :
    ∑ b, diff j a c s B b * H b = H (pos j a s B) - H (pos j c s B) := by
  simp [diff,sub_mul,Finset.sum_sub_distrib]

theorem orthogonal (s t : Bits n) (hst : s ≠ t) (b : ZMod q) :
    (𝔼 B : Mat, diff j a c s B b * diff j a c t B b) = 0 := by
  let z := fun s : Bits n ↦ fun l : Fin m ↦ if l = j then a s else 0
  let w := fun s : Bits n ↦ fun l : Fin m ↦ if l = j then c s else 0
  let F := fun (_ : Mat) (x : V) ↦ if x j = b then (1:ℝ) else 0
  have he (u : Bits n) (B : Mat) : diff j a c u B b = change z w F u B := by
    simp [diff,pos,change,value,F,z,w]
    rfl
  simp_rw [he]
  exact Column.orthogonal z w F (j := j) (by intro u l h; simp [z,w,h])
    (by intro _ _ _; rfl) s t hst

theorem norm_bound (s : Bits n) (B : Mat) : ∑ b, (diff j a c s B b)^2 ≤ 2 := by
  simp_rw [sq]
  rw [evaluate]
  unfold diff
  split_ifs <;> norm_num

variable (G : Masks q n m → ZMod q → ℝ)

noncomputable def gap (s : Bits n) :=
  𝔼 B, (G B (pos j a s B) - G B (pos j c s B))

noncomputable def combination (W : Bits n → ℝ) (B : Mat) (b : ZMod q) :=
  ∑ s, W s * diff j a c s B b

theorem pairing (W : Bits n → ℝ) :
    (𝔼 B, ∑ b, combination j a c W B b * (G B b - 1/2)) =
      ∑ s, W s * gap j a c G s := by
  simp only [combination,Finset.sum_mul,mul_assoc]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod q)))
    (t := (Finset.univ : Finset (Bits n)))]
  simp_rw [← Finset.mul_sum,evaluate,sub_sub_sub_cancel_right]
  rw [Finset.expect_sum_comm]
  simp only [gap,Finset.mul_expect]

theorem combination_sq (W : Bits n → ℝ) (b : ZMod q) :
    (𝔼 B, (combination j a c W B b)^2) =
      ∑ s, W s ^ 2 * 𝔼 B, (diff j a c s B b)^2 := by
  simp only [combination,sq,Finset.sum_mul,Finset.mul_sum,Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single s]
  · rw [Finset.mul_expect]
    exact Finset.expect_congr rfl fun B _ ↦ by ring
  · intro t _ ht
    have he (B : Mat) : W s * diff j a c s B b * (W t * diff j a c t B b) =
        W s * W t * (diff j a c s B b * diff j a c t B b) := by ring
    simp_rw [mul_comm (W t * diff j a c t _ b) (W s * diff j a c s _ b)]
    simp only [he,← Finset.mul_expect,orthogonal j a c s t ht.symm,mul_zero]
  simp

theorem combination_bound (W : Bits n → ℝ) :
    (𝔼 B, ∑ b, (combination j a c W B b)^2) ≤ 2 * ∑ s, (W s)^2 := by
  rw [Finset.expect_sum_comm]
  simp_rw [combination_sq]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← Finset.mul_sum,← Finset.expect_sum_comm,mul_comm 2]
  exact mul_le_mul_of_nonneg_left
    (Finset.expect_le Finset.univ_nonempty (fun B _ ↦ norm_bound j a c s B)) (sq_nonneg _)

theorem energy (hb : ∀ B b, G B b ∈ Set.Icc (0:ℝ) 1) :
    ∑ s, (gap j a c G s)^2 ≤ (q:ℝ)/2 := by
  let W := gap j a c G
  have ht : (𝔼 B, ∑ b, (4 * (combination j a c W B b * (G B b - 1/2)) -
      (combination j a c W B b)^2)) ≤ (q:ℝ) := by
    refine Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_
    refine le_trans (b := ∑ _ : ZMod q, (1:ℝ)) (Finset.sum_le_sum fun b _ ↦ ?_) (by simp)
    have hh := hb B b
    nlinarith [sq_nonneg (combination j a c W B b - 2*(G B b - 1/2)),hh.1,hh.2]
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.expect_sub_distrib,
    ← Finset.mul_expect,pairing] at ht
  have hu := combination_bound j a c W
  change (4 * ∑ s, W s * W s) - _ ≤ _ at ht
  simp_rw [← sq] at ht
  change ∑ s, (W s)^2 ≤ _
  linarith

variable (F : Masks q n m → (Fin m → ZMod q) → ℝ)

noncomputable def profile (A : Mat) (x : V) (B : Mat) (b : ZMod q) :=
  F (Local.splice j A B) (Function.update x j b)

noncomputable def peak (A : Mat) (x : V) (s : Bits n) :=
  Finset.univ.sup' Finset.univ_nonempty fun ac : ZMod q × ZMod q ↦
    |gap j (fun _ ↦ ac.1) (fun _ ↦ ac.2) (profile j F A x) s|

theorem reach (A : Mat) (x : V) (s : Bits n) :
    ∃ u v : ZMod q, peak j F A x s =
      |gap j (fun _ ↦ u) (fun _ ↦ v) (profile j F A x) s| := by
  obtain ⟨⟨u,v⟩,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun ac : ZMod q × ZMod q ↦
      |gap j (fun _ ↦ ac.1) (fun _ ↦ ac.2) (profile j F A x) s|)
  exact ⟨u,v,he⟩

theorem profile_energy (hb : ∀ A x, F A x ∈ Set.Icc (0:ℝ) 1) (A : Mat) (x : V) :
    ∑ s, (peak j F A x s)^2 ≤ (q:ℝ)/2 := by
  choose u v hu using reach j F A x
  have he (s : Bits n) : peak j F A x s = |gap j u v (profile j F A x) s| := hu s
  simp_rw [he,sq_abs]
  exact energy j u v _ (fun _ _ ↦ hb _ _)

theorem sparse (hb : ∀ A x, F A x ∈ Set.Icc (0:ℝ) 1) (A : Mat) (x : V)
    {τ : ℝ} (ht : 0 ≤ τ) :
    ((Finset.univ.filter (fun s ↦ τ ≤ peak j F A x s)).card : ℝ) * τ^2 ≤ (q:ℝ)/2 := by
  let S := Finset.univ.filter (fun s ↦ τ ≤ peak j F A x s)
  refine le_trans (b := ∑ _ ∈ S, τ^2) (by simp [S]) ?_
  refine le_trans (b := ∑ s ∈ S, (peak j F A x s)^2)
    (Finset.sum_le_sum fun s hs ↦ pow_le_pow_left₀ ht (Finset.mem_filter.mp hs).2 2) ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun _ _ _ ↦ sq_nonneg _)).trans (profile_energy j F hb A x)

variable (z w : Bits n → Fin m → ZMod q)

noncomputable def exterior (s : Bits n) (A : Mat) := vecMul (binaryEmbed s) A + z s

theorem identify (hj : ∀ s l, l ≠ j → z s l = w s l) (A : Mat) (s : Bits n) :
    (𝔼 B, change z w F s (Local.splice j A B)) =
      gap j (fun _ ↦ z s j) (fun _ ↦ w s j) (profile j F A (exterior z s A)) s := by
  refine Finset.expect_congr rfl fun B _ ↦ ?_
  have h (v : Phase) (hv : ∀ l, l ≠ j → z s l = v s l) :
      value v F s (Local.splice j A B) =
        profile j F A (exterior z s A) B (pos j (fun _ ↦ v s j) s B) := by
    unfold value profile
    apply congrArg (F _)
    funext l
    by_cases hl : l = j
    · subst l
      simp [pos,vecMul,dotProduct,Local.splice]
    simp [exterior,vecMul,dotProduct,Local.splice,hl,hv l hl]
  exact congrArg₂ (· - ·) (h z (fun _ _ ↦ rfl)) (h w (hj s))

noncomputable def step (A : Mat) (s : Bits n) :=
  𝔼 B, change z w F s (Local.splice j A B)

noncomputable def table (A : Mat) (s t : Bits n) :=
  peak j F A (exterior z t A) s

theorem diagonal (hj : ∀ s l, l ≠ j → z s l = w s l) (A : Mat) (s : Bits n) :
    |step j F z w A s| ≤ table j F z A s s := by
  rw [step,identify j F z w hj]
  exact Finset.le_sup' (f := fun ac : ZMod q × ZMod q ↦
    |gap j (fun _ ↦ ac.1) (fun _ ↦ ac.2) (profile j F A (exterior z s A)) s|)
    (Finset.mem_univ (z s j,w s j))

variable (ρ : ℝ)

/-- Keep only the diagonals whose square exceeds the scaled row energy. -/
def exceptional (A : Mat) (s : Bits n) :=
  ρ^2 * (∑ t, (table j F z A s t)^2) / q < (table j F z A s s)^2

open scoped Classical in
noncomputable def kept (A : Mat) (s : Bits n) :=
  if exceptional j F z ρ A s then step j F z w A s else 0

theorem few (A : Mat) (s : Bits n) (hs : exceptional j F z ρ A s) (R : ℝ) (hr : 0 < R) :
    let S := Finset.univ.filter fun t ↦ table j F z A s s ^ 2 ≤ R ^ 2 * table j F z A s t ^ 2
    ρ^2 * (S.card : ℝ) < q * R^2 := by
  intro S
  let h := table j F z A s
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have ha : ρ^2 * (∑ t, h t ^ 2) < h s ^ 2 * q := (div_lt_iff₀ hq).mp hs
  have hp : 0 < h s ^ 2 := pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) ha) hq.le
  have hb : (S.card : ℝ) * h s ^ 2 ≤ R^2 * ∑ t, h t ^ 2 := by
    rw [← nsmul_eq_mul,← Finset.sum_const,Finset.mul_sum]
    exact (Finset.sum_le_sum (fun t ht ↦ (show h s ^ 2 ≤ R^2 * h t ^ 2 from
      (Finset.mem_filter.mp ht).2))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ ↦ by positivity))
  apply lt_of_mul_lt_mul_right _ hp.le
  calc
    _ = ρ^2 * (S.card * h s ^ 2) := by ring
    _ ≤ ρ^2 * (R^2 * ∑ t, h t ^ 2) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = R^2 * (ρ^2 * ∑ t, h t ^ 2) := by ring
    _ < R^2 * (h s ^ 2 * q) := mul_lt_mul_of_pos_left ha (by positivity)
    _ = _ := by ring

def Budget (τ : ℝ) : Prop :=
  ∀ A x, ρ^2 * (∑ s, (peak j F A x s)^2) ≤ τ^2 * q

theorem basic_budget (hb : ∀ A x, F A x ∈ Set.Icc (0:ℝ) 1) : Budget j F ρ ρ := by
  intro A x
  exact mul_le_mul_of_nonneg_left
    ((profile_energy j F hb A x).trans (by linarith)) (sq_nonneg _)

theorem discard_scaled {τ : ℝ} (hb : Budget j F ρ τ)
    (hj : ∀ s l, l ≠ j → z s l = w s l) (hτ : 0 ≤ τ) (A : Mat) :
    (𝔼 s, |step j F z w A s - kept j F z w ρ A s|) ≤ τ := by
  let f := fun s ↦ |step j F z w A s - kept j F z w ρ A s|
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have he (s : Bits n) : (f s)^2 ≤
      ρ^2 * (∑ t, (table j F z A s t)^2) / q := by
    unfold f kept
    split
    · rw [sub_self,abs_zero]
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
      positivity
    next h =>
      rw [sub_zero]
      exact (pow_le_pow_left₀ (abs_nonneg _) (diagonal j F z w hj A s) 2).trans
        (le_of_not_gt h)
  have hu := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Bits n ↦ (1:ℝ)) f
  simp only [one_mul,one_pow,Fintype.expect_const] at hu
  suffices (𝔼 s, (f s)^2) ≤ τ^2 by
    exact le_of_sq_le_sq (hu.trans this) hτ
  refine (Finset.expect_le_expect fun s _ ↦ he s).trans ?_
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_div,← Finset.mul_sum,Finset.sum_comm]
  have hcard : 0 < (Fintype.card (Bits n):ℝ) := by positivity
  rw [div_le_iff₀ hcard,div_le_iff₀ hq,Finset.mul_sum]
  refine (Finset.sum_le_sum fun t _ ↦ hb A (exterior z t A)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)
theorem discard (hb : ∀ A x, F A x ∈ Set.Icc (0:ℝ) 1)
    (hj : ∀ s l, l ≠ j → z s l = w s l) (hρ : 0 ≤ ρ) (A : Mat) :
    (𝔼 s, |step j F z w A s - kept j F z w ρ A s|) ≤ ρ :=
  discard_scaled j F z w ρ (basic_budget j F ρ hb) hj hρ A

noncomputable def signed := 𝔼 A, 𝔼 s, kept j F z w ρ A s

theorem one_scaled {τ : ℝ} (hb : Budget j F ρ τ)
    (hj : ∀ s l, l ≠ j → z s l = w s l) (hτ : 0 ≤ τ) :
    |scoreAt z F - scoreAt w F - signed j F z w ρ| ≤ τ := by
  have h : scoreAt z F - scoreAt w F = 𝔼 A, 𝔼 s, step j F z w A s := by
    rw [Support.signed,Finset.expect_comm (f := fun A s ↦ step j F z w A s)]
    simp only [step,Local.resample,Support.delta]
  rw [h,signed,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_)
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (discard_scaled j F z w ρ hb hj hτ A)
theorem one (hb : ∀ A x, F A x ∈ Set.Icc (0:ℝ) 1)
    (hj : ∀ s l, l ≠ j → z s l = w s l) (hρ : 0 ≤ ρ) :
    |scoreAt z F - scoreAt w F - signed j F z w ρ| ≤ ρ :=
  one_scaled j F z w ρ (basic_budget j F ρ hb) hj hρ

noncomputable def total (a b : Phase) (H : Mat → V → ℝ) (τ : ℝ) :=
  ∑ l : Fin m, signed l H (Local.stage a b l.val) (Local.stage a b (l.val+1)) τ

theorem telescope_scaled (a b : Phase) (H : Mat → V → ℝ) (r τ : ℝ) (hτ : 0 ≤ τ)
    (hb : ∀ l, Budget l H r τ) :
    |scoreAt a H - scoreAt b H - total a b H r| ≤ (m:ℝ) * τ := by
  let f := fun t ↦ scoreAt (Local.stage a b t) H
  have he : (∑ l : Fin m, (f l.val - f (l.val+1))) = scoreAt a H - scoreAt b H := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Eq.trans (b := f 0 - f m) ?_ ?_
    · rw [← Finset.sum_range_sub' f m]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [dite_eq_left (Finset.mem_range.mp hi)]
    have hz : Local.stage a b 0 = a := by funext s l; simp [Local.stage]
    have hw : Local.stage a b m = b := by funext s l; simp [Local.stage]
    unfold f
    rw [hz,hw]
  rw [← he,total,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ ↦ τ) fun l _ ↦ ?_).trans_eq (by simp))
  refine one_scaled l H _ _ r (hb l) ?_ hτ
  intro s i hi
  have : i.val ≠ l.val := fun h ↦ hi (Fin.ext h)
  simp [Local.stage,show i.val < l.val + 1 ↔ i.val < l.val by omega]
theorem telescope (a b : Phase) (H : Mat → V → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hb : ∀ A x, H A x ∈ Set.Icc (0:ℝ) 1) :
    |scoreAt a H - scoreAt b H - total a b H τ| ≤ (m:ℝ) * τ :=
  telescope_scaled a b H τ τ hτ (fun l ↦ basic_budget l H τ hb)

variable (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q))
  (D : Observer g n p) {d : ℕ} (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "M" => errorCount g n p

noncomputable def residual (τ : ℝ) :=
  𝔼 t, total (signalAt g p Parity.emptyBits) (signalAt g p (cut (internalCheck e) t))
    (Mask.smooth g p χ D) τ

theorem comparison_scaled {b : ℝ} (hb : Controlled g p e χ D b) (r τ : ℝ) (hτ : 0 ≤ τ)
    (hp : ∀ l, Budget l (Mask.smooth g p χ D) r τ) :
    abs (advantage g n p χ D - |residual g p χ D e r|) ≤ (M:ℝ) * τ + b := by
  let c := internalCheck e
  have h := Partial.subcube Parity.emptyBits c.edges g p e χ D c.complete hb
  rw [genuine g p D (whole n) χ]
  have he : Restriction.internal (whole n) g p =
      gamePhase Parity.emptyBits g p (whole n) := (funext (genuine_phase g p (whole n))).symm
  rw [he]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  unfold residual
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Bits d))) Finset.univ_nonempty
    (gapAt _ _ _ _ _ _),← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_ (add_le_add le_rfl h))
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Bits d))) Finset.univ_nonempty
    ((M:ℝ) * τ),← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun t _ ↦ ?_
  let y := gapAt g p D (whole n) χ (gamePhase (cut c t) g p (whole n))
  refine (abs_sub_le _ (y + total (signalAt g p Parity.emptyBits) (signalAt g p (cut c t)) (Mask.smooth g p χ D) r) _).trans (add_le_add ?_
    (by rw [add_sub_cancel_right]; exact le_rfl))
  rw [← sub_sub]
  unfold y
  rw [gapAt,gapAt,sub_sub_sub_cancel_right,score_eq,score_eq]
  exact telescope_scaled _ _ _ r τ hτ hp

theorem comparison {b : ℝ} (hb : Controlled g p e χ D b) (τ : ℝ) (hτ : 0 ≤ τ) :
    abs (advantage g n p χ D - |residual g p χ D e τ|) ≤ (M:ℝ) * τ + b :=
  comparison_scaled g p χ D e hb τ τ hτ (fun l ↦ basic_budget l _ τ (by
    intro A x
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    change _ ≤ (1:ℝ≥0∞).toReal
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one))

end Finite

theorem approximation {r : ℕ → ℕ} (hl : Hard r) {P : Polynomial ℕ}
    (D : ∀ k, ViewObserver k) (hd : Small D P) (e : ∀ k, LayoutAt r k) :
    negligible (fun k ↦ ENNReal.ofReal
      (abs (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        |residual (native k) (publicSamples k) (fresh k) (D k) (e k) ((1/2)^k)|))) := by
  obtain ⟨b,hb,hu⟩ := uniform_menu P 1 hl
  have hm : negligible (fun k ↦ ENNReal.ofReal ((count k:ℝ) * (1/2)^k)) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul
      DiscreteGaussianTail.half_pow_negligible rowPolynomial)
    intro k
    rw [rowPolynomial_eval,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine negligible_of_le ?_ (negligible_ofReal_add hm hb)
  intro k
  apply ENNReal.ofReal_le_ofReal
  refine comparison _ _ _ _ _ ?_ _ (by positivity)
  intro x T
  exact hu k _ (hd k) (e k) (fun _ ↦ x) (fun _ ↦ T) (fun _ ↦ ⟨0,by simp⟩)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Profile
