import FormalProof4FHE.LWE.GSWOneCircularStoredParityExterior

/-! # Guessing the binary secret from a randomized summary of the remaining key -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Leakage
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Digits.Exterior (Test effect side)
open scoped Classical

structure Summary (k : ℕ) where
  Label : Type
  [finite : Fintype Label]
  encode : View k → Label → ℝ
  positive : ∀ x i, 0 ≤ encode x i
  normalized : ∀ x, ∑ i, encode x i = 1
  read : Label → Test k
  bounded : ∀ i B b, read i B b ∈ Set.Icc (0:ℝ) 1

attribute [instance] Summary.finite

variable (k : ℕ) (C : Summary k)
local notation "avg" => Conditional.mean k

noncomputable def law (s : Secret k) (i : C.Label) :=
  avg (fun x ↦ C.encode (side k s x) i)

theorem positive (s : Secret k) (i : C.Label) : 0 ≤ law k C s i := by
  rw [← Conditional.constant k 0]
  exact Trace.mono k fun _ ↦ C.positive _ _

theorem normalized (s : Secret k) : ∑ i, law k C s i = 1 := by
  simp only [law,Conditional.mean]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,C.normalized]
  exact Conditional.constant k 1

noncomputable def top (i : C.Label) :=
  Finset.univ.sup' Finset.univ_nonempty (fun s ↦ law k C s i)

noncomputable def guess :=
  (∑ i, top k C i) / (Fintype.card (Secret k) : ℝ)

theorem optimal :
    ∃ f : C.Label → Secret k,
      guess k C = (∑ i, law k C (f i) i) / (Fintype.card (Secret k) : ℝ) ∧
      ∀ g : C.Label → Secret k,
        (∑ i, law k C (g i) i) / (Fintype.card (Secret k) : ℝ) ≤ guess k C := by
  choose f _ hf using fun i : C.Label ↦ Finset.exists_mem_eq_sup'
    Finset.univ_nonempty (fun s ↦ law k C s i)
  refine ⟨f,?_,fun g ↦ ?_⟩
  · simp only [guess,top,hf]
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦
      Finset.le_sup' (f := fun s ↦ law k C s i) (Finset.mem_univ (g i))) (by positivity)

theorem cardinal : guess k C ≤
    (Fintype.card C.Label : ℝ) / (Fintype.card (Secret k) : ℝ) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (b := ∑ _ : C.Label, (1 : ℝ)) (Finset.sum_le_sum fun i _ ↦ ?_) (by simp)
  refine Finset.sup'_le _ _ fun s _ ↦ ?_
  rw [← normalized k C s]
  exact Finset.single_le_sum (fun l _ ↦ positive k C s l) (Finset.mem_univ i)

noncomputable def signal (s : Secret k) :=
  ∑ i, law k C s i * effect k (C.read i) s

theorem jensen (s : Secret k) :
    (signal k C s)^2 ≤ ∑ i, law k C s i * (effect k (C.read i) s)^2 := by
  let a := signal k C s
  have h : ∑ i, law k C s i * (2*a*effect k (C.read i) s - a^2) ≤
      ∑ i, law k C s i * (effect k (C.read i) s)^2 :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (effect k (C.read i) s - a)]) (positive k C s i)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,normalized,one_mul,
    mul_left_comm (law k C s _) (2*a),← Finset.mul_sum] at h
  unfold a signal at *
  linarith

theorem entropy (hk : 1 ≤ k) :
    (𝔼 s, signal k C s)^2 ≤ (2:ℝ)^k * guess k C := by
  refine (Tangent.mean_square _).trans ?_
  refine (Finset.expect_le_expect fun s _ ↦ jensen k C s).trans ?_
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_comm,guess,← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  have hm (s : Secret k) : law k C s i ≤ top k C i :=
    Finset.le_sup' (f := fun u ↦ law k C u i) (Finset.mem_univ s)
  have hn := (positive k C (Swap.fallback k) i).trans (hm _)
  refine (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (hm s)
    (sq_nonneg (effect k (C.read i) s))).trans ?_
  rw [← Finset.mul_sum,mul_comm ((2:ℝ)^k)]
  exact mul_le_mul_of_nonneg_left (Exterior.energy k hk _ (C.bounded i)) hn

variable (D : ViewObserver k)

noncomputable def exactSignal (s : Secret k) :=
  avg (fun x ↦ effect k (Exterior.test k D (side k s x)) s)

noncomputable def error :=
  |𝔼 s, (exactSignal k D s - signal k C s)|

theorem comparison (hk : 1 ≤ k) :
    |PublicBit.gap k D - error k C D| ≤ Real.sqrt ((2:ℝ)^k * guess k C) := by
  rw [Exterior.diagonal,error,Finset.expect_sub_distrib]
  change |(|𝔼 s, exactSignal k D s| - |(𝔼 s, exactSignal k D s) - 𝔼 s, signal k C s|)| ≤ _
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_cancel]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact entropy k C hk)

noncomputable def model (v : View k) : Test k :=
  fun B b ↦ ∑ i, C.encode v i * C.read i B b

theorem linear (s : Secret k) :
    signal k C s = avg (fun x ↦ effect k (model k C (side k s x)) s) := by
  have he (v : View k) :
      effect k (model k C v) s = ∑ i, C.encode v i * effect k (C.read i) s := by
    unfold effect
    simp only [Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Profile.gap,
      Finset.mul_expect,← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun B _ ↦ ?_
    simp only [mul_sub,Finset.sum_sub_distrib]
    have hb (b : ZMod (modulus k)) :
        (∑ u, Pr[= u | fresh k].toReal * model k C v B (b+u)) =
          ∑ i, C.encode v i * (∑ u, Pr[= u | fresh k].toReal * C.read i B (b+u)) := by
      simp only [model,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ mul_left_comm _ _ _
    exact congrArg₂ (· - ·) (hb _) (hb _)
  simp only [signal,law,Conditional.mean,he,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Profile

theorem close (F G : Test k) {δ : ℝ} (h : ∀ B b, |F B b - G B b| ≤ δ) (s : Secret k) :
    |effect k F s - effect k G s| ≤ δ + δ := by
  have hb (B b) :
      |Noise.blur (Noise.prob (fresh k)) F B b - Noise.blur (Noise.prob (fresh k)) G B b| ≤ δ := by
    simp only [Noise.blur,← Finset.sum_sub_distrib,← mul_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ u, Noise.prob (fresh k) u * δ := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [abs_mul,abs_of_nonneg (show 0 ≤ Noise.prob (fresh k) u from ENNReal.toReal_nonneg)]
        exact mul_le_mul_of_nonneg_left (h _ _) ENNReal.toReal_nonneg
      _ = δ := by rw [← Finset.sum_mul,Noise.prob_sum (fresh k) (UniformInterval.sample_total _ _ _),one_mul]
  unfold effect Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Profile.gap
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_)
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (hb B _) (hb B _))

def Approximates (δ : View k → ℝ) : Prop :=
  ∀ s x B b, |Exterior.test k D (side k s x) B b - model k C (side k s x) B b| ≤ δ (side k s x)

noncomputable def loss (δ : View k → ℝ) :=
  𝔼 s, avg (fun x ↦ δ (side k s x))

theorem approximate {δ : View k → ℝ} (ha : Approximates k C D δ) :
    error k C D ≤ loss k δ + loss k δ := by
  simp only [error,exactSignal,linear,loss,← Finset.expect_add_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  simp only [Conditional.mean,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← mul_sub,← mul_add]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  have hw : 0 ≤ Conditional.weight k x := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [abs_mul,abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (close k _ _ (ha s x) s) hw

theorem finite (hk : 1 ≤ k) {δ : View k → ℝ} (ha : Approximates k C D δ) :
    PublicBit.gap k D ≤ loss k δ + loss k δ + Real.sqrt ((2:ℝ)^k * guess k C) := by
  linarith [approximate k C D ha,le_of_abs_le (comparison k C D hk)]

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

variable (S : ∀ j, Summary j) (O : ∀ j, ViewObserver j) (ε : ∀ j, View j → ℝ)

theorem root_decay
    (hg : negligible (fun j ↦ ENNReal.ofReal ((2:ℝ)^j * guess j (S j)))) :
    negligible (fun j ↦ ENNReal.ofReal (Real.sqrt ((2:ℝ)^j * guess j (S j)))) := by
  refine SearchFiber.decay_of_square _ (fun j ↦ Real.sqrt_nonneg _) ?_
  refine negligible_of_le ?_ hg
  intro j
  by_cases h : 0 ≤ (2:ℝ)^j * guess j (S j)
  · rw [Real.sq_sqrt h]
  · simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]

theorem secure
    (ha : ∀ᶠ j in Filter.atTop, Approximates j (S j) (O j) (ε j))
    (he : negligible (fun j ↦ ENNReal.ofReal (loss j (ε j))))
    (hg : negligible (fun j ↦ ENNReal.ofReal ((2:ℝ)^j * guess j (S j)))) :
    negligible (fun j ↦ ENNReal.ofReal (PublicBit.gap j (O j))) := by
  have hs := root_decay S hg
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add he he) hs)
  filter_upwards [ha,Filter.eventually_ge_atTop 1] with j hj hj'
  exact ENNReal.ofReal_le_ofReal (finite j (S j) (O j) hj' hj)

theorem label_cost (hc : Fintype.card C.Label * 2^(k+k) ≤ 2^dimension k) :
    (2:ℝ)^k * guess k C ≤ (1/2:ℝ)^k := by
  have hn : Fintype.card (Secret k) = 2^dimension k := by simp [Secret,Prediction.Bits]
  refine (mul_le_mul_of_nonneg_left (cardinal k C) (by positivity : (0:ℝ) ≤ 2^k)).trans ?_
  rw [hn,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,one_div,inv_pow,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm ((2:ℝ)^k),mul_assoc,← pow_add]
  exact_mod_cast hc

theorem limited
    (ha : ∀ᶠ j in Filter.atTop, Approximates j (S j) (O j) (ε j))
    (he : negligible (fun j ↦ ENNReal.ofReal (loss j (ε j))))
    (hc : ∀ᶠ j in Filter.atTop, Fintype.card (S j).Label * 2^(j+j) ≤ 2^dimension j) :
    negligible (fun j ↦ ENNReal.ofReal (PublicBit.gap j (O j))) := by
  apply secure S O ε ha he
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [hc] with j hj
  exact ENNReal.ofReal_le_ofReal (label_cost j _ hj)

theorem circular (hl : Hard dimension)
    (h : ∀ (P : Polynomial ℕ) (A : ∀ j, ViewObserver j), Small A P →
      ∃ (T : ∀ j, Summary j) (δ : ∀ j, View j → ℝ),
        (∀ᶠ j in Filter.atTop, Approximates j (T j) (A j) (δ j)) ∧
        negligible (fun j ↦ ENNReal.ofReal (loss j (δ j))) ∧
        negligible (fun j ↦ ENNReal.ofReal ((2:ℝ)^j * guess j (T j)))) :
    Circular := by
  apply (PublicBit.circular_iff hl).mpr
  intro P A ha
  obtain ⟨T,δ,ht,hd,hg⟩ := h P A ha
  exact secure T A δ ht hd hg

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Leakage
