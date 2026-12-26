import FormalProof4FHE.LWE.GSWOneCircularPivotSpectrumEnergy
import FormalProof4FHE.LWE.GSWOneCircularProjectionCellsEstimate

/-! # Ordinary binary LWE security from a separate rank bound on each batch -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PivotSpectrum
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open NativeSpan (mass applyRow matrix_kernel weighted)
open WalshProduct (energy factor signal)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open NativeWindow (prepare sample)
open OrientationResidual (residual)
open OrientationBudget (rounds ratio)

/-! ## Stability under all simulation coins -/

section

variable {n : ℕ}
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Mat" => Matrix (Bits n) (Bits n) ℝ

def Good (f : Fn) : Prop := (∀ s, |f s| ≤ 1) ∧ SmallSpectrum f

theorem small_iff (f : Fn) : SmallSpectrum f ↔
    (∑ w, |coefficient f w|) ≤ Real.sqrt ((2:ℝ)^(n/2)) := by
  exact (Real.le_sqrt (by positivity) (by positivity)).symm

theorem Good.uniform {X : Type} [Fintype X] [Nonempty X] {F : X → Fn}
    (hf : ∀ x, Good (F x)) : Good (fun s ↦ 𝔼 x, F x s) := by
  refine ⟨fun s ↦ (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun x _ ↦ (hf x).1 s), (small_iff _).mpr ?_⟩
  have hc (w : K) : coefficient (fun s ↦ 𝔼 x, F x s) w = 𝔼 x, coefficient (F x) w := by
    simp only [coefficient,Finset.mul_expect]
    exact Finset.expect_comm _ _ _
  simp only [hc]
  refine (Finset.sum_le_sum fun w _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_le Finset.univ_nonempty fun x _ ↦ (small_iff _).mp (hf x).2

theorem abs_draw {X : Type} [Fintype X] (μ : ProbComp X) (f : X → ℝ) :
    |expectation μ f| ≤ expectation μ (fun x ↦ |f x|) := by
  simpa only [expectation_const,sub_zero] using NativeAux.abs_average μ f (fun _ ↦ 0)

theorem Good.draw {X : Type} [Fintype X] (μ : ProbComp X) {F : X → Fn}
    (hf : ∀ x, Good (F x)) : Good (fun s ↦ expectation μ (fun x ↦ F x s)) := by
  constructor
  · intro s
    refine (abs_draw _ _).trans ?_
    simpa only [expectation_const] using Span.mono_E μ (fun x ↦ (hf x).1 s)
  apply (small_iff _).mpr
  have hc (w : K) : coefficient (fun s ↦ expectation μ (fun x ↦ F x s)) w =
      expectation μ (fun x ↦ coefficient (F x) w) := by
    simp only [coefficient,HelperEntropy.exchange,expectation_const_mul]
  simp only [hc]
  refine (Finset.sum_le_sum fun w _ ↦ abs_draw _ _).trans ?_
  have he (g : X → K → ℝ) : (∑ w, expectation μ (fun x ↦ g x w)) =
      expectation μ (fun x ↦ ∑ w, g x w) := by
    simp only [expectation,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he (fun x w ↦ |coefficient (F x) w|)]
  simpa only [expectation_const] using Span.mono_E μ (fun x ↦ (small_iff _).mp (hf x).2)

theorem of_rank (A : Mat) (ha : ∀ i j, |A i j| ≤ 1) (hr : A.rank ≤ 2^(n/2)) :
    Good (mean A) := by
  refine ⟨fun s ↦ (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ ha _ _),?_⟩
  exact (spectral A ha).trans (by exact_mod_cast hr)

end

/-! ## Varying the low pivots of one raw key at a time -/

section

open StoredParity.Circuit.Correction.Worst.Padding (dim_formula)
open ProjectionCells (response)
open ProjectionSize (low)
open HelperEntropy (exchange)
open NativeOrientation (act)
open NativeBias (pay)

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))
local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "scaleOK" => atRoot k ≤ k

/-- Keep every raw word fixed except for the selected low bits, then
normalize and restore. The two arguments vary independently. -/
noncomputable def table (F : Family) (X : Obs) : Matrix Ks Ks ℝ :=
  Matrix.of fun b t ↦ pay k F (prepare k b X) t

theorem bounded (F : Family) (X : Obs) (b t : Ks) : |table k F X b t| ≤ 1 := by
  rw [table,Matrix.of_apply,pay,abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one

theorem mean_eq (F : Family) (X : Obs) (s : Ks) :
    (𝔼 b, pay k (sample k b id F) X s) = mean (table k F X) s := by
  have he (b : Ks) : combine s b = combine b s := by
    funext i
    exact Bool.xor_comm _ _
  simp only [NativeWindow.sample,pay,id_eq,NativeWindow.post_score,he,mean,table,Matrix.of_apply]

theorem formula (hk : scaleOK) (F : Family) (T : Tmat) (z : im) (s : Ks) :
    response k d hk F T z s =
      𝔼 c, expectation (ProbComp.sampleIID (count k) (NativeBias.coins
        (d (atRoot k)) (count (atRoot k)+count (atRoot k)) (narrow (atRoot k)))) fun x ↦
        expectation (ProbComp.sampleIID (count k) (fresh k)) fun e ↦
          mean (table k F (ProjectionSize.simulate k d hk c x T e z)) s := by
  rw [response,Finset.expect_comm]
  simp only [ProjectionSize.payoff,← mean_eq,exchange]

theorem bound (hk : scaleOK) (F : Family) (T : Tmat) (z : im) (s : Ks) :
    |response k d hk F T z s| ≤ 1 := by
  simp only [response,ProjectionSize.payoff,pay]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun c _ ↦ ?_)
  refine (abs_draw _ _).trans ?_
  have hy {X : Type} [Fintype X] (μ : ProbComp X) {f : X → ℝ}
      (h : ∀ x, |f x| ≤ 1) : expectation μ (fun x ↦ |f x|) ≤ 1 := by
    simpa only [expectation_const] using Span.mono_E μ h
  refine hy _ fun x ↦ (abs_draw _ _).trans (hy _ fun e ↦ ?_)
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one

def Local (F : Family) := ∀ X, (table k F X).rank ≤ 2^(N/2)

theorem good (hk : scaleOK) (F : Family) (hl : Local k F) (T : Tmat) (z : im) :
    Good (response k d hk F T z) := by
  rw [show response k d hk F T z = _ from funext (formula k d hk F T z)]
  refine Good.uniform fun c ↦ Good.draw _ fun x ↦ Good.draw _ fun e ↦ ?_
  exact of_rank _ (bounded k F _) (hl _)

end

/-! ## Fresh-key security under a rank condition at each batch -/

section

open StoredParity.Circuit.Correction.Worst.Padding (dim_formula)
open ProjectionCells (response)
open ProjectionSize (low)
open HelperEntropy (exchange)
open NativeOrientation (act)
open NativeBias (pay)

variable (k : ℕ) (d : ℕ → ℕ)
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "scaleOK" => atRoot k ≤ k
local notation "H" => OrientationBudget.rounds d k
local notation "g" => ProjectionSize.length d k
local notation "Half" => (1/2:ℝ)^k

def FitsAt (d : ℕ → ℕ) (k : ℕ) := 8192*(ProjectionSize.length d k + k + 1) ≤ dimension k

theorem room (hd : ∀ i, d i ≤ dimension i) : ∀ᶠ i in atTop, FitsAt d i := by
  filter_upwards [NativeHints.room 8192] with i hi
  have he : ProjectionSize.length d i + i + 1 ≤ NativeHints.reserve i := by
    unfold ProjectionSize.length NativeHints.reserve
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hd _)) _) _
  rw [FitsAt,dim_formula]
  exact (Nat.mul_le_mul_left 8192 he).trans (hi.trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem finite (hk : scaleOK) (hn : FitsAt d k) (F : Family)
    (hs : ∀ T z, SmallSpectrum (response k d hk F T z)) :
    residual k d F ≤ Half := by
  have hex (x : im) : (2^width (atRoot k) : ℕ) • x = 0 := by
    funext i
    rw [Pi.smul_apply,Pi.zero_apply,← show modulus (atRoot k) = 2^width (atRoot k)
      by unfold modulus; rfl,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have hh : 6 ≤ 2^(rounds d k) :=
    le_trans (by decide : 6 ≤ 2^3) (Nat.pow_le_pow_right (by decide) (by unfold rounds; omega))
  have h := compare (low k d H) (ProjectionSize.representative k d H) hex
    (response k d hk F) hh (u := g+k) hn (bound k d hk F) hs
  rw [OrientationResidual.residual,dite_eq_left hk,ProjectionCells.dependent_eq,ProjectionCells.separate_eq]
  refine h.trans_eq ?_
  rw [ProjectionSize.card,Nat.cast_pow,Nat.cast_ofNat,pow_add,← mul_assoc,← mul_pow]
  norm_num

theorem by_response (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (hs : ∀ᶠ i in atTop, ∀ (hi : atRoot i ≤ i) T z,
      SmallSpectrum (response i d hi (restored i (f i)) T z)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply (OrientationResidual.test_iff d hd hl P f hf).mpr
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix.smaller,
    room d hd,hs] with i hi hn ht
  exact ENNReal.ofReal_le_ofReal (finite i d hi hn _ (ht hi))

theorem original (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (hs : ∀ᶠ i in atTop, Local i (restored i (f i))) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply by_response d hd hl P f hf
  filter_upwards [hs] with i hx
  exact fun hi T z ↦ (good i d hi _ hx T z).2

end

end FormalProof4FHE.LWE.GSWOneCircular.PivotSpectrum
