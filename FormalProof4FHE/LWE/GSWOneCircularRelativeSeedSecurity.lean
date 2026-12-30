import FormalProof4FHE.LWE.GSWOneCircularRelativeSeedDeviation

/-! # Joint budget for the loss of seed space and probability of validity -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RelativeSeed
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux rounds)

open UniversalShuffle (maskError idealError chance)
open IntervalOrdinary (ordinary)

open SeedTransform (Maps Built Same Both)

open UniversalShuffle (mark integrate)

/-! ## Spending seed space on both rarity and adaptive choices -/

section

variable {A J : Type} [Fintype A] [Fintype J] {m n r w : ℕ}

theorem permuted (f : A → ℝ) (e : J → Equiv.Perm A) :
    (𝔼 x, ∑ j, (f (e j x))^2) =
        (Fintype.card J : ℝ)*(𝔼 x, (f x)^2) := by
  rw [Finset.expect_sum_comm]
  have he (j : J) : (𝔼 x, (f (e j x))^2) = 𝔼 x, (f x)^2 :=
    Fintype.expect_equiv (e j) _ _ fun _ ↦ rfl
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem weighted (z : ℕ) (f : A → ℝ) (e : J → Equiv.Perm A)
    (h : 4 * (𝔼 x, (f x)^2) ≤ (m:ℝ)^2 * (n / (2:ℝ)^r))
    (hb : z * Fintype.card J * n * 2^(2*w) ≤ 2^r) :
    (z:ℝ) * (𝔼 x, ∑ j, (f (e j x))^2) ≤ ((m:ℝ) * (1/2:ℝ)^w)^2 := by
  have hh : (z:ℝ)*Fintype.card J * n / 2^r ≤ ((1/2:ℝ)^w)^2 := by
    rw [← pow_mul,mul_comm w,one_div,inv_pow,← one_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast hb
  rw [permuted,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  have hp : 0 ≤ 𝔼 x, (f x)^2 := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have hq := (le_mul_of_one_le_left hp (by norm_num : (1:ℝ) ≤ 4)).trans h
  rw [mul_div_assoc,mul_left_comm ((m:ℝ)^2),← mul_assoc (z:ℝ)]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

end

/-! ## Relative seed estimates for maps of an ordinary sample -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Tr" => IntervalTriangle.Table k
local notation "R₀" => rounds k
local notation "fee" => (count k : ℝ) * (1/2:ℝ)^(width (FreeSet.index k))
local notation "unif" => ($ᵗ IntervalTriangle.Table k)

def Fits (z : ℕ) (Z : Tr → Tr) :=
  (∃ (J : Type) (_ : Fintype J) (e : J → Equiv.Perm As) (pick : Tr → J),
    z * Fintype.card J ≤ 2^SeedMenu.bits k ∧ ∀ X, Same k (Z X).1 (e (pick X) X.1)) ∧
  (∃ (J : Type) (_ : Fintype J) (e : J → Equiv.Perm Tr) (pick : Tr → J),
    z * Fintype.card J ≤ 2^SeedMenu.bits k ∧ ∀ X, Both k (Z X) (e (pick X) X))

theorem prices (hr : 3 ≤ R₀) {z : ℕ} {Z : Tr → Tr} (hf : Fits k z Z) :
    (z:ℝ)*paid k (Z <$> ordinary k) ≤ (fee)^2 ∧
    (z:ℝ)*uniformCost k (Z <$> unif) ≤ (fee)^2 := by
  obtain ⟨⟨J,hJ,e,u,hc,he⟩,⟨T,hT,f,q,hb,hf⟩⟩ := hf
  constructor
  · refine le_trans ?_ (weighted z _ e (UniversalShuffle.mask_mass k)
      (SeedMenu.mask_space k hr hc))
    rw [paid,expectation_map,← SeedTransform.marginal k]
    refine mul_le_mul_of_nonneg_left (integrate _ (fun X ↦ ?_)) (Nat.cast_nonneg _)
    have hs := Finset.single_le_sum
      (f := fun j ↦ (maskError k (e j X.1))^2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ (u X))
    unfold charged mark
    rw [SeedTransform.mask_price k (he X)]
    split
    · simpa only [one_mul] using hs
    rw [zero_mul]
    exact (sq_nonneg _).trans hs
  refine le_trans ?_ (weighted z _ f (UniversalShuffle.ideal_mass k)
    (SeedMenu.space k hr hb))
  rw [uniformCost,expectation_map,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun X _ ↦ ?_) (Nat.cast_nonneg _)
  rw [SeedTransform.joint_price k (hf X)]
  exact Finset.single_le_sum (f := fun j ↦ (idealError k (f j X))^2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)

end

/-! ## A comparison relative to the success probability on ordinary binary LWE -/

section

open IntervalOrdinary (Readers Efficient bias)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

theorem squared : negligible (fun i ↦ ENNReal.ofReal ((SeedMenu.charge i)^2)) := by
  have hn (i : ℕ) : 0 ≤ SeedMenu.charge i := by unfold SeedMenu.charge; positivity
  have ht := (negligible_ofReal_iff hn).mp SeedMenu.price_small 0
  simp only [pow_zero,one_mul] at ht
  refine negligible_of_eventuallyLE ?_ SeedMenu.price_small
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with i hi
  exact ENNReal.ofReal_le_ofReal (pow_le_of_le_one (hn i) hi.le (by decide))

variable (z : ℕ → ℕ) (Z : Maps)
local notation "weight" => (fun i ↦ (z i : ℝ))

def Rate := ∀ (C : Polynomial ℕ) (G : Readers), Efficient C G →
    SmallAt weight (fun i ↦ bias i (G i))

theorem polynomial (hl : OuterLWE.Secure FreeSet.index aux)
    {C : Polynomial ℕ} (hz : ∀ᶠ i in atTop, z i ≤ C.eval i) : Rate z := by
  intro P G hg
  refine negligible_of_eventuallyLE ?_ (scaled C (IntervalOrdinary.secure hl P G hg))
  filter_upwards [hz] with i hi
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (abs_nonneg _))

theorem seed (hf : ∀ᶠ i in atTop, Fits i (z i) (Z i)) :
    Accurate (SeedTransform.real Z) (SeedTransform.uniform Z) weight := by
  constructor
  · refine negligible_of_eventuallyLE ?_ squared
    filter_upwards [hf,SeedMenu.ready] with i hi he
    exact ENNReal.ofReal_le_ofReal (prices i he.1 hi).1
  refine negligible_of_eventuallyLE ?_ squared
  filter_upwards [hf,SeedMenu.ready] with i hi he
  exact ENNReal.ofReal_le_ofReal (prices i he.1 hi).2

theorem transformed (hl : Rate z) {C : Polynomial ℕ} (hb : Built Z C) :
    Close (SeedTransform.real Z) (SeedTransform.uniform Z) weight := by
  intro P G hg
  have he := hl _ _ (SeedTransform.compose Z hb P G hg)
  simpa only [SmallAt,UniversalShuffle.diff,SeedTransform.real,SeedTransform.uniform,
    IntervalOrdinary.bias,score,map_eq_bind_pure_comp,bind_assoc,Function.comp_def,
    LawfulMonad.pure_bind] using he

theorem ordinary_map (hl : OuterLWE.Secure FreeSet.index aux) (hr : Rate z)
    {C : Polynomial ℕ} (hb : Built Z C) (hf : ∀ᶠ i in atTop, Fits i (z i) (Z i))
    (hs : ∀ᶠ i in atTop, 1 ≤ (z i : ℝ) * chance i (Z i <$> ordinary i)) :
    Operational.Reusable noise ∧ Full :=
  family _ _ weight hl (hs.mono fun _ hi ↦ ⟨Nat.cast_nonneg _,hi⟩)
    (seed z Z hf) (transformed z Z hr hb)

end

end FormalProof4FHE.LWE.GSWOneCircular.RelativeSeed
