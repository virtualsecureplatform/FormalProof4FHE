import FormalProof4FHE.LWE.GSWOneCircularRowColumnCoefficient

/-! # Comparing arbitrary phase shifts through a single row and column -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowColumn
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

/-! ## From one Walsh coefficient to an interval of mask digits -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k

local notation "RingK" => ZMod (modulus k)
local notation "t" => Nat.nthRoot 16 k

local notation "Col" => Fin (count k)
local notation "W" => width k
local notation "Draw" => Bits (dimension k) → HelperEntropy.Observation k

theorem cost {d r : ℕ} (hn : 2*k ≤ N) (hc : (N+1)^d*r ≤ 2^(N-2*k)) :
    Real.sqrt (Fintype.card (BinaryAux.Image k d) * ((r:ℝ) / 2^N)) ≤ Half := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [BinaryAux.image_card,← mul_div_assoc,← ResponseSpread.arithmetic hn,mul_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem continuity (s : Ks) (f g : (Ks) → ℝ) {ε : ℝ} (h : ∀ x, |f x - g x| ≤ ε) :
    |probe s f| ≤ ε + |probe s g| := by
  have hb : |probe s f - probe s g| ≤ ε := by
    rw [← NativeDiagonal.probe_linear,NativeDiagonal.probe]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_)
    rw [abs_mul,NativeDiagonal.signs]
    split <;> simpa using h x
  have ht := abs_sub_le (probe s f) (probe s g) 0
  rw [sub_zero,sub_zero] at ht
  exact ht.trans (add_le_add hb le_rfl)

theorem one (d : ℕ) (D : offer) (c : Col) (j : ℕ) (Z : Draw) {r : ℕ}
    {ε : ℝ} (hc : SourceRank.Close k d D ε) (h : Flat k D c j Z r) (hn : 2*k ≤ N)
    (hr : (N+1)^d*r ≤ 2^(N-2*k)) :
    (𝔼 s, |layer k j (rate k D c s (Z s)) 0|) ≤ (ε + Half) + (ε + Half) := by
  apply difference
  intro y
  have ht (s : Ks) :
      |probe s (fun x ↦ branch k D c j s (Z s) x y)| ≤
      ε + |probe s (fun x ↦ compressed k d D c j s (Z s) x y)| :=
    continuity k s _ _ fun x ↦ hc s _
  refine (Finset.expect_le_expect (fun s _ ↦ ht s)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl ((model_bound k d D c j Z h y).trans (cost k hn hr))

theorem common (D : offer) (c : Col) (j : ℕ) (Z : Draw) {r : ℕ}
    (h : Flat k D c j Z r) (U : Obs) : Flat k D c j (fun s ↦ Z s + U) r := by
  intro X
  have he : panel k D c j (fun s ↦ Z s + U) X = panel k D c j Z (X+U) := by
    funext s x
    unfold panel
    dsimp only
    rw [add_comm (Z s) U,← add_assoc]
  rw [he]
  exact h _

theorem rate_shift (D : offer) (c : Col) (s : Ks) (z : Obs) (y t' : RingK) :
    rate k D c s (z + (0,Pi.single c y)) t' = rate k D c s z (y+t') := by
  simp only [rate,Pi.single_add,add_assoc,Prod.mk_add_mk,add_zero]

theorem high (D : offer) (c : Col) (j : ℕ) (s : Ks) (z : Obs) (y : RingK) :
    layer k j (rate k D c s z) y =
      layer k j (rate k D c s (z+(0,Pi.single c y))) 0 := by
  simp only [layer,avg,zero_add,rate_shift]

theorem sum_layers (D : offer) (c : Col) (Z : Draw) {b : ℕ} (hb : b ≤ W)
    {ε : ℝ} (hε : 0 ≤ ε) (y : RingK)
    (h : ∀ j ∈ Finset.Ico b W, (𝔼 s, |layer k j (rate k D c s (Z s)) y|) ≤ ε) :
    (𝔼 s, |rate k D c s (Z s) y - avg k b (rate k D c s (Z s)) y|) ≤ W * ε := by
  simp_rw [DigitSlice.telescope k _ _ hb]
  refine (Finset.expect_le_expect fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hε

noncomputable def bill (ε : ℝ) := (W:ℝ) * ((ε + Half) + (ε + Half))

theorem line_bound (d : ℕ) (D : offer) (c : Col) (Z : Draw) {b r : ℕ}
    {ε : ℝ} (hc : SourceRank.Close k d D ε) (hb : b ≤ W)
    (h : ∀ j, b ≤ j → j < W → Flat k D c j Z r) (hn : 2*k ≤ N)
    (hr : (N+1)^d*r ≤ 2^(N-2*k)) (y : RingK) :
    (𝔼 s, |rate k D c s (Z s) y - avg k b (rate k D c s (Z s)) y|) ≤ bill k ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (fun _ ↦ false) 0)
  refine sum_layers k D c Z hb (by positivity) y ?_
  intro j hj
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
  simp_rw [high k D c j _ _ y]
  exact one k d D c j _ hc (common k D c j Z (h j h₁ h₂) (0,Pi.single c y)) hn hr

theorem column (d : ℕ) (D : offer) (c : Col) (Z : Draw) {b r : ℕ}
    {ε : ℝ} (hc : SourceRank.Close k d D ε) (hb : b ≤ W)
    (h : ∀ j, b ≤ j → j < W → Flat k D c j Z r) (hn : 2*k ≤ N)
    (hr : (N+1)^d*r ≤ 2^(N-2*k)) (y : RingK) :
    (𝔼 s, |rate k D c s (Z s) (2^b*y) - rate k D c s (Z s) 0|) ≤
      bill k ε + bill k ε := by
  have hl := line_bound k d D c Z hc hb h hn hr
  refine le_trans ?_ (add_le_add (hl (2^b*y)) (hl 0))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have hp := DigitSlice.periodic k b (rate k D c s (Z s)) 0 y
  rw [zero_add] at hp
  rw [hp,abs_sub_comm (rate k D c s (Z s) 0)]
  exact abs_sub_le _ _ _

end

/-! ## Moving every other phase to a pivotal mask row -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "testLaw" => NativeHints.translated k

local notation "RingK" => ZMod (modulus k)

local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "W" => width k
local notation "Draw" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Ar" => Bits (dimension k) → Affine.Body k

def row (p : I) (f : Ar) : Draw := fun s ↦ (rowMask p (-(f s)),0)

theorem on_row (D : offer) (p : I) (s : Ks) (hs : s p = true)
    (f : Ar) (Z : Obs) (c : Col) (y : RingK) :
    rate k D c s (row k p f s + Z) y =
      score (testLaw s (Z + (0,f s + Pi.single c y))) D := by
  have he := PairBalance.preserve k D s p (Z + (0,f s + Pi.single c y)) (-(f s))
  rw [rate,← he]
  refine congrArg (fun z ↦ score (testLaw s z) D) ?_
  simp only [row,PairBalance.position,hs,ite_true]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> abel

theorem unit (D : offer) (c : Col) (j : ℕ) (Z : Draw) (X : Obs) (s x : Ks) :
    |panel k D c j Z X s x| ≤ 1 := by
  unfold panel test
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one

theorem via_rank (D : offer) (c : Col) (j : ℕ) (Z : Draw) {r : ℕ}
    (h : ∀ X, (Matrix.of (panel k D c j Z X)).rank ≤ r) :
    Flat k D c j Z r := fun X ↦
  (NativeDiagonal.energy_rank _ (unit k D c j Z X)).trans (Nat.cast_le.mpr (h X))

noncomputable def price (D : offer) (Z : Obs) (u : Ar) (s : Ks) :=
  score (testLaw s (Z + (0,u s))) D

theorem pivot (d : ℕ) (D : offer) (p : I) (c : Col) (f : Ar) (Z : Obs)
    {b r : ℕ} {ε : ℝ} (hc : SourceRank.Close k d D ε) (hb : b ≤ W)
    (h : ∀ j, b ≤ j → j < W → Flat k D c j (row k p f) r) (hn : 2*k ≤ N)
    (hr : (N+1)^d*r ≤ 2^(N-2*k)) (y : RingK)
    (u : (Ks) → RingK) (hu : ∀ s, u s ≠ 0 → s p = true ∧ u s = 2^b*y) :
    (𝔼 s, |price k D Z (fun s ↦ f s + Pi.single c (u s)) s - price k D Z f s|) ≤
      bill k ε + bill k ε := by
  refine le_trans ?_ (column k d D c (fun s ↦ row k p f s + Z) hc hb
    (fun j hj ht ↦ common k D c j _ (h j hj ht) Z) hn hr y)
  refine Finset.expect_le_expect fun s _ ↦ ?_
  by_cases hz : u s = 0
  · simpa only [price,hz,Pi.single_zero,add_zero,sub_self,abs_zero] using
      abs_nonneg (rate k D c s (row k p f s + Z) (2^b*y) - rate k D c s (row k p f s + Z) 0)
  obtain ⟨hs,hy⟩ := hu s hz
  simp only [price,hy,on_row k D p s hs,Pi.single_zero,add_zero,le_refl]

end

end FormalProof4FHE.LWE.GSWOneCircular.RowColumn
