import FormalProof4FHE.LWE.GSWOneCircularFourProbeAverages

/-! # Signed comparison through the last response column -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FourProbe
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open DigitSlice (layer avg)
open RowColumn (change)
open FreshEntropy (before)
open OuterLWE (value)
open scoped ComplexConjugate
open StoredParity.Circuit.Correction
open IntervalCover (noise)
open IntervalDepth (observe)
open NativeParity (offset offset_run)

/-! ## Paying for the initial layer under interval noise -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "Ks" => Bits (dimension k)
local notation "R" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "w" => width (FreeSet.index k)
local notation "Y" => Affine.Body k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "µ" => noise k
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))

theorem shift (F : offer) (s : Ks) (z : Obs) (v : Y) :
    value k µ F s (z+(0,v)) = observe k µ F s (offset s z + v) := by
  rw [OuterLWE.value,offset_run, show offset s (z+(0,v)) = offset s z + v by
    simp only [offset,Prod.fst_add,Prod.snd_add,add_zero]
    abel]
  rfl

theorem flood (F : offer) (s : Ks) (z : Obs) (v : Y)
    (hv : ∀ i, (LatticeCrypto.centeredRepr (v i)).natAbs ≤ 2^(W-w)) :
    |value k µ F s (z+(0,v)) - value k µ F s z| ≤ toll := by
  have he : value k µ F s z = observe k µ F s (offset s z) := by
    rw [OuterLWE.value,offset_run]
    rfl
  rw [shift,he,IntervalBits.formula,IntervalBits.formula]
  apply PlantedMasks.uniform_bound
  intro X
  unfold IntervalBits.trial
  rw [← add_assoc (binaryEmbed s ᵥ* X)]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (Affine.Lossy.flood _ _ _ _ _ hv (fun b ↦ F (storeTranscript g (n := N) (p := pub) (X,b))))

theorem bump (F : offer) (s : Ks) (z : Obs) (c : Col) (y : R) :
    |ProjectedBatch.rate k µ F c s z (y+1) - ProjectedBatch.rate k µ F c s z y| ≤ toll := by
  let v : Y := Pi.single c 1
  have hb (i : Col) : (LatticeCrypto.centeredRepr (v i)).natAbs ≤ 2^(W-w) := by
    by_cases hi : i = c
    · subst i
      rw [show v c = (↑(1:ℕ):R) by simp [v]]
      exact (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le _).trans Nat.one_le_two_pow
    rw [show v i = (↑(0:ℕ):R) by simp [v,hi]]
    exact (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le _).trans (Nat.zero_le _)
  unfold ProjectedBatch.rate
  rw [show z+(0,Pi.single c (y+1)) = z+(0,Pi.single c y)+(0,Pi.single c 1) by
    rw [Pi.single_add,add_assoc]
    simp]
  exact flood k F s _ _ hb

theorem initial (F : offer) (s : Ks) (z : Obs) (c : Col) :
    |layer k 0 (ProjectedBatch.rate k µ F c s z) 0| ≤ toll := by
  let f := ProjectedBatch.rate k µ F c s z
  have h : |avg k 1 f 1 - avg k 1 f 0| ≤ toll := by
    unfold avg
    rw [← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
    intro y _
    rw [zero_add,add_comm]
    exact bump k F s z c _
  have hu := DigitSlice.two_parts k 0 f 0
  simp only [pow_zero,zero_add] at hu
  change |avg k 1 f 0 - avg k 0 f 0| ≤ toll
  have hn : 0 ≤ toll := (abs_nonneg _).trans h
  rw [abs_le] at h ⊢
  constructor <;> linarith

end

/-! ## A signed bound for the complete translated batch -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "Col" => Fin (count k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Y" => Affine.Body k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "µ" => noise k
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))

variable {S : Type} [Fintype S] [Nonempty S] (key : S → Bits (dimension k))
    (F : S → ViewObserver k)

def Bound (δ : ℝ) :=
  ∀ c j z, Probes k µ key F c j (fun _ ↦ z) δ

noncomputable def one (δ : ℝ) := toll + ((δ+δ)+(δ+δ))

noncomputable def cost (δ : ℝ) := (count k:ℝ) * (W * one k δ)

variable {δ : ℝ} (hh : Bound k key F δ) (hd : 0 ≤ δ)

include hh hd in
theorem component (z : Obs) (c : Col) (j : ℕ) :
    |𝔼 u, layer k j (ProjectedBatch.rate k µ (F u) c (key u) z) 0| ≤ one k δ := by
  cases j with
  | zero =>
    refine (Finset.abs_expect_le _ _).trans ?_
    exact (Finset.expect_le Finset.univ_nonempty fun u _ ↦ initial k (F u) (key u) z c).trans
      (le_add_of_nonneg_right (by positivity))
  | succ j =>
    have ht : 0 ≤ toll := by unfold IntervalBits.loss Reduction.loss; positivity
    exact (digit k µ key F c j _ (hh c j z)).trans (le_add_of_nonneg_left ht)

include hh hd in
theorem column (z : Obs) (c : Col) :
    |(𝔼 u, ProjectedBatch.atStep k µ (F u) z (key u) c.val) -
      𝔼 u, ProjectedBatch.atStep k µ (F u) z (key u) (c.val+1)| ≤ W * one k δ := by
  let Z (v : Y) : Obs := z + (0,before k c.val v)
  let G (v : Y) (u : S) := ProjectedBatch.rate k µ (F u) c (key u) (Z v)
  have he (u : S) : ProjectedBatch.atStep k µ (F u) z (key u) c.val -
      ProjectedBatch.atStep k µ (F u) z (key u) (c.val+1) =
      𝔼 v, ∑ j ∈ Finset.Ico 0 W, layer k j (G v u) 0 := by
    rw [ProjectedBatch.next]
    simp_rw [← DigitSlice.telescope k (G _ u) 0 (Nat.zero_le W)]
    rw [Finset.expect_sub_distrib]
    simp only [G,Z,ProjectedBatch.atStep,ProjectedBatch.rate,Pi.single_zero,
      show (0,0) = (0:Obs) from rfl,add_zero]
  rw [← Finset.expect_sub_distrib]
  simp_rw [he]
  rw [Finset.expect_comm]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun v _ ↦ ?_)
  rw [Finset.expect_sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Nat.card_Ico,Nat.sub_zero, Finset.sum_const, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.Ico 0 W) fun j _ ↦ component k key F hh hd (Z v) c j

include hh hd in
theorem compare (z : Obs) :
    |𝔼 u, (value k µ (F u) (key u) z -
      score (GSWOneCircular.ideal g N pub) (F u))| ≤ cost k δ := by
  let A (t : ℕ) := 𝔼 u, ProjectedBatch.atStep k µ (F u) z (key u) t
  have ht (t : ℕ) (h : t ≤ count k) : |A 0 - A t| ≤ t * (W * one k δ) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (abs_sub_le _ (A t) _).trans (add_le_add (ih (Nat.le_of_succ_le h))
        (column k key F hh hd z ⟨t,h⟩))
  have he := ht (count k) le_rfl
  simp only [A,ProjectedBatch.begin_eq,ProjectedBatch.end_eq] at he
  rw [Finset.expect_sub_distrib]
  exact he

end

end FormalProof4FHE.LWE.GSWOneCircular.FourProbe
