import FormalProof4FHE.LWE.GSWOneCircularProjectionConcentrationTransfer

/-! # Concentration of conditional acceptance in the two experiments -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProjectionConcentration
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open HelperEntropy (padding)
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open NativeBias (uniform_average)
open NativeOrientation (unpacked shiftedMean)
open NativeDisclosure (showBits restored)
open NativeWindow (sample sample_size)
open OrientationBudget (rounds ratio)
open ProjectionSize (Enough)

open LeftoverHash (binarySubsetSum)
open NativeBias (correlated independentMean)
open HelperEntropy (exchange)

open NativeBias (replace coins refresh columns shortMask takeRows)
open NativeAux (abs_average)
open Amplify (swapE pure_flag)
open NativeHints (translated)
open HelperEntropy (modulus_split)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

/-! ## Changing from a planted response to a uniform response -/

section

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G
local notation "Test" => (Fin n → G) → G → Bits n → ℝ

open ProjectionCells (cell)

theorem change_order (D : G → G) (J : Test) :
    (𝔼 z, 𝔼 T, 𝔼 s, ProjectionCells.weight D z T s * J T z s) =
      𝔼 s, 𝔼 b, 𝔼 T, J T (binarySubsetSum T s + D b) s := by
  have hi : (𝔼 s, independentMean J s) = 𝔼 z, 𝔼 T, 𝔼 s, J T z s := by
    rw [OrientationResidual.independent_swap,Finset.expect_comm]
  have hc : (𝔼 s, correlated D J s) = 𝔼 s, 𝔼 b, 𝔼 T, J T (binarySubsetSum T s + D b) s :=
    Finset.expect_congr rfl fun _ _ ↦ Finset.expect_comm _ _ _
  have he := ProjectionCells.sum_cells D J
  simp only [cell,Finset.expect_sub_distrib,hi,hc] at he
  exact (sub_left_inj.mp he).symm

theorem mass_gap (D : G → G) (J : (Rows) → G → ℝ)
    (hj : ∀ T z, |J T z| ≤ 1) {δ : ℝ}
    (h : ∀ z, (𝔼 T : Rows, |(𝔼 s, ProjectionCells.weight D z T s) - 1|) ≤ δ) :
    |(𝔼 s, 𝔼 b, 𝔼 T, J T (binarySubsetSum T s + D b)) - 𝔼 z, 𝔼 T, J T z| ≤ δ := by
  rw [← change_order D (fun T z (_ : Bits n) ↦ J T z)]
  refine uniform_average _ _ fun z ↦ ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_ (h z))
  refine Finset.expect_le_expect fun T _ ↦ ?_
  rw [← Finset.expect_mul,← sub_one_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hj T z)

end

/-! ## Concentration on independent matrices and reported values -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k

local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))

local notation "Family" => Bits (dimension k) → ViewObserver k

local notation "scaleOK" => atRoot k ≤ k
local notation "Half" => (1/2:ℝ)^k

local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "H" => OrientationBudget.rounds d k
local notation "room" => 2^16 ≤ ratio d k

open NativeBias (evaluate dither errors_bound)
open ProjectionSize (simulate low)
open Mini.Remix (index_negligible)

theorem probability {X : Type} (μ : ProbComp X) (F : X → ProbComp Bool) :
    score μ F ∈ Set.Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩

theorem score_sub {X : Type} (μ ν : ProbComp X) (F : X → ProbComp Bool) :
    |score μ F - score ν F| ≤ 1 := by
  obtain ⟨ha,hb⟩ := probability μ F
  obtain ⟨hc,hd⟩ := probability ν F
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def Ordinary (a : ℕ) (δ : ℝ) :=
  ∀ F : offer, Mixture S F a →
    (𝔼 s, |score (translated k s 0) F - score uniformView F|) ≤ δ

theorem independent (hr : room) (hk : scaleOK) {a : ℕ} {ε δ : ℝ}
    (ht : Concentrated k d hk H a ε) (hu : Ordinary k a δ)
    (F : offer) (hf : Mixture S F a) :
    (𝔼 z, 𝔼 T, |score (experiment k d hk T z) F - score uniformView F|) ≤
      Half + (ε + δ) := by
  let J := fun T z ↦ |score (experiment k d hk T z) F - score uniformView F|
  have hm := mass_gap (low k d H) J
    (fun T z ↦ by rw [show |J T z| = J T z from abs_abs _]; exact score_sub _ _ _)
    (ProjectionCells.mass k d hr)
  refine sub_le_iff_le_add.mp ?_
  refine le_trans ?_ (le_trans (neg_le_abs _ ) hm)
  rw [neg_sub]
  apply sub_le_sub_left
  refine le_trans ?_ (add_le_add (Finset.expect_le Finset.univ_nonempty
    fun s _ ↦ Finset.expect_le Finset.univ_nonempty fun b _ ↦ ht s F hf b) (hu F hf))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← Finset.expect_const (ι := (im)) Finset.univ_nonempty
      |score (translated k s 0) F - score uniformView F|,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun b _ ↦ ?_
  rw [← Finset.expect_const (ι := (Tmat)) Finset.univ_nonempty
      |score (translated k s 0) F - score uniformView F|,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun T _ ↦ ?_
  rw [abs_sub_comm (score (translated k s 0) F) (score (experiment k d hk T _) F)]
  exact abs_sub_le _ _ _

noncomputable def ordinaryScore (F : Family) (s : Ks) := score (translated k s 0) (F s)
noncomputable def projectedScore (hk : scaleOK) (F : Family) (z : im) (T : Tmat) (s : Ks) :=
  score (experiment k d hk T z) (F s)

theorem planted (hk : scaleOK) {a : ℕ} {ε : ℝ}
    (ht : Concentrated k d hk H a ε) (F : Family) (hf : ∀ s, Mixture S (F s) a) :
    (𝔼 z, 𝔼 T, 𝔼 s, ProjectionCells.weight (low k d H) z T s *
      |ordinaryScore k F s - projectedScore k d hk F z T s|) ≤ ε := by
  rw [change_order _ (fun T z s ↦ |ordinaryScore k F s - projectedScore k d hk F z T s|)]
  exact Finset.expect_le Finset.univ_nonempty fun s _ ↦
    Finset.expect_le Finset.univ_nonempty fun b _ ↦ ht s _ (hf s) b

end

/-! ## Conditional scores in the compatible and independent experiments -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k

local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))

local notation "Family" => Bits (dimension k) → ViewObserver k

local notation "scaleOK" => atRoot k ≤ k
local notation "Half" => (1/2:ℝ)^k

local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "loss" => Reduction.loss (count k) (wideRadius k) (retries k) 1
local notation "H" => OrientationBudget.rounds d k
local notation "room" => 2^16 ≤ ratio d k
local notation "Poly" => Polynomial ℕ
local notation "costAdd" => NativeOrientation.charge

open NativeBias (evaluate dither errors_bound)
open ProjectionSize (simulate low)
open Mini.Remix (index_negligible)

open ProjectionCells (atValue)
open NativeOrientation (present)
local notation "Target" => Tangent.Twin.fixed (fresh k) (count k)

noncomputable def actualScore (F : Family) (s : Ks) :=
  score (Target s) (showBits k F ∘ present k s)

noncomputable def baseline (F : Family) :=
  score uniformView (showBits k F ∘ unpacked k)

theorem averaged (hk : scaleOK) (F : Family) (z : im) (T : Tmat) (s : Ks) :
    atValue k d hk F z T s = 𝔼 b, projectedScore k d hk (sample k b id F) z T s := by
  simp only [atValue,ProjectionCells.response,projectedScore,score_eq,
    ProjectionSize.payoff,NativeBias.pay]

theorem matching (hk : scaleOK) (P : Poly) {ε : ℝ}
    (ht : Concentrated k d hk H ((costAdd+P).eval k) ε)
    (F : Family) (hf : ∀ s, Mixture S (F s) (P.eval k)) (s : Ks) (u : im) :
    (𝔼 T, |actualScore k F s - atValue k d hk F (binarySubsetSum T s + low k d H u) T s|) ≤
      loss + ε := by
  let y := 𝔼 b, ordinaryScore k (sample k b id F) s
  have hh : |actualScore k F s - y| ≤ loss := NativeDisclosure.real_cases k s s F
  have hb : (𝔼 T, |y - atValue k d hk F (binarySubsetSum T s + low k d H u) T s|) ≤ ε := by
    simp only [y,averaged]
    exact average _ _ fun b ↦ ht s _ (sample_size k b id F P hf s) u
  refine le_trans (Finset.expect_le_expect fun T _ ↦ abs_sub_le _ y _) ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add hh hb

theorem prior (hr : room) (hk : scaleOK) (P : Poly) {ε δ : ℝ}
    (ht : Concentrated k d hk H ((costAdd+P).eval k) ε) (hu : Ordinary k ((costAdd+P).eval k) δ)
    (F : Family) (hf : ∀ s, Mixture S (F s) (P.eval k)) (s : Ks) :
    (𝔼 z, 𝔼 T, |atValue k d hk F z T s - baseline k F|) ≤ Half + (ε + δ) := by
  have h (b) := independent k d hr hk ht hu _ (sample_size k b id F P hf s)
  have hh : baseline k F = 𝔼 b, score uniformView (sample k b id F s) :=
    NativeDisclosure.uniform_cases k s F
  simp only [hh,averaged,projectedScore,← Finset.expect_sub_distrib]
  refine le_trans (Finset.expect_le_expect fun _ _ ↦ Finset.expect_le_expect fun _ _ ↦
    Finset.abs_expect_le _ _) ?_
  have hw := Finset.expect_le Finset.univ_nonempty fun b _ ↦ h b
  rw [Finset.expect_comm] at hw
  refine le_trans ?_ hw
  exact Finset.expect_le_expect fun _ _ ↦ (Finset.expect_comm _ _ _).le

end

end FormalProof4FHE.LWE.GSWOneCircular.ProjectionConcentration
