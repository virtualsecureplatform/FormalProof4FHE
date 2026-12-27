import FormalProof4FHE.LWE.GSWOneCircularQuadraticEnergyVariance

/-! # The zero shift in the original full stored-key game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QuadraticEnergy
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open DifferencePrice (total)
open QuadraticSpace (embed square cross freshAt average)
open QuadraticPair (paired balanced single_price)
open ResponseRank (translates)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "pub" => publicSamples k
local notation "Slot" => Matrix (Fin (dimension k)) (Fin (dimension k)) (ZMod (modulus k))
local notation "offer" => ViewObserver k
local notation "Adv" i:arg D:arg => advantage (native i) (dimension i) (publicSamples i) (fresh i) D
local notation "freshView" => GSWOneCircular.real (native k) N pub (fresh k)

noncomputable def reference (d : offer) := 𝔼 A, 𝔼 t, average k d A (t+t)

theorem reference_eq (d : offer) :
    reference k d = 𝔼 w, 𝔼 s, QuadraticPair.single k d s w := by
  have he (A : Mask) (s : K) :
      (𝔼 w, freshAt k d A s ((w-square k s)+(w-square k s))) =
        𝔼 w, freshAt k d A s (w+w) :=
    Fintype.expect_equiv (Equiv.subRight (square k s)) _ _ fun _ ↦ rfl
  unfold reference QuadraticPair.single QuadraticSpace.average
  simp_rw [Finset.expect_comm (s := (Finset.univ : Finset K)) (t := (Finset.univ : Finset Mask))]
  conv_rhs => rw [Finset.expect_comm]
  simp_rw [Finset.expect_comm (s := (Finset.univ : Finset (Slot))) (t := (Finset.univ : Finset K))]
  simp_rw [he]

theorem baseline (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal |reference i (d i) -
      score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) (d i)|) := by
  obtain ⟨ε,he,h⟩ := single_price hl P
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [h] with i hi
  apply ENNReal.ofReal_le_ofReal
  let c := score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) (d i)
  change |reference i (d i) - c| ≤ ε i
  rw [reference_eq,← Fintype.expect_const (ι := Matrix (Fin (dimension i)) (Fin (dimension i))
    (ZMod (modulus i))) c]
  refine uniform_average _ _ fun w ↦ ?_
  rw [← Fintype.expect_const (ι := Bits (dimension i)) c,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (hi (d i) (hd i) w)

noncomputable def origin (d : offer) := |𝔼 A, centered (average k d A) 0|

theorem origin_eq (d : offer) : origin k d = |score freshView d - reference k d| := by
  simp only [origin,centered,QuadraticSpace.zero,zero_add,Finset.expect_sub_distrib,
    ResponseEnergy.source,reference]

theorem original_iff (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (d i))) ↔
      negligible (fun i ↦ ENNReal.ofReal (origin i (d i))) := by
  rw [ResponseEnergy.original_iff hl P d hd]
  have hz := baseline hl P d hd
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h hz)
    intro i
    rw [origin_eq,ResponseEnergy.origin_eq,abs_sub_comm (reference i (d i))]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
  intro h
  refine negligible_of_le ?_ (negligible_ofReal_add h hz)
  intro i
  rw [origin_eq,ResponseEnergy.origin_eq]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)

noncomputable def activeRank (d : offer) :=
  𝔼 A, ((translates (centered (average k d A))).rank:ℝ)

theorem recovery (d : offer) : (origin k d)^2 ≤ activeRank k d * energy k d :=
  ResponseRank.mean (fun A ↦ centered (average k d A)) _ (fun _ ↦ le_rfl)

theorem active (hl : Hard dimension) (P B : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (hr : ∀ᶠ i in atTop, activeRank i (d i) ≤ ((B.eval i:ℕ):ℝ)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (d i))) := by
  apply (original_iff hl P d hd).mpr
  apply SearchFiber.decay_of_square _ (fun i ↦ abs_nonneg _)
  obtain ⟨ε,he,h⟩ := secure hl P
  refine negligible_of_eventuallyLE ?_ (scaled B he)
  filter_upwards [hr,h] with i hi ht
  refine ENNReal.ofReal_le_ofReal ((recovery i (d i)).trans (mul_le_mul hi (ht (d i) (hd i))
    ?_ (Nat.cast_nonneg _)))
  exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _

end

end FormalProof4FHE.LWE.GSWOneCircular.QuadraticEnergy
