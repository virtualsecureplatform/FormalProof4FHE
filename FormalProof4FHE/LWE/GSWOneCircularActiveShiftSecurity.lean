import FormalProof4FHE.LWE.GSWOneCircularActiveShiftComparison

/-! # Almost all shift bits after seeing the entire fresh batch -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ActiveShift
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run)
open NativeParity (accept)
open Tangent.Clique.Direct
open NativeShift (shifted shifted_gates shift_ideal)
open MaskCoins (stamp phase signal assign assign_at assign_out coins coins_at)
open StoredParity.Circuit (Circular)
open NativeMoment (Free size_free positions positions_mem vary unchanged abs_power free_card
  Covers integrate_sign image_covers reserve order valid)
open ShiftReports (vote)
open ZeroLeaves (Supported)
open MaskCoins (read draw reader correction)
open NativeWord (ones)

section

open Operational (Reusable)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)

variable {l : ℕ → ℕ}
open SharedShift (Reader Layout SmallAt)
def leave (i : ℕ) := 3*(reserve i + i)

theorem lower (i : ℕ) : 2*NativeAux.bits i + i ≤ reserve i :=
  le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(2*order i)))
    (NativeMoment.valid i).2.2.2

theorem vanishing (c : ℕ) :
    ∀ᶠ i in atTop, c * (leave i + 1) ≤ dimension i := by
  filter_upwards [NativeMoment.vanishing (c*7),eventually_ge_atTop 1] with i hi ht
  rw [mul_assoc] at hi
  have he := lower i
  unfold leave
  exact le_trans (Nat.mul_le_mul_left _ (by omega)) hi

theorem leaf_space : ∀ᶠ i in atTop, reserve i ≤ dimension i := by
  simpa only [one_mul] using NativeMoment.vanishing 1

theorem enough : SharedShift.Enough dimension dimension := by
  filter_upwards [vanishing 1] with i hi
  have hd : dimension (atRoot i) ≤ NativeAux.bits i :=
    Nat.le_mul_of_pos_left _ (by unfold width scale; positivity)
  have ht := lower i
  unfold leave at hi
  omega

theorem translated (hl : Hard dimension) (P T : Polynomial ℕ) (L : Layout l)
    (D : Reader l) (hd : SmallAt P D)
    (hr : ∀ᶠ i in atTop, Reads i (leave i) (T.eval i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal
      |SharedShift.shared i (L i) (D i) - SharedShift.baseline i (D i)|) := by
  obtain ⟨ε,hε,he⟩ := ZeroLeaves.price hl (P+T+1)
  have hh := DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add hε hε) (negligible_ofReal_add hh hh))
  filter_upwards [he,hr,leaf_space] with i hi hx hu
  simp only [Polynomial.eval_one,Polynomial.eval_add] at hi
  exact ENNReal.ofReal_le_ofReal (bound i hi.2 hu (L i) le_rfl (D i) (hd i) hx)

theorem joint (hl : Hard dimension) (P T : Polynomial ℕ)
    (D : Reader dimension) (hd : SmallAt P D)
    (hr : ∀ᶠ i in atTop, Reads i (leave i) (T.eval i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (SharedShift.gap i (SharedShift.all i) (D i))) :=
  negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (SharedShift.upper_gap i _ _))
    (negligible_ofReal_add (translated hl P T SharedShift.all D hd hr)
      (SharedShift.random_bound dimension (fun _ ↦ le_rfl) hl SharedShift.all enough P D hd))

theorem circular_iff (hl : Hard dimension) :
    Circular ↔ SharedShift.Secure SharedShift.all :=
  SharedShift.circular_iff dimension (fun _ ↦ le_rfl) hl SharedShift.all enough

theorem original (hl : Hard dimension) (P T : Polynomial ℕ) (L : Layout l)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (hr : ∀ᶠ i in atTop, Reads i (leave i) (T.eval i) (SharedShift.undo i (L i) (D i))) :
    Reusable fresh ∧ negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  have hh := translated hl (queryPoly P) T L (fun i ↦ SharedShift.undo i (L i) (D i))
    (fun i ↦ SharedShift.undo_size i P _ _ (hd i)) hr
  simp only [SharedShift.score_undo,SharedShift.baseline_undo] at hh
  exact ⟨Operational.native_correct,negligible_of_le
    (fun i ↦ ENNReal.ofReal_le_ofReal (NativeProtocol.original_gap i _))
    (negligible_ofReal_add hh (NativeFlip.zero_to_ideal hl P D hd))⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ActiveShift
