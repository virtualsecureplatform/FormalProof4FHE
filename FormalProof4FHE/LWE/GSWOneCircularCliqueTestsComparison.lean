import FormalProof4FHE.LWE.GSWOneCircularCliqueTestsFit

/-! # Absolute error at a fixed secret before averaging across keys -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CliqueTests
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

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RowColumn (rate change branch compressed)
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (sum_expect abs_mean)
open FreshEntropy (Source of_cap advice reserve error)
open NativeHints (Label as_message restore)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank toZero zero_bound)
open PrecisionGates (twoWidths twoWidths_fits)
open NativeShort (dist dif mem_dif)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)
open FreshSphere (order bits flip flip_eq spare)
open FreshSphere renaming radius → halfSize
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Products LinearPart product gadgetBlock signal_product at_level at_public)
open SparseClique (supports shift profile leaf changeGap few tokens)
open CliqueRange (depth)
open Interaction (Groups)

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "adv" => advantage (native k) N (publicSamples k) (fresh k)
local notation "Bags" => supports (dimension k)
local notation "H" => FreshSphere.radius k

local notation "Take" => Bits (dimension k) → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "Loss" => Bits (dimension k) → HelperEntropy.Observation k → ℝ

noncomputable def absolute (D : offer) :=
  𝔼 s, |observe k D s s - observe k D s (blank k)|

theorem dominates (D : offer) : adv D ≤ absolute k D := by
  rw [NativeHints.advantage_eq]
  exact Finset.abs_expect_le _ _

theorem pos (x y : ℝ) : (if y ≤ x then (1:ℝ) else -1) * (x-y) = |x-y| := by
  split
  next hh => rw [abs_of_nonneg (sub_nonneg.mpr hh),one_mul]
  next hh => rw [abs_of_neg (sub_neg.mpr (not_le.mp hh)),neg_one_mul]

theorem initial (D : offer) (a : Take) : total k D a 0 = absolute k D := by
  apply Finset.expect_congr rfl
  intro s _
  rw [zero,orient]
  exact pos _ _

theorem later (D : offer) (a : Take) (j : ℕ) (hj : 2*j ≤ N) :
    |total k D a j| ≤ changeGap k j D 0 a := by
  have hs : (Bags (2*j)).Nonempty := Finset.card_pos.mp
    ((Nat.choose_pos hj).trans_eq (SparseClique.size _ _).symm)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
  intro s _
  rw [abs_mul,sign_abs,one_mul,scoreAt]
  conv_lhs => arg 1; rhs; rw [← Finset.expect_const hs (observe k D s (blank k))]
  rw [← Finset.expect_sub_distrib]
  simp only [add_zero]
  exact Finset.abs_expect_le _ _

theorem bound (D : offer) (a : Take) (δ : Loss) (hr : 0 < depth k) (ha : Reads k D a δ)
    {ε : ℝ} (hb : ∀ j, H ≤ j → 8*j ≤ N → changeGap k j D 0 a ≤ ε) :
    absolute k D ≤ bill k δ + (2*depth k:ℝ) * (bill k δ + ε) := by
  rw [← initial k D a]
  refine (le_abs_self _).trans (project (total_fit k D a δ hr ha) H le_rfl ?_)
  intro j hj hn
  have hg := (Nat.mul_le_mul_left 8 hn).trans (CliqueRange.fits k)
  exact (later k D a j (by omega)).trans (hb j hj hg)

end

abbrev Plan := ∀ i, Bits (dimension i) → Finset (Fin (dimension i)) → Bits (dimension i)
abbrev Errors := ∀ i, Bits (dimension i) → HelperEntropy.Observation i → ℝ

theorem conditional (hl : Hard twoWidths) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (a : Plan) (δ : Errors)
    (he : negligible (fun i ↦ ENNReal.ofReal (bill i (δ i))))
    (ha : ∀ᶠ i in atTop, Reads i (D i) (a i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal (absolute i (D i))) := by
  obtain ⟨ε,hε,h⟩ := CliqueRange.gap hl P
  refine negligible_of_eventuallyLE ?_ (CliqueRange.tiny he hε)
  filter_upwards [h,ha,eventually_ge_atTop 2] with i hi ht hk
  exact ENNReal.ofReal_le_ofReal (bound i _ _ _ (CliqueRange.large i hk) ht
    (fun j hj hn ↦ hi _ (hD i) j hj hn _ _))

theorem secure (hl : Hard twoWidths) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (a : Plan) (δ : Errors)
    (he : negligible (fun i ↦ ENNReal.ofReal (bill i (δ i))))
    (ha : ∀ᶠ i in atTop, Reads i (D i) (a i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) := by
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (dominates i _))
    (conditional hl P D hD a δ he ha)

end FormalProof4FHE.LWE.GSWOneCircular.CliqueTests
