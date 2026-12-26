import FormalProof4FHE.LWE.GSWOneCircularControlRequestsExperiment
import FormalProof4FHE.LWE.GSWOneCircularNativeFlipReference

/-! # Adaptive access to the positions of whole stored controls -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ControlRequests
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

open NativeMoment (Trees Readable reserve)
open BooleanRestriction (Short bitValue)
open Tangent.Clique.Direct

/-! ## Use the binary projection estimate separately for each template -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open OrderRank (chooseTest choose_score choose_value choose_size)
open NativePublic (run)
open Reorder (permute shuffle col)
variable (k : ℕ) {b : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "fee" => (1/2:ℝ)^k
local notation "Layer" => Fin (dimension k+1)

open NativeBias (pay correlated independentMean)
open NativeHybrid (Accurate)
open NativeProtocol (gap difference)

theorem restrict {F G : Obs → Ks → ℝ} (P : Ks → Prop) [DecidablePred P]
    (h : ∀ X s, F X s = if P s then G X s else 0)
    {m : ℕ} {δ : ℝ} (hg : Accurate k m G δ) : Accurate k m F δ := by
  intro Y
  refine le_trans ?_ (hg Y)
  apply Finset.expect_le_expect
  intro s _
  by_cases hs : P s
  · simp only [correlated,independentMean,h,ite_eq_left hs,le_refl]
  simp only [correlated,independentMean,h,ite_eq_right hs,Finset.expect_const Finset.univ_nonempty,
    sub_zero,abs_zero,abs_nonneg]

theorem covered (D : offer) (h : Reads k (reserve k) D) (a : Ks) :
    Accurate k (2*NativeMoment.order k) (pay k (prepared k D a)) fee := by
  choose F hf he using prepared_score k D h a
  apply restrict k (G := F) (fun s ↦ (compatible a s ∅).Nonempty)
  · intro X s
    rw [he]
  exact NativeMoment.accurate k (NativeMoment.valid k) F hf

noncomputable def loss (D : offer) (s : Ks) :=
  |observe k D s s - score idealView D|

theorem point (D : offer) (s : Ks) :
    loss k D s ≤ ∑ i : Layer,
      |difference k (prepared k D (Reorder.template i)) (Reorder.template i) s| := by
  obtain ⟨i,π,hπ⟩ := Reorder.orbit s
  have hh : (compatible (Reorder.template i) s ∅).Nonempty :=
    ⟨π,(mem _ _ _).mpr ⟨hπ.symm,by simp⟩⟩
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun j : Layer ↦ |difference k (prepared k D (Reorder.template j))
      (Reorder.template j) s|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  rw [difference,prepared_real k D _ _ hh,prepared_ideal k D _ _ hh]
  exact le_rfl

theorem bound (D : offer) (δ : ℝ)
    (h : ∀ a, gap k (prepared k D a) a ≤ δ) :
    NativeProtocol.realGap k D ≤ ((N:ℝ)+1)*δ := by
  have ht : NativeProtocol.realGap k D ≤ 𝔼 s, loss k D s := by
    unfold NativeProtocol.realGap
    rw [Complement.real_score,← Finset.expect_const
      (Finset.univ_nonempty (α := Ks)) (score idealView D),← Finset.expect_sub_distrib]
    simp only [loss,observe_mark]
    exact Finset.abs_expect_le _ _
  refine ht.trans ((Finset.expect_le_expect (fun s _ ↦ point k D s)).trans ?_)
  rw [Finset.expect_sum_comm]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] using!
    Finset.sum_le_sum (s := (Finset.univ : Finset Layer)) (fun i _ ↦ h (Reorder.template i))

end

/-! ## Adaptive access to the positions of whole stored controls -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)

theorem uniform (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ k, ViewObserver k) (hd : Small D P)
    (h : ∀ᶠ k in atTop, Reads k (reserve k) (D k)) :
    negligible (fun k ↦ ENNReal.ofReal (NativeProtocol.realGap k (D k))) := by
  obtain ⟨ε,he,hh⟩ := NativeHybrid.family_bound hl P
  have hm := negligible_ofReal_add he DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul hm (size+1))
  filter_upwards [h,hh] with k hk hb
  have hf (a) := hb _ (NativeMoment.valid k).2.1 (prepared k (D k) a)
    (prepared_size k _ (hd k) a) _ (covered k _ hk a) a
  refine (ENNReal.ofReal_le_ofReal (bound k _ _ hf)).trans ?_
  rw [Polynomial.eval_add,size_eq,Polynomial.eval_one,ENNReal.ofReal_mul (by positivity),
    ← Nat.cast_one (R := ℝ),← Nat.cast_add,ENNReal.ofReal_natCast]

/-- All same-key public rows and the entire unordered list of full
controls are available before naming positions adaptively. -/
theorem original (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ k, ViewObserver k) (hd : Small D P)
    (h : ∀ᶠ k in atTop, Reads k (reserve k) (D k)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  refine negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (NativeProtocol.original_gap k _))
    (negligible_ofReal_add (uniform hl P D hd h) (NativeFlip.zero_to_ideal hl P D hd))

end

end FormalProof4FHE.LWE.GSWOneCircular.ControlRequests
