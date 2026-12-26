import FormalProof4FHE.LWE.GSWOneCircularNativeBiasAlgebra

/-! # Adaptive Walsh disclosure and the full fresh GSW advantage -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBias
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "offer" => ViewObserver k

open Mini.Remix (square_bound index_negligible poly_mono)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover.Circuit.Gates.Decode (queryPoly)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "FitsLimit" => 10 * (NativeAux.bits k + allowance k + k + 1) ≤ dimension k
local notation "ScaleOK" => (atRoot k ≤ k)
local notation "Half" => (1/2:ℝ)^k

local notation "Observers" => Finset (Fin (dimension k)) → ViewObserver k
open NativeProtocol (atMessage orbit disclosed disclosed_le Efficient undo)
open Tangent.Clique (guessAt)

theorem fixed_control (d : offer) : Controlled k (fun _ ↦ d) := by
  intro X
  unfold pay
  rw [constant_norm,abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact probOutput_le_one)).trans (limit_one k)

theorem conditional_gap (hk : ScaleOK) (hc : FitsLimit) {a : ℕ} {ε : ℝ}
    (h : Transfer k hk a ε) (d : Family) (hd : ∀ s, Mixture S (d s) a)
    (hD : Controlled k d) (t : Ks) :
    (𝔼 s, |observe k (d s) s t - NativeBias.benchmark k hk (stamp g pub t) (d s)|) ≤
      ε + Half := by
  let w := stamp g pub t
  have hu := Finset.expect_le Finset.univ_nonempty (fun s _ ↦ h s w (d s) (hd s))
  refine le_trans ?_ (add_le_add hu (condition k hk hc d hD w))
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [as_message]
  exact abs_sub_le _ _ _

theorem fixed_gap (hk : ScaleOK) (hc : FitsLimit) {a : ℕ} {ε δ : ℝ}
    (h : Transfer k hk a ε) (d : offer) (hd : Mixture S d a) (t : Ks)
    (hu : (𝔼 s, |observe k d s t - Extrapolate.score uniformView d|) ≤ δ) :
    |NativeBias.benchmark k hk (stamp g pub t) d - Extrapolate.score uniformView d| ≤
      ε + Half + δ := by
  have hh := conditional_gap k hk hc h (fun _ ↦ d) (fun _ ↦ hd) (fixed_control k d) t
  refine le_trans ?_ (add_le_add hh hu)
  rw [← Finset.expect_add_distrib,← Finset.expect_const (s := Finset.univ (α := Ks))
    Finset.univ_nonempty |NativeBias.benchmark k hk (stamp g pub t) d - Extrapolate.score uniformView d|]
  apply Finset.expect_le_expect
  intro s _
  rw [abs_sub_comm (observe k d s t)]
  exact abs_sub_le _ _ _

theorem family_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ d : Bits (dimension i) → ViewObserver i,
        (∀ s, Mixture (StoredParity.Circuit.wires i) (d s) (P.eval i)) →
        Controlled i d → ∀ t, NativeProtocol.gap i d t ≤ ε i := by
  obtain ⟨ε,he,h⟩ := NativeBias.transfer hl P
  obtain ⟨δ,hδ,hu⟩ := NativeSpan.uniform_labels hl P
  have hn := negligible_ofReal_add he DiscreteGaussianTail.half_pow_negligible
  refine ⟨_,negligible_ofReal_add hn (negligible_ofReal_add hn hδ),?_⟩
  filter_upwards [h,hu,smaller,NativeBias.capacity] with i hi ha hk hc
  intro d hd hf t
  have hb := Finset.expect_le Finset.univ_nonempty fun s _ ↦
    fixed_gap i hk hc (hi hk) (d s) (hd s) t (ha _ (hd s) t)
  refine le_trans ?_ (add_le_add (conditional_gap i hk hc (hi hk) d hd hf t) hb)
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ ↦ abs_sub_le _ _ _

/-! ## Adaptive Walsh disclosure and an observer criterion for the original fresh GSW game -/

def pattern {n : ℕ} (s : Bits n) : Finset (Fin n) := Finset.univ.filter fun i ↦ s i

noncomputable def orbitBits (E : Observers) (X : Obs) (s : Ks) := orbit k E X (pattern s)

def Spectral (E : Observers) := ∀ X, normOne (orbitBits k E X) ≤ NativeBias.limit k

theorem translate_controlled (E : Observers) (h : Spectral k E) (t : Ks) :
    Controlled k (atMessage k E t) := by
  intro X
  have he : pay k (atMessage k E t) X = fun s ↦ orbitBits k E X (Parity.combine t s) := by
    funext s
    rw [pay,atMessage,NativeProtocol.guess_swap]
    rfl
  rw [he,shift_norm]
  exact h X

theorem disclosure_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ E : Finset (Fin (dimension i)) → ViewObserver i,
        Efficient i E (P.eval i) → Spectral i E → disclosed i E ≤ ε i := by
  obtain ⟨δ,hδ,hu⟩ := family_bound hl P
  refine ⟨_,negligible_ofReal_add NativeFlip.retry_small hδ,?_⟩
  filter_upwards [hu] with i hi
  intro E he h
  exact (disclosed_le i E).trans (add_le_add le_rfl (Finset.expect_le Finset.univ_nonempty
    fun t _ ↦ hi (atMessage i E t) (fun _ ↦ he _) (translate_controlled i E h t) t))

theorem disclosure_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (E : ∀ i, Finset (Fin (dimension i)) → ViewObserver i)
    (he : ∀ i, Efficient i (E i) (P.eval i)) (h : ∀ᶠ i in atTop, Spectral i (E i)) :
    negligible (fun i ↦ ENNReal.ofReal (disclosed i (E i))) := by
  obtain ⟨δ,hδ,hu⟩ := NativeBias.disclosure_bound hl P
  refine negligible_of_eventuallyLE ?_ hδ
  filter_upwards [hu,h] with i hi ha
  exact ENNReal.ofReal_le_ofReal (hi _ (he i) ha)

theorem original_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, Spectral i (undo i (d i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  have he := disclosure_secure hl (NativeFlip.cost P) (fun i ↦ undo i (d i))
    (fun i T ↦ NativeFlip.public_gates i P _ (hd i) T) h
  simp_rw [NativeProtocol.undo_gap] at he
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (NativeProtocol.original_gap i (d i)))
    (negligible_ofReal_add he (NativeFlip.zero_to_ideal hl P d hd))

end FormalProof4FHE.LWE.GSWOneCircular.NativeBias
