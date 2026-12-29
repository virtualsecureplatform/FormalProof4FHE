import FormalProof4FHE.LWE.GSWOneCircularResponseQuantileBounds

/-! # The stored-key comparison on exceptional diagonal entries -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseQuantile
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open FreeSet (aux)

open LabeledProjection (Simulates)
open NativeParity (offset)
open NativeSketch (centered)
open NativeTag (OnMasks)

open BodyLabels (reserve)

/-! ## The genuine diagonal and the zero column -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "Y" => Affine.Body k
local notation "Ks" => Bits (dimension k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "m" => 2^reserve k

/-- Row s uses the conditional masks for s. Column t supplies only the
shift in the displayed responses. -/
noncomputable def entry (F : offer) (b : Y) (s t : Ks) :=
  cell k F b s (b+Q t) 0

noncomputable def zeroCell (F : offer) (b : Y) (s : Ks) :=
  cell k F b s b 0

theorem average (F : offer) (s : Ks) (v : Y) (hs : ∃ p, s p = true) :
    IntervalDepth.difference k µ F s v = 𝔼 b, cell k F b s (b+v) 0 := by
  rw [IntervalDepth.conditional k µ hs.choose F s hs.choose_spec v (Equiv.addRight v)]
  refine Finset.expect_congr rfl fun b _ ↦ ?_
  simp [cell,hs,offset,add_comm v b]

theorem same (F : offer) (s : Ks) :
    IntervalDepth.law k µ mark s F - IntervalDepth.law k µ 0 s F =
      𝔼 b, (entry k F b s s - zeroCell k F b s) := by
  rw [IntervalDepth.real_signal]
  change IntervalDepth.observe k µ F s (Q s) - IntervalDepth.observe k µ F s 0 = _
  by_cases hs : ∃ p, s p = true
  · rw [Finset.expect_sub_distrib]
    have hz := average k F s 0 hs
    simp only [add_zero] at hz
    change _ = (𝔼 b, cell k F b s (b+Q s) 0) - 𝔼 b, cell k F b s b 0
    rw [← average k F s _ hs,← hz]
    unfold IntervalDepth.difference
    abel
  have he : s = (fun _ ↦ false) :=
    funext fun p ↦ Bool.eq_false_iff.mpr (fun h ↦ hs ⟨p,h⟩)
  have hz : Q s = 0 := by
    rw [he]
    funext c
    unfold StoredParity.signal GSWBinaryRandomization.signal
    cases shape g N pub c <;> simp [GSWBinaryRandomization.monomialValue,binaryEmbed]
  simp only [entry,zeroCell,hz,add_zero,sub_self,Finset.expect_const Finset.univ_nonempty]

theorem game (F : offer) :
    (adv) F = |𝔼 b, 𝔼 s, (entry k F b s s - zeroCell k F b s)| := by
  change |score realView F - score (GSWOneCircular.zero g N pub µ) F| = _
  rw [IntervalDepth.real_law,IntervalDepth.zero_law,← Finset.expect_sub_distrib]
  simp_rw [same]
  rw [Finset.expect_comm]

/-- Strictly fewer than m columns support half of the diagonal magnitude. -/
def Thin (F : offer) (b : Y) (s : Ks) :=
  (Finset.univ.filter fun t ↦ |entry k F b s s| / 2 ≤ |entry k F b s t|).card < m

noncomputable def rare (F : offer) (b : Y) (s : Ks) :=
  if Thin k F b s then entry k F b s s else 0

noncomputable def gap (F : offer) := |𝔼 b, 𝔼 s, rare k F b s|

theorem supported (hr : reserve k ≤ N) (F : offer) (b : Y) :
    Supported m (fun s t ↦ |entry k F b s t|)
      (fun s ↦ |entry k F b s s - rare k F b s| / 2) := by
  intro s
  by_cases hh : Thin k F b s
  · simpa [rare,hh,abs_nonneg] using enough k hr
  simpa only [rare,ite_eq_right hh,sub_zero] using le_of_not_gt hh

end

/-! ## Discarding all diagonals with enough comparable entries -/

section
variable (k : ℕ)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "Y" => Affine.Body k
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "δ" e:arg => ((dimension k:ℝ)*IntervalFifteen.price k e)

variable (hr : BodyLabels.reserve k ≤ dimension k)
    (P : Polynomial ℕ) {ε : ℝ}
    (hc : ∀ D : ViewObserver k,
      Mixture (StoredParity.Circuit.wires k) D (Polynomial.eval k (NativeFixedBody.budget P)) →
      Simulates k D ε)
    (F : ViewObserver k) (hf : OnMasks k F (P.eval k))
include hr hc hf

theorem typical (b : Y) :
    (𝔼 s, |entry k F b s s - rare k F b s|) ≤ 4 * δ ε := by
  have ht := selected k hr P hc b F hf (fun t ↦ b+Q t) (fun _ ↦ 0) _ (supported k hr F b)
  rw [← Finset.expect_div,div_le_iff₀ (by norm_num)] at ht
  exact ht.trans (le_of_eq (by ring))

theorem blank (b : Y) :
    (𝔼 s, |zeroCell k F b s|) ≤ δ ε + δ ε := by
  refine selected k hr P hc b F hf (fun _ ↦ b) (fun _ ↦ 0) _ (fun s ↦ ?_)
  simpa only [zeroCell,le_refl,Finset.filter_true,Finset.card_univ] using enough k hr

theorem finite : |(adv) F - gap k F| ≤ 6 * δ ε := by
  rw [game,gap]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro b _
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  have hh := add_le_add (typical k hr P hc F hf b) (blank k hr P hc F hf b)
  rw [← Finset.expect_add_distrib] at hh
  refine le_trans (Finset.expect_le_expect ?_) (hh.trans (le_of_eq (by ring)))
  intro s _
  rw [sub_right_comm]
  exact abs_sub _ _

end

theorem comparison (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i)) :
    DigitSlice.Secure noise F ↔ negligible (fun i ↦ ENNReal.ofReal (gap i (F i))) := by
  obtain ⟨ε,he,hc⟩ := LabeledProjection.family hl (NativeFixedBody.budget P)
  have hn : negligible (fun i ↦ ENNReal.ofReal
      (6 * ((dimension i:ℝ)*IntervalFifteen.price i (ε i)))) := by
    simpa only [size_eq,Polynomial.eval_ofNat,Nat.cast_ofNat] using
      scaled 6 (scaled size (IntervalFifteen.price_small he))
  refine ActiveSet.negligible_iff hn ?_
  filter_upwards [BodyLabels.fits_eventually,hf] with i hi hh
  exact finite i hi P (hc i) _ hh

theorem full_iff (hl : OuterLWE.Secure FreeSet.index aux) : Full ↔
    ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
      negligible (fun i ↦ ENNReal.ofReal (gap i (F i))) := by
  have h (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :=
    comparison hl P F (Eventually.of_forall (fun i ↦ NativeTag.onMasks i _ (hf i)))
  exact ⟨fun he P F hf ↦ (h P F hf).mp (he P F hf),
    fun he P F hf ↦ (h P F hf).mpr (he P F hf)⟩

/-! ## Approximate mask tests and small exceptional classes -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "Y" => Affine.Body k
local notation "Ks" => Bits (dimension k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "m" => 2^reserve k

/-- It suffices to keep only secrets for which fewer than m nearby
centered mask tests are available at this base. -/
def Short (F : offer) (b : Y) (s : Ks) (r : ℝ) :=
  (Finset.univ.filter fun t ↦ ∀ A,
    |centered k F (b+Q s) A - centered k F (b+Q t) A| ≤ r).card < m

noncomputable def penalty (F : offer) (r : Y → Ks → ℝ) := 𝔼 b, 𝔼 s,
  if Short k F b s (r b s) then (1:ℝ) else 2*r b s

theorem change (F : offer) (b : Y) (s t : Ks) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ A, |centered k F (b+Q s) A - centered k F (b+Q t) A| ≤ r) :
    |entry k F b s s - entry k F b s t| ≤ r := by
  unfold entry cell
  split
  · rw [IntervalDepth.residue_eq,IntervalDepth.residue_eq,← SquaredBias.expectation_sub]
    rw [← expectation_const (ProbComp.sampleIID (count k) µ) r]
    unfold expectation
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
    rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    dsimp only
    rw [← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
      fun _ _ ↦ h _)
  simpa only [sub_zero,abs_zero]

theorem small (F : offer) (b : Y) (s : Ks) {r : ℝ} (hr : 0 ≤ r)
    (h : ¬ Short k F b s r) : |rare k F b s| ≤ 2*r := by
  unfold rare
  split
  · rename_i hh
    by_contra! hn
    apply h
    refine lt_of_le_of_lt (Finset.card_le_card ?_) hh
    intro t ht
    obtain ⟨ht,ht'⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨ht,?_⟩
    have hl := (abs_sub_abs_le_abs_sub (entry k F b s s) (entry k F b s t)).trans
      (change k F b s t hr ht')
    linarith only [hl,hn]
  rw [abs_zero]
  positivity

theorem smooth (F : offer) (r : Y → Ks → ℝ) (hr : ∀ b s, 0 ≤ r b s) :
    gap k F ≤ penalty k F r := by
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun b _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  split
  · unfold rare
    split
    · exact cell_unit k F b s _ _
    simp
  exact small k F b s (hr _ _) (by assumption)

end

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (r : ∀ i, Affine.Body i → Bits (dimension i) → ℝ)
    (hr : ∀ᶠ i in atTop, ∀ b s, 0 ≤ r i b s)
    (hp : negligible (fun i ↦ ENNReal.ofReal (penalty i (F i) (r i)))) :
    DigitSlice.Secure noise F := by
  refine (comparison hl P F hf).mpr (negligible_of_eventuallyLE ?_ hp)
  filter_upwards [hr] with i hi
  exact ENNReal.ofReal_le_ofReal (smooth i (F i) (r i) hi)

end FormalProof4FHE.LWE.GSWOneCircular.ResponseQuantile
