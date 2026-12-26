import FormalProof4FHE.LWE.GSWOneCircularOrientationBudgetDimensions

/-! # The signed projection comparison for the full fresh key -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrientationResidual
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
open NativeOrientation (unpacked shiftedMean rawMean maskedGap)
open NativeDisclosure (showBits restored)
open NativeWindow (Clean Shared Wide sample sample_size)
open OrientationBudget (rounds price ratio)
open ProjectionSize (marked reference Transfer Enough)

/-! ## Comparison with the independent projected experiment -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))

local notation "Family" => Bits (dimension k) → ViewObserver k

local notation "scaleOK" => atRoot k ≤ k
local notation "Half" => (1/2:ℝ)^k

local notation "A" => OrientationBudget.price d k
local notation "H" => OrientationBudget.rounds d k
local notation "room" => 2^16 ≤ ratio d k

theorem within (hr : room) {P : (Tmat) → Ks → ℝ}
    (h : NativeSparse.Random A ((A-2)*N) P) : NativeRows.Pass H k P := by
  apply NativeSparse.random_pass (by unfold rounds; omega : 0 < H)
    (OrientationBudget.fit k d) (ProjectionSize.covers k d H) (ProjectionSize.card k d) _ h
  have hc : 2^H*(2*ProjectionSize.length d k+k) ≤ N :=
    (OrientationBudget.reserve k d hr).trans (by rw [dim_formula]; omega)
  have ha := OrientationBudget.lower k d hr
  have ht : (A-2)*N + N + N = A * N := by
    rw [← Nat.succ_mul,← Nat.succ_mul,show (A-2).succ.succ = A by omega]
  omega

theorem fixed (hk : scaleOK) (hr : room) (f : offer) :
    ProjectionSize.Accurate k d hk H (fun _ ↦ f) Half := by
  intro c x e
  apply ProjectionSize.compare k _ (ProjectionSize.representative k d H)
  intro z
  apply within k d hr
  apply NativeWindow.randomized
  let p := fun T : Tmat ↦ Pr[= true | f (save (ProjectionSize.simulate k d hk c x T e z))].toReal
  have hp (T) : |p T| ≤ 1 := by
    rw [abs_of_nonneg (by unfold p; exact ENNReal.toReal_nonneg)]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  have hu := NativeSparse.Tree.leaf (a := A) (b := (A-2)*N) p (fun _ : Ks ↦ 1)
    hp (fun _ ↦ by simp)
  convert hu using 1
  funext T s
  exact (mul_one _).symm

noncomputable def dependent (hk : scaleOK) (F : Family) :=
  𝔼 b, 𝔼 s, marked k d hk H (sample k b id F) s

noncomputable def separate (hk : scaleOK) (F : Family) :=
  𝔼 b, 𝔼 s, reference k d hk (sample k b id F s)

noncomputable def residual (F : Family) :=
  if hk : scaleOK then |dependent k d hk F - separate k d hk F| else 0

end

/-! ## The two signed averages and their error terms -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k

local notation "Half" => (1/2:ℝ)^k

local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "loss" => Reduction.loss (count k) (wideRadius k) (retries k) 1
local notation "H" => OrientationBudget.rounds d k
local notation "tax" => HelperEntropy.charge k
local notation "gapOf" => advantage (native k) N pub (fresh k)

variable (hk : atRoot k ≤ k) (hs : d (atRoot k) ≤ dimension (atRoot k))
variable (hr : 2^16 ≤ ratio d k)
variable {P : Polynomial ℕ} {ε δ : ℝ}
variable (ht : Transfer k d hk ((NativeOrientation.charge + P).eval k) ε)
variable (hu : ∀ f : ViewObserver k,
    Mixture (StoredParity.Circuit.wires k) f ((NativeOrientation.charge + P).eval k) →
    (𝔼 s, |observe k f s (blank k) -
      score (GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)) f|) ≤ δ)
variable (F : Bits (dimension k) → ViewObserver k)
variable (hf : ∀ s, Mixture (StoredParity.Circuit.wires k) (F s) (P.eval k))

include hs hr ht hf in
theorem dependent_le :
    |shiftedMean k (showBits k F) - dependent k d hk F| ≤ loss + (ε + tax) := by
  let T := fun s b ↦ score (NativeHints.translated k s 0) (sample k b id F s)
  have hh : |shiftedMean k (showBits k F) - 𝔼 s, 𝔼 b, T s b| ≤ loss :=
    uniform_average _ _ (fun s ↦ NativeDisclosure.real_cases k s s F)
  rw [Finset.expect_comm] at hh
  refine (abs_sub_le _ _ _).trans (add_le_add hh ?_)
  refine uniform_average _ _ fun b ↦ uniform_average _ _ fun s ↦ ?_
  refine (abs_sub_le _ _ _).trans (add_le_add
    (ht s 0 _ (sample_size k b id F P hf s)) ?_)
  rw [abs_sub_comm]
  exact ProjectionSize.marked_le k d hk hs H (OrientationBudget.enough k d hr)
    (sample k b id F) s

include hs hr ht hu hf in
theorem separate_le :
    |separate k d hk F - score uniformView (showBits k F ∘ unpacked k)| ≤
      ε + tax + Half + δ := by
  unfold separate
  rw [Finset.expect_comm,← Finset.expect_const (ι := Ks) Finset.univ_nonempty
    (score uniformView (showBits k F ∘ unpacked k))]
  refine uniform_average _ _ fun s ↦ ?_
  rw [NativeDisclosure.uniform_cases k s F]
  refine uniform_average _ _ fun b ↦ ?_
  have h := sample_size k b id F P hf s
  exact ProjectionSize.fixed_reference k d hk hs H (OrientationBudget.enough k d hr)
    ht _ h (fixed k d hk hr _) (hu _ h)

include hu hf in
theorem raw_le :
    |rawMean k (showBits k F) - score uniformView (showBits k F ∘ unpacked k)| ≤ loss + δ := by
  rw [NativeDisclosure.raw_eq]
  apply NativeDisclosure.mean_bound
  intro b
  have h := hu _ (sample_size k b (fun _ ↦ blank k) F P hf (blank k))
  simp only [NativeWindow.observe_zero] at h
  exact h

theorem combine_bounds {a b c y z w e f g h : ℝ}
    (ha : |a - (|b-c|)| ≤ e) (hb : |b-y| ≤ f) (hc : |c-w| ≤ g) (hz : |z-w| ≤ h) :
    |a - (|y-z|)| ≤ e + (f + (g + h)) := by
  refine (abs_sub_le _ _ _).trans (add_le_add ha ?_)
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hb ((abs_sub_le c w z).trans
    (add_le_add hc (by rw [abs_sub_comm]; exact hz))))

include hs hr ht hu hf in
theorem finite :
    |gapOf (showBits k F ∘ unpacked k) - residual k d F| ≤
      NativeFlip.retryCost k + ((loss + (ε + tax)) + ((loss + δ) + (ε + tax + Half + δ))) := by
  rw [residual,dite_eq_left hk]
  exact combine_bounds (NativeOrientation.unpacked_gap k (showBits k F))
    (dependent_le k d hk hs hr ht F hf) (raw_le k hu F hf)
    (separate_le k d hk hs hr ht hu F hf)

end

/-! ## The exact remaining projected comparison -/

section

variable (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
variable (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)

include hd hl hD in
/-- The auxiliary comparison leaves just one difference of signed averages. -/
theorem close :
    negligible (fun i ↦ ENNReal.ofReal
      |advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i) -
        residual i d (restored i (D i))|) := by
  let B := NativeFlip.cost P
  let S := NativeOrientation.charge + B
  obtain ⟨ε,he,ht⟩ := ProjectionSize.transfer d hd hl S
  obtain ⟨δ,hδ,hu⟩ := NativeSpan.uniform_labels
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension hd hl) S
  have hc := negligible_ofReal_add he HelperEntropy.charge_small
  have hr := negligible_ofReal_add (negligible_ofReal_add hc
    DiscreteGaussianTail.half_pow_negligible) hδ
  have hb := negligible_ofReal_add (negligible_ofReal_add NativePivot.unit_loss hδ) hr
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add NativeFlip.retry_small
    (negligible_ofReal_add (negligible_ofReal_add NativePivot.unit_loss hc) hb))
  filter_upwards [ht,hu,smaller,eventually_ge_atTop (2^20)] with i hi ha hk hh
  apply ENNReal.ofReal_le_ofReal
  rw [← NativeDisclosure.restored_eq i (D i)]
  exact finite i d hk (hd _) (OrientationBudget.minimum i d (hd _) (hh.trans (Nat.le_succ i)))
    (hi hk) (fun f hf ↦ ha _ hf (blank i)) _ (NativeDisclosure.restored_size i P (D i) (hD i))

include hd hl hD in
theorem test_iff :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) ↔
    negligible (fun i ↦ ENNReal.ofReal (residual i d (restored i (D i)))) := by
  have he := close d hd hl P D hD
  constructor
  · intro h
    refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_) (negligible_ofReal_add h he)
    linarith only [neg_le_abs (advantage (native i) (dimension i) (publicSamples i) (fresh i)
      (D i) - residual i d (restored i (D i)))]
  · intro h
    refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_) (negligible_ofReal_add h he)
    linarith only [le_abs_self (advantage (native i) (dimension i) (publicSamples i) (fresh i)
      (D i) - residual i d (restored i (D i)))]

include hd hl in
/-- No communication or spectral restriction on the observer. The right
side is still a security obligation for every polynomial-size observer. -/
theorem circular_iff :
    Circular ↔ ∀ (Q : Polynomial ℕ) (E : ∀ i, ViewObserver i), Small E Q →
      negligible (fun i ↦ ENNReal.ofReal (residual i d (restored i (E i)))) :=
  ⟨fun h Q E hE ↦ (test_iff d hd hl Q E hE).mp (h Q E hE),
   fun h Q E hE ↦ (test_iff d hd hl Q E hE).mpr (h Q E hE)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.OrientationResidual
