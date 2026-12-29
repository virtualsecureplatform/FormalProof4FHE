import FormalProof4FHE.LWE.GSWOneCircularParitySystemsSecurity

/-! # Unconditional bounded-depth security at the reusable interval parameters -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalAC0
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size)
open NativeParity (Informed Pools Local Restricted Quiet Slice selectRow pool)
open IntervalCover (radiusAt)
open BooleanRestriction (Average AC0)
open IntervalDepth (law)
open OuterLWE (value)
open DigitSlice (Observers)

/-! ## Comparing arbitrary shifts at the reusable interval parameters -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "K" => (k+1)
local notation "q" => modulus k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "µ" => noise k
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "lift" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "R" => radiusAt k
local notation "t" => retries k

noncomputable def charge (ε : ℝ) := NativeParity.price R t N M W K K ε

noncomputable def gap (D : Informed k) (Z T : Move) :=
  𝔼 s, |law k µ Z s (D s) - law k µ T s (D s)|

noncomputable def idealGap (D : Informed k) (Z : Move) :=
  𝔼 s, |law k µ Z s (D s) - score fair (D s)|

def Tests (P : Pools k) (D : Informed k) (ε : ℝ) :=
  ∀ s j a, Quiet j (selectRow (P j) a) ε (lift (D s))

open NativePublic (run shift)

theorem combined (Z T : Obs) (s : Ks) (D : offer) :
    run (UniformInterval.sample q R t) s Z (shift T (lift D)) = value k µ D s (T+Z) := by
  unfold IntervalCover.noise
  simp only [OuterLWE.value,run,NativePublic.shift,add_assoc,add_comm Z T]

theorem translated (P : Pools k) (D : Informed k) {ε : ℝ} (he : 0 ≤ ε)
    (Z T : Move) (h : ∀ s j, NativeParity.offset s (Z s - T s) j ≠ 0 →
      ∀ a, Quiet j (selectRow (P j) a) ε (lift (D s))) :
    gap k D Z T ≤ charge k ε := by
  have hu := NativeParity.averaged R t (show q = 2^W by unfold modulus; rfl)
    (by unfold width scale; positivity) he P (fun s ↦ Z s - T s)
    (fun s ↦ shift (T s) (lift (D s))) (fun s j hj a ↦ (h s j hj a).shift _)
  have ha (s : Ks) : T s + (Z s - T s) = Z s := by abel
  simp only [combined,ha,add_zero] at hu
  exact hu

theorem zero (P : Pools k) (D : Informed k) {ε : ℝ} (he : 0 ≤ ε)
    (h : Restricted k P ε D) : gap k D mark 0 ≤ charge k ε := by
  apply translated k P D he
  intro s j hj
  rw [Pi.zero_apply,sub_zero] at hj
  exact h s j (NativeParity.control_of_offset k s j hj)

theorem ideal (P : Pools k) (D : Informed k) {ε : ℝ} (he : 0 ≤ ε) (h : Tests k P D ε)
    (Z : Move) : idealGap k D Z ≤ charge k ε := by
  let T (v : Y) (s : Ks) := Z s + (0,v)
  have hb (v) : gap k D Z (T v) ≤ charge k ε :=
    translated k P D he _ _ (fun s j _ ↦ h s j)
  have hm (s) : score fair (D s) = 𝔼 v : Y, law k µ (T v) s (D s) :=
    (ProjectedBatch.averaged k µ (D s) s (Z s)).symm
  refine le_trans ?_ (Finset.expect_le Finset.univ_nonempty fun v _ ↦ hb v)
  rw [idealGap]
  unfold gap
  rw [Finset.expect_comm (f := fun v s ↦ |law k µ Z s (D s) - law k µ (T v) s (D s)|)]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  conv_lhs =>
    rw [hm,← Finset.expect_const (ι := Y) Finset.univ_nonempty (law k µ Z s (D s)),
      ← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

end

/-! ## Uniform bounds for tests depending on the secret -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => (k+1)
local notation "wire" => StoredParity.Circuit.wires k
local notation "Obs" => HelperEntropy.Observation k
local notation "µ" => noise k
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)

/-- Here the mask condition includes the public columns. -/
def Every (P : Pools k) (m d : ℕ) (D : Informed k) :=
  ∀ s j a (X : Bits K → Obs), Slice j (selectRow (P j) a) X →
    Average m d (fun x ↦ Sketch.accept (D s (save (X x))))

theorem all_columns (P : Pools k) {m d : ℕ} (D : Informed k)
    (hd : ∀ s, BooleanRestriction.Observer wire m d (D s)) :
    Every k P m d D :=
  fun s _ _ _ hx ↦ (hd s).average _ (NativeParity.literal k hx)

theorem advantage_le (D : offer) :
    advantage (native k) N (publicSamples k) µ D ≤ gap k (fun _ ↦ D) mark 0 := by
  change |score (GSWOneCircular.real (native k) N (publicSamples k) µ) D -
    score (GSWOneCircular.zero (native k) N (publicSamples k) µ) D| ≤ _
  rw [IntervalDepth.real_law,IntervalDepth.zero_law,← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

end

open NativeParity (rate_negligible rate_nonneg eventual_corr)

theorem small {ε : ℕ → ℝ} (h : negligible (fun k ↦ ENNReal.ofReal (ε k))) :
    negligible (fun k ↦ ENNReal.ofReal (charge k (ε k))) := by
  have hl := IntervalFifteen.half_small
  have ht := negligible_ofReal_add (negligible_ofReal_add h h) (negligible_ofReal_add hl hl)
  have hm := scaled rowPolynomial (scaled ((Polynomial.X+1)^2) ht)
  have hh := scaled rowPolynomial (scaled (Polynomial.X+1) DiscreteGaussianTail.half_pow_negligible)
  refine negligible_of_le ?_ (negligible_ofReal_add hm hh)
  intro i
  apply ENNReal.ofReal_le_ofReal
  simp only [charge,NativeParity.price,NativeParity.bound,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one,rowPolynomial_eval,← two_mul]
  refine add_le_add le_rfl ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem local_secure (P : ∀ k, Pools k) (D : ∀ k, Informed k) (B : Polynomial ℕ) (d : ℕ)
    (hd : ∀ᶠ k in atTop, Local k (P k) (B.eval k) d (D k)) :
    negligible (fun k ↦ ENNReal.ofReal (gap k (D k) (stamp (native k) (publicSamples k)) 0)) := by
  refine negligible_of_eventuallyLE ?_ (small (rate_negligible d B))
  filter_upwards [hd,eventual_corr d] with k h he
  refine ENNReal.ofReal_le_ofReal (zero k (P k) _ (rate_nonneg d _ _) ?_)
  exact fun s j hj a X hx ↦ he _ _ (h s j hj a X hx)

theorem uniform (P : ∀ k, Pools k) (D : ∀ k, Informed k) (B : Polynomial ℕ) (d : ℕ)
    (hd : ∀ᶠ k in atTop, Every k (P k) (B.eval k) d (D k))
    (Z : ∀ k, Bits (dimension k) → HelperEntropy.Observation k) :
    negligible (fun k ↦ ENNReal.ofReal (idealGap k (D k) (Z k))) := by
  refine negligible_of_eventuallyLE ?_ (small (rate_negligible d B))
  filter_upwards [hd,eventual_corr d] with k h he
  refine ENNReal.ofReal_le_ofReal (ideal k (P k) _ (rate_nonneg d _ _) ?_ _)
  exact fun s j a X hx ↦ he _ _ (h s j a X hx)

/-! ## Unconditional circular security for stored bounded-depth observers -/

section

/-- The observer may be an arbitrary AC0 observer for each individual
secret. The formula depth and size parameter are shared within a family.
All columns are covered, even for a key-dependent translation. -/
theorem informed (D : ∀ k, Informed k) (B : Polynomial ℕ) (d : ℕ)
    (hd : ∀ᶠ k in atTop, ∀ s, BooleanRestriction.Observer (wires k) (B.eval k) d (D k s))
    (Z : ∀ k, Bits (dimension k) → HelperEntropy.Observation k) :
    negligible (fun k ↦ ENNReal.ofReal (idealGap k (D k) (Z k))) := by
  refine uniform (fun k _ ↦ pool k) D B d ?_ Z
  filter_upwards [hd] with i hi
  exact all_columns i _ _ hi

theorem both (F : Observers) (hf : AC0 F) :
    negligible (fun k ↦ ENNReal.ofReal
      (IntervalFifteen.bias k (stamp (native k) (publicSamples k)) (F k) +
        IntervalFifteen.bias k 0 (F k))) := by
  obtain ⟨d,B,h⟩ := hf
  have he := informed (fun i _ ↦ F i) B d (Eventually.of_forall fun i _ ↦ h i)
  exact negligible_ofReal_add (he (fun i ↦ stamp (native i) (publicSamples i))) (he (fun _ ↦ 0))

theorem criterion (F : Observers) (P : ∀ i, Pools i) (B : Polynomial ℕ) (d : ℕ)
    (h : ∀ᶠ i in atTop, Local i (P i) (B.eval i) d (fun _ ↦ F i)) :
    DigitSlice.Secure noise F :=
  negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (advantage_le i _))
    (local_secure P (fun i _ ↦ F i) B d h)

theorem secure (F : Observers) (hf : AC0 F) : DigitSlice.Secure noise F :=
  negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (IntervalFifteen.compare i _)) (both F hf)

theorem family : Operational.Reusable noise ∧
    ∀ F : Observers, AC0 F → DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,secure⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalAC0
