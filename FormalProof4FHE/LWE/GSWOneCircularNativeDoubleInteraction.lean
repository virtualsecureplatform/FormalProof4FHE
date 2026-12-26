import FormalProof4FHE.LWE.GSWOneCircularNativeDoubleTransfer

/-! # A product of centered factors for two subset sums -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeDouble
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

open NativePad (base depth length Sample Test Fits Efficient markBatch masked hint input encode
  slice offset test trial transform error convert given missing rate overhead)
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split)
open NativeBias (uniform_average iid_average)

/-! ## Removing each marginal from the linear hint comparison -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Kp" => Bits (length k)
local notation "Vec" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "scaleOK" => (atRoot k ≤ k)
local notation "Wide" => ((k+1)^5 ≤ HelperEntropy.remaining k)
local notation "Budget" => NativeHints.budget k
local notation "Wires" => HelperEntropy.signals k
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "unif" => ($ᵗ (HelperEntropy.Observation k))
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ

open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativePad (average offset_uniform add_gates separated separated_bound)
local notation "unifAll" => ($ᵗ (NativePad.Sample k))
local notation "toll" => NativeHints.loss k

theorem independent_table (hk : scaleOK) (s : Ks) (F : Test k) :
    independent k hk (table k F) s =
    𝔼 t, 𝔼 C, score (neutral k hk) (NativePad.offset k F t C (hint k C t s)) := by
  simp only [independent_eq,table,response,HelperEntropy.exchange,score,PartialSearch.event]

def Uniform (hk : scaleOK) (a : ℕ) (δ : ℝ) :=
  ∀ F : Check, Mixture Wires F a → |score (neutral k hk) F - score unif F| ≤ δ

theorem independent_uniform (hk : scaleOK) (hk' : 4 ≤ k) {P : Polynomial ℕ} (F : Test k)
    (hf : Fits k F (P.eval k)) {δ : ℝ} (hu : Uniform k hk ((queryPoly P).eval k) δ) :
    |(𝔼 s, independent k hk (table k F) s) - score unifAll F| ≤ δ + (1/2:ℝ)^k := by
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (separated_bound k hk' F id))
  simp_rw [independent_table]
  unfold separated
  rw [Finset.expect_comm]
  refine uniform_average _ _ fun t ↦ ?_
  rw [Finset.expect_comm]
  refine uniform_average _ _ fun C ↦ uniform_average _ _ fun s ↦ ?_
  have hh := hu (NativePad.offset k F t C (hint k C t s))
    (add_gates k P _ (hf C (hint k C t s)) (markBatch k (masked k t)))
  rw [offset_uniform] at hh
  exact hh

/-- Center in the hint coordinate at every fixing of the unmarked batch. -/
noncomputable def marginal (F : Test k) (X : Obs) :=
  𝔼 t, 𝔼 C, 𝔼 h, response k F X t C h

noncomputable def centered (F : Test k) : Scores :=
  fun X s ↦ table k F X s - marginal k F X

theorem response_bound (F : Test k) (X : Obs) (t : Kp) (C : Cmat) (h : Vec) :
    |response k F X t C h| ≤ 1 := by
  rw [response,abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one

theorem marginal_bound (F : Test k) (X : Obs) : |marginal k F X| ≤ 1 := by
  unfold marginal
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun t _ ↦
    (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun C _ ↦
      (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun h _ ↦ ?_)))
  exact response_bound k F X t C h

noncomputable def discrepancy (hk : scaleOK) (B : Scores) :=
  (𝔼 s, dependent k hk B s) - (𝔼 s, independent k hk B s)

theorem subtract (hk : scaleOK) (B A : Scores) :
    discrepancy k hk (B-A) = discrepancy k hk B - discrepancy k hk A := by
  simp only [discrepancy,independent_eq,dependent,expectation,Pi.sub_apply,mul_sub,
    Finset.sum_sub_distrib,Finset.expect_sub_distrib]
  ring

theorem no_hint (hk : scaleOK) (hs : Wide) (F : Test k) :
    |discrepancy k hk (fun X _ ↦ marginal k F X)| ≤ toll := by
  let B : Scores := fun X _ ↦ marginal k F X
  have hr : (Matrix.of B).rank ≤ Budget := by
    refine (NativeProtocol.factor_rank B (fun X (_ : Unit) ↦ marginal k F X)
      (fun _ _ ↦ 1) (fun _ _ ↦ by simp [B])).trans ?_
    rw [Fintype.card_unit]
    unfold NativeHints.budget
    exact Nat.one_le_two_pow
  unfold discrepancy
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (control k hk B (fun c x e ↦
    NativeHybrid.rank_cost k hs _ (fun T z ↦ NativeBias.simulate k hk c x T e z)
      B hr (fun X _ ↦ marginal_bound k F X)))

noncomputable def interaction (F : Test k) :=
  if hk : scaleOK then discrepancy k hk (centered k F) else 0

theorem interaction_bound (hk : scaleOK) (hk' : 4 ≤ k) (hs : Wide) {P : Polynomial ℕ}
    (F : Test k) (hf : Fits k F (P.eval k)) {δ ε : ℝ}
    (ht : Transfer k hk ((queryPoly P).eval k) ε)
    (hu : Uniform k hk ((queryPoly P).eval k) δ) :
    |(score (sample k id) F - score unifAll F) - interaction k F| ≤
      ε + (δ + (1/2:ℝ)^k) + toll := by
  rw [interaction,dite_eq_left hk,show centered k F =
    table k F - (fun X _ ↦ marginal k F X) from rfl,subtract]
  rw [sub_sub_eq_add_sub,add_sub_right_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_ (no_hint k hk hs F))
  rw [discrepancy,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (sample_model k hk F hf ht)
    (le_trans (abs_sub_comm _ _).le (independent_uniform k hk hk' F hf hu)))

end

/-! ## Equivalence with the signed interaction for the full stored key -/

section

variable (k : ℕ)

open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativePad (test_efficient rate_small)

theorem change_score (u v : ℕ → ℝ)
    (h : negligible (fun i ↦ ENNReal.ofReal |u i - v i|)) :
    negligible (fun i ↦ ENNReal.ofReal |u i|) ↔ negligible (fun i ↦ ENNReal.ofReal |v i|) := by
  constructor
  · intro hu
    refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_) (negligible_ofReal_add h hu)
    rw [abs_sub_comm]
    simpa only [sub_zero] using abs_sub_le (v i) (u i) 0
  intro hv
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_) (negligible_ofReal_add h hv)
  simpa only [sub_zero] using abs_sub_le (u i) (v i) 0

theorem raw_iff (hl : Hard dimension) (P : Polynomial ℕ) (F : ∀ i, Test i) (hf : Efficient F P) :
    negligible (fun i ↦ ENNReal.ofReal
      |score (sample i id) (F i) - score ($ᵗ (NativePad.Sample i)) (F i)|) ↔
    negligible (fun i ↦ ENNReal.ofReal |interaction i (F i)|) := by
  obtain ⟨ε,hε,ht⟩ := transfer hl (queryPoly P)
  obtain ⟨δ,hδ,hu⟩ := neutral_uniform hl (queryPoly P)
  apply change_score
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add hε (negligible_ofReal_add hδ DiscreteGaussianTail.half_pow_negligible))
    NativeHints.loss_small)
  filter_upwards [hu,smaller,eventually_ge_atTop 4,HelperEntropy.space] with i hi hk hl' hs
  exact ENNReal.ofReal_le_ofReal (interaction_bound i hk hl' hs (F i) (hf i) (ht i hk) (hi hk))

theorem stored_iff (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal
      |score (NativePad.sample i id) (test i (d i)) -
        score ($ᵗ (NativePad.Sample i)) (test i (d i))|) ↔
    negligible (fun i ↦ ENNReal.ofReal |interaction i (test i (d i))|) := by
  rw [← raw_iff hl _ _ (test_efficient P d hd)]
  apply change_score
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add rate_small rate_small)
  filter_upwards [smaller,eventually_ge_atTop 4] with i hi hk
  apply ENNReal.ofReal_le_ofReal
  rw [sub_sub_sub_cancel_right]
  exact (abs_sub_le _ _ _).trans (add_le_add (NativePad.comparison i hk (d i) id)
    ((abs_sub_comm _ _).le.trans (comparison i hi hk (d i) id)))

/-- All observers on the original stored transcript, including the
same-key public rows. The interaction is the remaining condition. -/
theorem circular_iff (hl : Hard dimension) : Circular ↔
    ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
      negligible (fun i ↦ ENNReal.ofReal |interaction i (test i (d i))|) := by
  rw [NativePad.circular_iff_uniform hl]
  constructor
  · exact fun h P d hd ↦ (stored_iff hl P d hd).mp (h P d hd)
  exact fun h P d hd ↦ (stored_iff hl P d hd).mpr (h P d hd)

end

/-! ## Two centered factors over an independent probability space -/

section

variable {G : Type} [Fintype G] [Nonempty G]

/-- The density of a point mass relative to uniform, minus one. -/
noncomputable def spike (a z : G) : ℝ :=
  (if z = a then (Fintype.card G : ℝ) else 0) - 1

theorem spike_mean (a : G) (f : G → ℝ) :
    (𝔼 z, spike a z * f z) = f a - 𝔼 z, f z := by
  simp only [spike,sub_mul,one_mul,Finset.expect_sub_distrib]
  congr 1
  rw [Fintype.expect_eq_sum_div_card]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hc : (Fintype.card G : ℝ) ≠ 0 := by positivity
  field_simp

theorem spike_zero (a : G) : (𝔼 z, spike a z) = 0 := by
  simpa only [mul_one,Finset.expect_const Finset.univ_nonempty,sub_self]
    using spike_mean a (fun _ ↦ 1)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Kp" => Bits (length k)
local notation "Vec" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "im" => HelperEntropy.Image k
local notation "Tmat" => Fin N → HelperEntropy.Image k
local notation "Lows" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "tape" => ProbComp.sampleIID (count k) (noise k)
local notation "μ" => ProbComp.sampleIID (count k)
  (NativeBias.coins (dimension (atRoot k))
    (count (atRoot k)+count (atRoot k)) (narrow (atRoot k)))
local notation "scaleOK" => (atRoot k ≤ k)
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ

open NativeBias (simulate correlated dither)
open LeftoverHash (binarySubsetSum)

theorem centered_eq (F : Test k) (X : Obs) (s : Ks) :
    centered k F X s =
      𝔼 t, 𝔼 C, 𝔼 h, spike (hint k C t s) h * response k F X t C h := by
  simp only [centered,table,marginal,spike_mean,Finset.expect_sub_distrib]

theorem discrepancy_eq (hk : scaleOK) (B : Scores) :
    discrepancy k hk B =
      𝔼 s, 𝔼 c : Lows, expectation μ fun x ↦ expectation tape fun e ↦
        𝔼 T : Tmat, 𝔼 r : im, 𝔼 z : im,
          spike (binarySubsetSum T s + dither r) z * B (simulate k hk c x T e z) s := by
  simp only [discrepancy,dependent_eq,independent,correlated,spike_mean,
    Finset.expect_const Finset.univ_nonempty,Finset.expect_sub_distrib,SquaredBias.expectation_sub]

/-- All variables in these draws are independent. Neither binary
string is passed separately to the test. The shifted hash equations
appear only in the two centered factors. -/
theorem product (hk : scaleOK) (F : Test k) :
    interaction k F =
      𝔼 s, 𝔼 c : Lows, expectation μ fun x ↦ expectation tape fun e ↦
        𝔼 T : Tmat, 𝔼 r : im, 𝔼 z : im, 𝔼 t : Kp, 𝔼 C : (Cmat), 𝔼 h : (Vec),
          spike (binarySubsetSum T s + dither r) z * spike (hint k C t s) h *
            response k F (simulate k hk c x T e z) t C h := by
  rw [interaction,dite_eq_left hk,discrepancy_eq]
  simp only [centered_eq,Finset.mul_expect,mul_assoc]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeDouble
