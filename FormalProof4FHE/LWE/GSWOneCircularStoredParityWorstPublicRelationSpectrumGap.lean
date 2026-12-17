import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationSpectrumAffine

/-! # Rank bounds for the change from affine to genuine controls -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.SingleError.Spectrum
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => EuclideanSpace ℝ (Secret k)

open Disclosure.Selective.Counts (nearby permute_event permute_lower slack slack_small)
open ErrorBits (parity parity_val)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

local notation "gen" => keygen (n := N) (p := pub) (native k) (fresh k)
local notation "U" => Fin N → Span.F₂

variable (j : Fin (publicSamples k)) (D : View k → Bool)

open Correction.Affine.Digits (Conditional.mean Conditional.draw)
open Correction.Affine.Digits
open Tangent.Clique.Direct.Reorder.Block (Diagonal.project)
local notation "avg" => Conditional.mean k

open IntervalCover.Circuit.Gates.Validation (votePoly Decodes)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Correction.Affine (applyShift)

variable (pick : Sample k → Batch k)

noncomputable def delta (x : Batch k) : Table k :=
  (2:ℝ)⁻¹ • (responses k j D x - reference k j D pick x)

theorem delta_eq :
    avg (fun x ↦ diagonal k j x (delta k j D pick x)) =
    (average k j D - avg (fun x ↦ diagonal k j x (reference k j D pick x))) / 2 := by
  have he (x : Batch k) : diagonal k j x (delta k j D pick x) = (2:ℝ)⁻¹ *
      (diagonal k j x (responses k j D x) - diagonal k j x (reference k j D pick x)) := by
    unfold diagonal
    rw [← Finset.expect_sub_distrib,Finset.mul_expect]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    simp only [delta,Pi.smul_apply,Pi.sub_apply,map_smul,map_sub,PiLp.smul_apply,
      PiLp.sub_apply,smul_eq_mul]
    ring
  rw [average_eq,div_eq_inv_mul]
  unfold Conditional.mean
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [he]
  ring

variable (B : Batch k → Table k)

noncomputable def discrepancy :=
  avg fun x ↦ distance k (delta k j D pick x) (B x)

theorem gap_bound (hb : ∀ x, Bounded k (B x)) :
    |average k j D| ≤ baseline k j D pick +
      2 * (Real.sqrt (cost k B * (1 / (2:ℝ)^N)) + discrepancy k j D pick B) := by
  have ht := approximation k j B (delta k j D pick) hb
  rw [delta_eq] at ht
  unfold discrepancy
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp ht,abs_le.mp (reference_le k j D pick)]

theorem bias_of_approximation (hl : Hard dimension) (J : ∀ n, Fin (publicSamples n))
    (P : Polynomial ℕ) (F : ∀ n, View n → Bool)
    (hf : ∀ n, Builds (Circuit.wires n) {F n} (P.eval n)) (h :
      ∃ (Z : ∀ n, Finset (Batch n)) (Q : Polynomial ℕ)
        (T : ∀ n, Sample n → Batch n) (G : ∀ n, Batch n → Table n),
        (∀ᶠ n in Filter.atTop, (Z n).card ≤ Q.eval n) ∧
        (∀ n x, T n x ∈ Z n) ∧ (∀ n x, Bounded n (G n x)) ∧
        (∀ᶠ n in Filter.atTop,
          cost n (G n) * (1 / (2:ℝ)^dimension n) ≤ ((1/2:ℝ)^n)^2) ∧
        negligible (fun n ↦ ENNReal.ofReal (discrepancy n (J n) (F n) (T n) (G n)))) :
    negligible (fun n ↦ ENNReal.ofReal |2 * rate n (J n) (F n) - 1|) := by
  obtain ⟨Z,Q,T,G,hz,ht,hg,hr,hd⟩ := h
  have ha := baseline_secure hl J P F hf Z Q hz T ht
  have hb := negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible hd
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add ha (negligible_ofReal_add hb hb))
    (negligible_ofReal_add slack_small slack_small))
  filter_upwards [Filter.eventually_ge_atTop 7,hr] with n hn hcost
  apply ENNReal.ofReal_le_ofReal
  refine (comparison n _ _ hn).trans (add_le_add_left ?_ _)
  refine (gap_bound n _ _ (T n) _ (hg n)).trans ?_
  rw [two_mul]
  have hs := Real.sqrt_le_iff.mpr ⟨by positivity,hcost⟩
  gcongr

theorem delta_bounded (x : Batch k) : Bounded k (delta k j D pick x) := by
  intro s u
  simp only [delta,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,responses,reference,reply,Parity.bitSign]
  split_ifs <;> norm_num

noncomputable def changeTable := delta k j D (fun _ ↦ Affine.genuine k)

theorem bias_of_rank (hl : Hard dimension) (J : ∀ n, Fin (publicSamples n))
    (P : Polynomial ℕ) (F : ∀ n, View n → Bool)
    (hf : ∀ n, Builds (Circuit.wires n) {F n} (P.eval n)) (h :
      ∀ᶠ n in Filter.atTop, cost n (changeTable n (J n) (F n)) *
        (1 / (2:ℝ)^dimension n) ≤ ((1/2:ℝ)^n)^2) :
    negligible (fun n ↦ ENNReal.ofReal |2 * rate n (J n) (F n) - 1|) := by
  apply bias_of_approximation hl J P F hf
  refine ⟨fun n ↦ {Affine.genuine n},1,fun n _ ↦ Affine.genuine n,
    fun n ↦ changeTable n (J n) (F n), ?_, by simp, fun n ↦ delta_bounded n _ _ _,
    h, ?_⟩
  · simp
  simp [discrepancy,distance,changeTable,Conditional.mean]
  exact negligible_zero

theorem system_success_iff_rank_bias (hl : Hard dimension) (J : ∀ n, Fin (publicSamples n))
    : (∃ (B : Polynomial ℕ) (G : ∀ n, PublicRelation.System.Algorithm n),
    (∀ n, PublicRelation.System.FitsAll n (G n) (B.eval n)) ∧
    ¬negligible (fun n ↦ ENNReal.ofReal (PublicRelation.System.success n (G n)))) ↔
    ∃ (P : Polynomial ℕ) (F : ∀ n, View n → Bool),
      (∀ n, Builds (Circuit.wires n) {F n} (P.eval n)) ∧
      ¬negligible (fun n ↦ ENNReal.ofReal |2 * rate n (J n) (F n) - 1|) ∧
      ∃ᶠ n in Filter.atTop, ((1/2:ℝ)^n)^2 <
        cost n (changeTable n (J n) (F n)) * (1 / (2:ℝ)^dimension n) := by
  rw [← PublicRelation.System.failure_iff_system hl,circular_iff_bit hl J]
  constructor
  · intro h
    unfold Unbiased at h
    push Not at h
    obtain ⟨P,F,hf,hb⟩ := h
    refine ⟨P,F,hf,hb,?_⟩
    by_contra hn
    apply hb
    apply bias_of_rank hl J P F hf
    simpa only [Filter.not_frequently,not_lt] using hn
  · rintro ⟨P,F,hf,hb,_⟩ h
    exact hb (h P F hf)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.SingleError.Spectrum
