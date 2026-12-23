import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationSpectrum

/-! # The part of a prediction explained by adaptive affine shifts -/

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

def model (x : Sample k) := save (x.2 + applyShift k (pick x) x.1)

noncomputable def massAt (f : Guess k) :=
  expectation (source k) (fun x ↦ Affine.response k f x (pick x))

noncomputable def chance (S : Candidate k) :=
  expectation (source k) fun x ↦ Pr[= x.1 | S (model k pick x)].toReal

theorem fix (b : ℕ) (S : Candidate k) (h : Decodes (Circuit.wires k) S b) :
    ∃ f : Guess k, Fits k f b ∧ chance k pick S ≤ massAt k pick f := by
  obtain ⟨I,inst,p,f,hp,ht,hf,he⟩ := h
  have hn : (Finset.univ : Finset I).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at ht
    exact zero_ne_one ht
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun l ↦ massAt k pick (f l)) hn
  refine ⟨f i,hf i,?_⟩
  have hs (x : Sample k) :
      Pr[= x.1 | S (model k pick x)].toReal = ∑ l, p l * Affine.response k (f l) x (pick x) := by
    rw [← Circuit.hit,he]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change _ = p l * (if f l (model k pick x) = x.1 then (1:ℝ) else 0)
    by_cases h : f l (model k pick x) = x.1 <;> simp [Sketch.accept,h]
  calc
    _ = ∑ l, p l * massAt k pick (f l) := by
      unfold chance massAt expectation
      simp_rw [hs,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ _ _
    _ ≤ ∑ l, p l * massAt k pick (f i) := Finset.sum_le_sum fun l hl ↦
      mul_le_mul_of_nonneg_left (hi l hl) (hp l)
    _ = _ := by rw [← Finset.sum_mul,ht,one_mul]

noncomputable def baseline :=
  expectation (source k) fun x ↦ |Span.bias (oracle k j D (model k pick x)) (Query.form x.1)|

theorem decode_bound (p : ℕ) :
    (baseline k j D pick)^2 ≤ (N:ℝ) / 2^Query.depth p k +
      (4 * 2^Query.depth p k : ℝ) * chance k pick (decoder k j D p) := by
  unfold baseline chance
  refine (Query.jensen _ _).trans ?_
  rw [← expectation_const_mul,← expectation_const (source k) ((N:ℝ) / 2^Query.depth p k),
    ← expectation_add]
  apply Span.mono_E
  intro x
  rw [sq_abs]
  exact Span.recovery_bound _ (oracle k j D (model k pick x)) (Query.form x.1)
    Query.basis x.1 (Query.form_basis x.1)

theorem baseline_secure (hl : Hard dimension) (J : ∀ n, Fin (publicSamples n))
    (B : Polynomial ℕ) (F : ∀ n, View n → Bool)
    (hf : ∀ n, Builds (Circuit.wires n) {F n} (B.eval n))
    (Z : ∀ n, Finset (Batch n)) (Q : Polynomial ℕ)
    (hz : ∀ᶠ n in Filter.atTop, (Z n).card ≤ Q.eval n)
    (T : ∀ n, Sample n → Batch n) (ht : ∀ n x, T n x ∈ Z n) :
    negligible (fun n ↦ ENNReal.ofReal (baseline n (J n) (F n) (T n))) := by
  let a := fun n ↦ baseline n (J n) (F n) (T n)
  let r := fun p n ↦ chance n (T n) (decoder n (J n) (F n) p)
  have hr (p) : negligible (fun n ↦ ENNReal.ofReal (r p n)) := by
    choose f hb hu using fun n ↦ fix n (T n) _ _ (gates n (J n) (F n) p B (hf n))
    refine negligible_of_le (fun n ↦ ENNReal.ofReal_le_ofReal (hu n)) ?_
    exact Affine.adaptive f hl (P := votePoly p (queryPoly B)) hb Z Q hz T ht
  have ha : negligible (fun n ↦ ENNReal.ofReal (a n / 2)) := by
    refine Query.decay (d := dimension) (fun _ ↦ le_rfl) _ r ?_ ?_ ?_ hr
    · exact fun _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) (by norm_num)
    · exact fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    intro p n
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact decode_bound n _ _ _ p
  simpa only [add_halves,a] using negligible_ofReal_add ha ha


def instanceAt (x : Batch k) (s : Secret k) : Sample k :=
  (s, x.1, binaryEmbed s ᵥ* x.1 + x.2)

noncomputable def reference (x : Batch k) : Table k :=
  fun s ↦ reply k j D (model k pick (instanceAt k x s))

theorem reference_le :
    |avg (fun x ↦ diagonal k j x (reference k j D pick x))| ≤ baseline k j D pick := by
  have ht : baseline k j D pick = avg (fun x ↦
      𝔼 s, |transform k (reference k j D pick x s) s|) := by
    simp only [baseline,source,Pair.instanceDraw,Span.bind_E,expectation_pure,bias_eq]
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    have he (s : Secret k) : (expectation ($ᵗ Mask k) fun A ↦
        expectation (ProbComp.sampleIID M (fresh k)) fun e ↦
          |transform k (reference k j D pick (A,e) s) s|) =
        avg (fun x ↦ |transform k (reference k j D pick x s) s|) :=
      (Conditional.expand k (fun x ↦ |transform k (reference k j D pick x s) s|)).symm
    change (𝔼 s, expectation ($ᵗ Mask k) fun A ↦
      expectation (ProbComp.sampleIID M (fresh k)) fun e ↦
        |transform k (reference k j D pick (A,e) s) s|) = _
    simp_rw [he]
    simp only [Conditional.mean,Finset.expect_sum_comm,← Finset.mul_expect]
  rw [ht]
  unfold Conditional.mean
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  have hw : 0 ≤ Conditional.weight k x := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [abs_mul,abs_of_nonneg hw]
  apply mul_le_mul_of_nonneg_left _ hw
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  rw [abs_mul]
  unfold sign Span.vote
  split <;> simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.SingleError.Spectrum
