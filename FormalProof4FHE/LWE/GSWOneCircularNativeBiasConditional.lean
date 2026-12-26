import FormalProof4FHE.LWE.GSWOneCircularNativeBiasGates

/-! # Separating a randomized stored-key observer from the hidden projection -/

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
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

open Mini.Remix (square_bound index_negligible poly_mono)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "idx" => atRoot k
local notation "D" => dimension (atRoot k)
local notation "R" => (count (atRoot k)+count (atRoot k))
local notation "V" => ZMod (modulus (atRoot k))
local notation "Q" => ZMod (modulus k)
local notation "Tmat" => Fin N → HelperEntropy.Image k
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "Seeds" => Fin M → Bits D × (Fin R → V) × (Fin R → V)
local notation "O" => StoredParity.Circuit.View k

open IntervalCover.Circuit.Gates.Decode (queryPoly)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "coinLaw" => ProbComp.sampleIID (count k) (NativeBias.coins
  (dimension (atRoot k)) (count (atRoot k)+count (atRoot k)) (narrow (atRoot k)))
local notation "freshLaw" => ProbComp.sampleIID (count k) (fresh k)

def simulate (hk : idx ≤ k) (c : Low) (x : Seeds) (T : Tmat) (e : Fin M → Q) (z : im) :=
  lifted (takeRows k) (modulus_split k hk) c x T e z

def shiftedView (hk : idx ≤ k) (s : Ks) (w : Obs) : ProbComp O := do
  let c ← $ᵗ Low
  let x ← coinLaw
  let T ← $ᵗ (Tmat)
  let b ← $ᵗ (im)
  let e ← freshLaw
  return save (simulate k hk c x T e (binarySubsetSum T s + dither b) + w)

theorem score_shifted (hk : idx ≤ k) (s : Ks) (w : Obs) (d : offer) :
    Extrapolate.score (shiftedView k hk s w) d =
      𝔼 c, expectation (coinLaw) fun x ↦
        𝔼 T, 𝔼 b, expectation (freshLaw) fun e ↦
          Pr[= true | d (save (simulate k hk c x T e (binarySubsetSum T s + dither b) + w))].toReal := by
  simp only [Extrapolate.score,shiftedView,bind_assoc,PartialSearch.event,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem deterministic (hk : idx ≤ k) (s : Ks) (w : Obs) (f : O → Bool) :
    Extrapolate.score (shiftedView k hk s w) (fun X ↦ pure (f X)) =
      fixedPoint k hk s (NativeHints.read k f w) := by
  simp only [score_shifted,Amplify.pure_flag]
  rfl

def Transfer (hk : idx ≤ k) (a : ℕ) (ε : ℝ) :=
  ∀ (s : Ks) (w : Obs) (d : offer), Mixture S d a →
    |Extrapolate.score (translated k s w) d - Extrapolate.score (shiftedView k hk s w) d| ≤ ε

theorem transfer (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ hi, Transfer i hi (P.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := comparison hl (queryPoly P)
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro hk s w d hd
  obtain ⟨f,hf,hm⟩ := fix d hd (translated i s w) (shiftedView i hk s w)
  refine hm.trans ?_
  rw [Extrapolate.delta,read_fixed,deterministic]
  exact hi hk s _ (read_gates i P _ hf w)

/-! ## Exponential Walsh budget for the projected comparison -/

def allowance (i : ℕ) := dimension i / 10 - (NativeAux.bits i + i + 1)
noncomputable def limit (i : ℕ) : ℝ := 2^allowance i

theorem limit_one : 1 ≤ NativeBias.limit k := one_le_pow₀ (by norm_num)

theorem capacity : ∀ᶠ i in atTop, 10 * (NativeAux.bits i + allowance i + i + 1) ≤ dimension i := by
  filter_upwards [projection_space 5] with i hi
  unfold allowance NativeAux.bits
  rw [dim_formula i]
  omega

theorem fourth_rate {n a b t : ℕ} (h : 10 * (a+b+t+1) ≤ n) :
    3 * (3/4:ℝ)^n * (2^a * 2^b)^4 ≤ ((1/2:ℝ)^t)^4 := by
  have hx := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) h
  rw [pow_mul] at hx
  have hy := hx.trans (pow_le_pow_left₀ (by positivity)
    (by norm_num : (3/4:ℝ)^10 ≤ (1/2)^4) _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy
    (by norm_num : (0:ℝ) ≤ 3)) (by positivity : (0:ℝ) ≤ (2^a * 2^b)^4)).trans ?_
  rw [← pow_mul,mul_comm 4, pow_mul]
  simp only [pow_add,div_pow,one_pow,pow_one]
  field_simp
  norm_num

theorem comparison_rate (hc : 10 * (NativeAux.bits k + allowance k + k + 1) ≤ N)
    (J : (Tmat) → im → Ks → ℝ) (h : ∀ T z, normOne (J T z) ≤ NativeBias.limit k) :
    (𝔼 s, |correlated dither J s - independentMean J s|) ≤ (1/2:ℝ)^k := by
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  have hm := NativeBias.absolute_comparison dither represents J h
  rw [image_card,Nat.cast_pow,Nat.cast_ofNat] at hm
  exact hm.trans (fourth_rate hc)

/-! ## Separating the compressed body from adaptive Walsh tests -/

section

local notation "FitsLimit" => 10 * (NativeAux.bits k + allowance k + k + 1) ≤ dimension k
local notation "ScaleOK" => (atRoot k ≤ k)
local notation "Half" => (1/2:ℝ)^k

noncomputable def pay (d : Family) (X : Obs) (s : Ks) :=
  Pr[= true | d s (save X)].toReal

def Controlled (d : Family) := ∀ X, normOne (pay k d X) ≤ NativeBias.limit k

noncomputable def benchmark (hk : ScaleOK) (w : Obs) (d : offer) :=
  𝔼 c, expectation (coinLaw) fun x ↦ expectation (freshLaw) fun e ↦
    𝔼 T, 𝔼 z, Pr[= true | d (save (simulate k hk c x T e z + w))].toReal

noncomputable def payoff (hk : ScaleOK) (w : Obs) (d : Family) (c : Low)
    (x : Seeds) (e : Fin M → Q) (T : Tmat) (z : im) :=
  pay k d (simulate k hk c x T e z + w)

theorem dependent_formula (hk : ScaleOK) (s : Ks) (w : Obs) (d : Family) :
    Extrapolate.score (shiftedView k hk s w) (d s) =
    𝔼 c, expectation (coinLaw) fun x ↦ expectation (freshLaw) fun e ↦
      correlated dither (payoff k hk w d c x e) s := by
  simp only [score_shifted,correlated,exchange,payoff,pay]

theorem independent_formula (hk : ScaleOK) (s : Ks) (w : Obs) (d : Family) :
    NativeBias.benchmark k hk w (d s) =
    𝔼 c, expectation (coinLaw) fun x ↦ expectation (freshLaw) fun e ↦
      independentMean (payoff k hk w d c x e) s := rfl

theorem mean_uniform {α : Type} [Fintype α] [Nonempty α] (f h : α → Ks → ℝ)
    {a : ℝ} (he : ∀ x, (𝔼 s, |f x s - h x s|) ≤ a) :
    (𝔼 s, |(𝔼 x, f x s) - 𝔼 x, h x s|) ≤ a := by
  simp_rw [← Finset.expect_sub_distrib]
  refine (Finset.expect_le_expect fun s _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun x _ ↦ he x

theorem mean_law {α : Type} [Fintype α] (μ : ProbComp α) (f h : α → Ks → ℝ)
    {a : ℝ} (he : ∀ x, (𝔼 s, |f x s - h x s|) ≤ a) :
    (𝔼 s, |expectation μ (fun x ↦ f x s) - expectation μ (fun x ↦ h x s)|) ≤ a := by
  refine (Finset.expect_le_expect fun s _ ↦ abs_average _ _ _).trans ?_
  rw [← exchange]
  exact (Span.mono_E μ he).trans_eq (expectation_const μ a)

theorem condition (hk : ScaleOK) (hc : FitsLimit) (d : Family) (h : Controlled k d) (w : Obs) :
    (𝔼 s, |Extrapolate.score (shiftedView k hk s w) (d s) -
      NativeBias.benchmark k hk w (d s)|) ≤ Half := by
  simp_rw [dependent_formula k hk _ w d,independent_formula k hk _ w d]
  refine mean_uniform k _ _ fun c ↦ mean_law k _ _ _ fun x ↦ mean_law k _ _ _ fun e ↦ ?_
  exact comparison_rate k hc _ (fun T z ↦ h _)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeBias
