import FormalProof4FHE.LWE.GSWOneCircularNativeDiagonalEnergy

/-! # The highest response bit on a compressed LWE sample -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeDiagonal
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
open NativeSpan (mass applyRow matrix_kernel)
open NativeMeasure (adjust countAt parity applyBit law)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

/-! ## A common tape for both high-bit experiments -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "mark" => stamp (native k) (publicSamples k)

local notation "im" => HelperEntropy.Image k
local notation "Tmat" => Fin (dimension k) → HelperEntropy.Image k
local notation "loss" => NativeHints.loss k
local notation "idx" => atRoot k
local notation "M₀" => count (atRoot k)+count (atRoot k)

local notation "Room" => (k+1)^5 ≤ HelperEntropy.remaining k
open NativeBias (mean_uniform mean_law)

local notation "Coin" => Bits (dimension (atRoot k)) ×
  (Fin (M₀) → ZMod (modulus idx)) × (Fin (M₀) → ZMod (modulus idx))
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (HelperEntropy.padding k))
local notation "Seeds" => Fin M → (Coin)
local notation "coinLaw" => ProbComp.sampleIID (count k) (NativeBias.coins
  (dimension (atRoot k)) (count (atRoot k)+count (atRoot k)) (narrow (atRoot k)))
local notation "freshLaw" => ProbComp.sampleIID (count k) (fresh k)
local notation "Tape" => (Low) × (Seeds) × (Tmat) × im × (Body)
open NativeBias (shiftedView simulate dither Transfer)

def draw : ProbComp (Tape) := do
  let c ← $ᵗ Low
  let x ← coinLaw
  let U ← $ᵗ (Tmat)
  let v ← $ᵗ (im)
  let e ← freshLaw
  return (c,x,U,v,e)

def board (hk : idx ≤ k) (u : Tape) (z : im) :=
  simulate k hk u.1 u.2.1 u.2.2.1 u.2.2.2.2 (z + dither u.2.2.2.1)

def label (u : Tape) (s : Ks) := binarySubsetSum u.2.2.1 s

noncomputable def model (hk : idx ≤ k) (d : offer) (s : Ks) (b : Bool) :=
  expectation (draw k) fun u ↦ rate k d (board k hk u (label k u s)) s b

def step (s x : Ks) (b : Bool) := mark s + adjust k x (if b then !(parity x s) else parity x s)

theorem model_eq (hk : idx ≤ k) (d : offer) (s : Ks) (b : Bool) :
    model k hk d s b = 𝔼 x, score (shiftedView k hk s (step k s x b)) d := by
  rw [model]
  simp only [rate,HelperEntropy.exchange]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  simp only [draw,SquaredBias.expectation_bind_nested,expectation_pure,answer,board,label,step,
    NativeBias.score_shifted,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem model_bound (hk : idx ≤ k) (hs : Room) (d : offer) (h : Fits k d) :
    (𝔼 s, |model k hk d s false - model k hk d s true|) ≤ loss :=
  mean_law k (draw k) _ _ fun u ↦ selected k hs d h (board k hk u) (label k u)

end

/-! ## The public high-bit challenge under binary LWE -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)

local notation "lawAt" => NativeMeasure.law k (NativeMeasure.self k)
local notation "budget" => NativeHints.budget k
local notation "loss" => NativeHints.loss k
local notation "idx" => atRoot k

local notation "Room" => (k+1)^5 ≤ HelperEntropy.remaining k
local notation "topGap" => NativeHalf.gap k (NativePublic.first k)
local notation "tweak" => NativeHalf.flip k (NativePublic.first k)
open NativeBias (mean_uniform mean_law)

open NativeBias (Transfer)
open NativeHints (translated)

def branch (d : offer) (b : Bool) := if b then tweak d else d

theorem step_law (d : offer) (s x : Ks) (b : Bool) :
    score (translated k s (step k s x b)) d = lawAt s (branch k d b) := by
  let c := if b then !(parity x s) else parity x s
  have he : score (translated k s (step k s x b)) d = lawAt s (applyBit k x d c) := by
    rw [applyBit,NativeMeasure.shifted_law]
    rw [show step k s x b = adjust k x c + NativeMeasure.self k s from add_comm _ _]
    exact (NativeResize.query_fresh k d _ s).symm
  rw [he,NativeMeasure.apply_law]
  cases b <;> simp [branch,c]

theorem close (hk : idx ≤ k) (d : offer) {r : ℕ} {ε : ℝ}
    (hu : Transfer k hk r ε) (hd : Mixture S d r) (s : Ks) (b : Bool) :
    |lawAt s (branch k d b) - model k hk d s b| ≤ ε := by
  rw [model_eq]
  conv_lhs => arg 1; lhs; rw [← Finset.expect_const (ι := Ks)
    Finset.univ_nonempty (lawAt s (branch k d b))]
  refine uniform_average _ _ fun x ↦ ?_
  rw [← step_law k d s x b]
  exact hu _ _ _ hd

noncomputable def signed (hk : idx ≤ k) (d : offer) :=
  |(𝔼 s, model k hk d s false) - 𝔼 s, model k hk d s true|

theorem close_mean (hk : idx ≤ k) (d : offer) {r : ℕ} {ε : ℝ}
    (hu : Transfer k hk r ε) (hd : Mixture S d r) (b : Bool) :
    |score realView (branch k d b) - 𝔼 s, model k hk d s b| ≤ ε := by
  rw [← NativeMeasure.real_law]
  exact uniform_average _ _ fun s ↦ close k hk d hu hd s b

theorem close_gap (hk : idx ≤ k) (d : offer) {r : ℕ} {ε : ℝ}
    (hu : Transfer k hk r ε) (hd : Mixture S d r) :
    |topGap d - signed k hk d| ≤ ε + ε := by
  rw [NativeHalf.gap,signed]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans
    (add_le_add (close_mean k hk d hu hd false) (close_mean k hk d hu hd true))

theorem finite (hk : idx ≤ k) (hs : Room) (d : offer) {r : ℕ} {ε : ℝ}
    (hu : Transfer k hk r ε) (hd : Mixture S d r) (h : Fits k d) :
    topGap d ≤ loss + (ε + ε) := by
  have he : signed k hk d ≤ loss := by
    rw [signed,← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans (model_bound k hk hs d h)
  have hh := (le_abs_self _).trans (close_gap k hk d hu hd)
  linarith

theorem high_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (h : ∀ᶠ i in atTop, Fits i (d i)) :
    negligible (fun i ↦ ENNReal.ofReal (NativeHalf.gap i (NativePublic.first i) (d i))) := by
  obtain ⟨ε,he,hu⟩ := NativeBias.transfer hl P
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add NativeHints.loss_small (negligible_ofReal_add he he))
  filter_upwards [smaller,HelperEntropy.space,hu,h] with i hk hs hi hi'
  exact ENNReal.ofReal_le_ofReal (finite i hk hs _ (hi hk) (hd i) hi')

theorem rank_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∀ X, (Matrix.of (table i (d i) X)).rank ≤ NativeHints.budget i) :
    negligible (fun i ↦ ENNReal.ofReal (NativeHalf.gap i (NativePublic.first i) (d i))) := by
  refine high_secure hl P d hd ?_
  filter_upwards [h] with i hi
  exact fits_rank i _ hi

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeDiagonal
