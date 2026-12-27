import FormalProof4FHE.LWE.GSWOneCircularVisibleBodiesConditions

/-! # Fresh security with free responses and a bound on answers about the masks -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VisibleBodies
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
open TFHE.NoiseBounds
open SpareEvents (centeredAt)
open NativeSpread (finite_swap)
open NativePublic (run)
open NativeHints (record)
open InsideKey (assemble)
open MaskExchange (swap)
open FreshFactors (draw)
open Mini.Remix (atRoot smaller)
open PrecisionGates (twoWidths twoWidths_fits)

open FreshFactors (Same)
open GroupDialogs (Tree Local Count)
open GroupReaders (Reads)
open MaskSections (display)
open IntervalCover.Circuit.Gates.Decode (unpack)
open NativeAux (combined)
open IntervalBits (band)
open InsideRows (score_eq)

/-! ## Exact cost with all responses and the rest of the stored key visible -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Y" => Affine.Body k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "mid" => NativePublic.run (fresh k)
local notation "phaseOf" => Bits (dimension k) → Affine.Body k
local notation "offer" => ViewObserver k
local notation "test" => liftObserver (native k) (dimension k) (publicSamples k)

local notation "Rows" => Finset (Fin (dimension k))
local notation "out" T:arg => NativeHints.Label k T

variable {L : Type} [Fintype L]
variable {m d : ℕ} {B : ℝ}

local notation "diff" s:arg v:arg z:arg F:arg =>
  |NativePublic.run (fresh k) s (0,v) F - NativePublic.run (fresh k) s (0,z) F|

local notation "sel" => Affine.Digits.Splice.select k
local notation "allCols" => fun _ : Fin (count k) ↦ true
local notation "storeY" => StoredParity.Circuit.View k
local notation "yielded" => IntervalCover.Circuit.Gates.Decode.unpack (native k) (publicSamples k)
variable {b : ℕ}

local notation "inner" => InternalCounts.active k
local notation "loan" r:arg => ((dimension k:ℝ)+1)^r
local notation "err" => MaskSections.error k

theorem direct (hk : 1 ≤ k) (T : Rows) {D : offer}
    (ha : Access k T (allCols) (test D) m d b) :
    advantage (native k) N (publicSamples k) (fresh k) D ≤ err T.card m d ((2:ℝ)^b) 1 := by
  have hh (V Z : phaseOf) :
      (𝔼 s, diff s (V s) (Z s) (test D)) ≤ err T.card m d ((2:ℝ)^b) 1 := by
    simpa only [Fintype.card_unit,Nat.cast_one] using
      MaskSections.finite k hk (by positivity) T (fun _ ↦ ()) (fun _ ↦ test D)
        (fun _ ↦ all_columns k ha) V Z
  refine (NativeHints.actual_le k D).trans ?_
  have he (s : Ks) (v : Y) : NativeHints.observeBody k D s v = mid s (0,v) (test D) :=
    InsideRows.score_eq k s v D
  simp only [NativeHints.actualGap,NativeHints.observe_body,he]
  apply hh

theorem splice (T : Rows) {D : offer} (ha : Access k T (inner T) (test D) m d b)
    (y : storeY) :
    MaskSections.Access k T (test (combined k (inner T) D y)) m d ((2:ℝ)^b) := by
  have he : test (combined k (inner T) D y) = (fun X ↦ test D (sel (inner T) X (yielded y))) := by
    funext X
    simp only [liftObserver,NativeAux.combined,NativeAux.combine,unpack,readView_storeTranscript]
  rw [he]
  exact transform k T _ ha _

theorem internal (hk : 1 ≤ k) (r : ℕ) (T : Rows) {D : offer}
    (ha : Access k T (inner T) (test D) m d b) :
    InternalCounts.closeAt k T r D (err T.card m d ((2:ℝ)^b) (loan r)) := by
  intro C V
  let F : out T × BinaryAux.Image k r → Raw :=
    fun l ↦ test (combined k (inner T) D (V l.1 l.2))
  have ht := MaskSections.finite k hk (by positivity) T (BinaryAux.code C) F
    (fun l ↦ splice k T ha (V l.1 l.2)) (NativeHints.upperPart k T) (fun _ ↦ 0)
  have he : (Fintype.card (BinaryAux.Image k r) : ℝ) = loan r := by
    simp [BinaryAux.Image]
  rw [he] at ht
  simp only [InsideRows.score_eq]
  exact ht

end

/-! ## Answer limits for grouped mask entries with the responses given -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreshEntropy (reserve)

section

variable (k : ℕ)
local notation "N" => dimension k

local notation "Rows" => Finset (Fin (dimension k))

variable {L : Type} [Fintype L]
local notation "price" m:arg d:arg B:arg => 2 * ((m:ℝ)^2 * (B * (8 * ((2:ℝ)^scale k)^d)))
variable {m d : ℕ} {B : ℝ}

variable {b : ℕ}

local notation "loan" r:arg => ((dimension k:ℝ)+1)^r
local notation "extra" r:arg => Nat.clog 2 (dimension k+1) * r
local notation "err" => MaskSections.error k
local notation "scaleProb" => (1/2:ℝ)^k

def limit (d b r : ℕ) := extra r + b + scale k * d + 4*k + 5

def Fits (t m d b r : ℕ) :=
  m ≤ 2^k ∧ limit k d b r ≤ t

noncomputable def bound := scaleProb + (N:ℝ) * (2 * scaleProb)

theorem cap {T : Rows} {r : ℕ} (hf : Fits k T.card m d b r) :
    err T.card m d ((2:ℝ)^b) (loan r) ≤ bound k := by
  obtain ⟨hm,ht⟩ := hf
  unfold limit at ht
  have hr : ColumnProducts.Fits k m (T.card-1) d (extra r + b) := ⟨hm,by omega⟩
  have ha := mul_le_mul_of_nonneg_right (InsideBudget.info k r)
    (by positivity : (0:ℝ) ≤ price m d ((2:ℝ)^b))
  have he : (2:ℝ)^(extra r) * (price m d ((2:ℝ)^b)) = price m d ((2:ℝ)^(extra r + b)) := by
    rw [pow_add]
    ring
  rw [he] at ha
  have hh : T.card ≤ N := by simpa using Finset.card_le_univ T
  refine add_le_add (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show k ≤ T.card by omega))
    (mul_le_mul (by exact_mod_cast hh) (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity) (by positivity))
  exact (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ha (by positivity))).trans
    (ColumnProducts.room k hr)

theorem decay : negligible (fun i ↦ ENNReal.ofReal (bound i)) := by
  have hn := DiscreteGaussianTail.half_pow_negligible
  simpa only [bound,two_mul,size_eq] using
    negligible_ofReal_add hn (scaled size (negligible_ofReal_add hn hn))

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

local notation "Sets" i:arg => Finset (Fin (dimension i))

local notation "runTest" i:arg D:arg => liftObserver (native i) (dimension i) (publicSamples i) D

/-- All columns are included, with the mask rows outside T and the full response visible. -/
theorem statistical (D : ∀ i, ViewObserver i)
    (ha : ∀ᶠ i in atTop, ∃ (T : Sets i) (m d b : ℕ), Fits i T.card m d b 0 ∧
      Access i T (fun _ ↦ true) (runTest i (D i)) m d b) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine negligible_of_eventuallyLE ?_ decay
  filter_upwards [eventually_ge_atTop 1,ha] with i hi hh
  obtain ⟨T,m,d,b,hf,ht⟩ := hh
  have h := cap i hf
  rw [pow_zero] at h
  exact ENNReal.ofReal_le_ofReal ((direct i hi T ht).trans h)

/-- Under binary LWE, only the mask rectangle for internal high products is restricted. -/
theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (ha : ∀ᶠ i in atTop, ∃ (T : Sets i) (m d b : ℕ), Fits i T.card m d b (dims (atRoot i)) ∧
      Access i T (InternalCounts.active i T) (runTest i (D i)) m d b) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply InternalCounts.security dims hd hl P D hD bound decay
  filter_upwards [eventually_ge_atTop 1,ha] with i hi hh
  obtain ⟨T,m,d,b,hf,ht⟩ := hh
  refine ⟨T,?_,fun C V ↦ (internal i hi _ T ht C V).trans (cap i hf)⟩
  have h := hf.2
  unfold reserve
  unfold limit at h
  omega

end

end

end FormalProof4FHE.LWE.GSWOneCircular.VisibleBodies
