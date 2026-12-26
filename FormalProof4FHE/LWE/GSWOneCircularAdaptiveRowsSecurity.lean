import FormalProof4FHE.LWE.GSWOneCircularAdaptiveRowsDegree

/-! # Adaptive queries of almost half the row positions on the full fresh key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveRows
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
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open OrderRank (label level pin anchor rows)
open NativeSpan (LocalOn LocalSum Radius nearSet near_budget)
open NativeAux (combined)

/-! ## An explicit query limit approaching half the rows -/

section

theorem radius_half (t b r : ℕ) (ht : 0 < t) (hb : 0 < b) :
    Radius (2*t) b r ↔ r + (Nat.sqrt (t*b-1)+1) ≤ t := by
  have hp := Nat.mul_pos ht hb
  rw [Radius,← Nat.mul_sub,mul_pow,show 2 * (2*t) * b = 4 * (t*b) by ring]
  have he : Nat.sqrt (t*b-1) < t-r ↔ t*b-1 < (t-r)^2 := by rw [Nat.sqrt_lt,sq]
  norm_num
  omega

end

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

local notation "limit" => NativeHints.reserve k + k + 2

def margin : ℕ := Nat.sqrt ((k+1)^5 * (limit) - 1) + 1

def allowance : ℕ := (k+1)^5 - margin k

theorem radius (r : ℕ) :
    Radius N limit r ↔ r + margin k ≤ (k+1)^5 := by
  rw [dim_formula,margin]
  exact radius_half _ _ _ (by positivity) (by positivity)

theorem valid :
    ∀ᶠ i in atTop, Radius (dimension i) (NativeHints.reserve i + i + 2) (allowance i) := by
  filter_upwards [NativeSpan.radius_eventually 1] with i hi
  have he := (radius i 0).mp (hi 0 (by simp))
  rw [radius,allowance]
  omega

theorem covers (a : ℕ) : ∀ᶠ i in atTop, ∀ r,
    2*a*r + dimension i ≤ a*dimension i → r ≤ allowance i := by
  filter_upwards [NativeSpan.radius_eventually a] with i hi
  intro r hr
  have he := (radius i r).mp (hi r hr)
  unfold allowance
  omega

end

/-! ## Adaptive reads of the control masks in the original fresh-key game -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "Body" => Correction.Affine.Body k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

local notation "limit" => NativeHints.reserve k + k + 2
local notation "responses" D:arg v:arg B:arg => OrderRank.orbit k D v B

/-- For each ordering of the same full rows, only the correspondence
between positions and row names needs to be queried. -/
def Access (D : offer) (r : ℕ) (v : Body) :=
  ∀ B A, Reads r ((responses D v B) A)

noncomputable def outside (D : offer) (r : ℕ) :=
  𝔼 v : Body, if ∀ B A, Span r ((responses D v B) A) then (0:ℝ) else 1

theorem missed (D : offer) (hr : Radius N limit r) :
    OrderRank.miss k D ≤ outside k D r := by
  unfold OrderRank.miss outside
  refine Finset.expect_le_expect fun v _ ↦ ?_
  refine Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_
  split
  · split <;> norm_num
  next hs =>
    split
    next h => exact (hs (admits k s D v h hr)).elim
    exact le_rfl

end

section

theorem general (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (he : Small D P) (r : ℕ → ℕ)
    (hr : ∀ᶠ i in atTop, Radius (dimension i) (NativeHints.reserve i + i + 2) (r i))
    (h : negligible (fun i ↦ ENNReal.ofReal (outside i (D i) (r i)))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine OrderRank.original hl P D he (negligible_of_eventuallyLE ?_ h)
  filter_upwards [hr] with i hi
  exact ENNReal.ofReal_le_ofReal (missed i (D i) hi)

theorem original (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (he : Small D P) (r : ℕ → ℕ)
    (hr : ∀ᶠ i in atTop, Radius (dimension i) (NativeHints.reserve i + i + 2) (r i))
    (h : ∀ᶠ i in atTop, ∀ v, Access i (D i) (r i) v) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply OrderRank.averaged hl P D he
  filter_upwards [hr,h] with i hi ht
  exact fun v s ↦ admits i s (D i) v (fun B A ↦ expanded (ht v B A)) hi

theorem explicit (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (he : Small D P)
    (h : ∀ᶠ i in atTop, ∀ v, Access i (D i) (allowance i) v) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) :=
  original hl P D he allowance valid h

theorem fraction (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (he : Small D P) (a : ℕ)
    (h : ∀ᶠ i in atTop, ∃ r, 2*a*r + dimension i ≤ a*dimension i ∧
      ∀ v, Access i (D i) r v) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply OrderRank.averaged hl P D he
  filter_upwards [NativeSpan.radius_eventually a,h] with i hi ht
  obtain ⟨r,hr,hv⟩ := ht
  exact fun v s ↦ admits i s (D i) v (fun B A ↦ expanded (hv v B A)) (hi r hr)

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveRows
