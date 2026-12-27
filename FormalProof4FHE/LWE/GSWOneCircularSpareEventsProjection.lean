import FormalProof4FHE.LWE.GSWOneCircularSpareEventsConditional

/-! # Paying for the possible projected keys only on the remaining error -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SpareEvents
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

open NativeMeasure (Marks Hides self apply_law apply_budget)
open Sketch (accept)
open SquaredBias (expectation_sub)
open NativeOrbit (actual jointly jointly_size agree as_expectation law_eq rotations)
open NativeConditional (gap difference)

open SelectedOrbit (second rotate)
open NativeOrbit (Views key)
open NativePublic (bump)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover.Circuit.Gates.Decode (complement)
open NativeConditional (Secure)

open GSWBinaryRandomization (transformTranscript)
open SparseFlip (randomize)
open ShortOrbit (read invert pair delta change)
open StoredParity.Circuit.Correction.Worst (loss)

open NativePublic (rowMask run pass miss offset)
open NativeShift (shifted)
open NativeMeasure (centered)

open ErasedRows (Off adv)
open IntervalBits (Covered Idle Active digit unitAt)
open NativeHints (penalty)
open FormalProof4FHE.BlockBinary

open Sketch.Rectangle (mix partialScore rawResponse)
open NativeParity (offset_run)

open UniformCover (Free)
open Internal.Shuffle (small_card)
open FreeColumns (Flat fee)

open SpareColumns (Limited Plan Valid Missed Good price miss pieces report risk)
open NativeAux (bits)
open NativeHints (restore)
open LeftoverHash (leftover_hash_lemma)

open FreeColumns (retained)
open SpareColumns (pay piece keep disjoint cover flat paid)
open ProjectedEvents (bill)

/-! ## Bounding only the excess over the cost of a missed position -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k

local notation "Obs" => HelperEntropy.Observation k

local notation "Y" => Affine.Body k
local notation "Card" => count k
local notation "rawTest" => liftObserver (native k) (dimension k) (publicSamples k)

local notation "W" => width k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool

local notation "phaseOf" => Bits (dimension k) → Affine.Body k

local notation "Img" => HelperEntropy.Image k
local notation "Points" => (Fintype.card (HelperEntropy.Image k) : ℝ)

variable {h : ℕ}

variable {d : ℕ} {J : Type}
local notation "Drew" => Bits (dimension k) → HelperEntropy.Observation k

local notation "RowsAt" h:arg => HelperEntropy.Observation k → (Fin (count k) × Fin (width k)) →
  Option (Limited (dimension k) h)

noncomputable def overrun (F : Raw) (u : RowsAt h) (s : Ks) (v : Y) :=
  max 0 (|centeredAt k s v F| - (penalty k + bill k u s))

theorem basic (F : Raw) (u : RowsAt h) (s : Ks) (v : Y) :
    |centeredAt k s v F| ≤ penalty k + bill k u s + overrun k F u s v :=
  sub_le_iff_le_add'.mp (le_max_right _ _)

theorem overrun_mean [Fintype J] (hk : 1 ≤ k) (A : Plan k J d h) (F : Raw)
    (ha : Valid k A F) (V : phaseOf) :
    (𝔼 s, overrun k F (fun X ↦ A.spare (A.read X)) s (V s)) ≤ 4 * pay k d h := by
  have he (s : Ks) : overrun k F (fun X ↦ A.spare (A.read X)) s (V s) ≤
      slack k A s (V s) F + slack k A s (V s) (SpareColumns.reject k F) :=
    max_le (add_nonneg (slack_nonneg k A _ _ _) (slack_nonneg k A _ _ _))
      (sub_le_iff_le_add'.mpr (point k A F ha s (V s)))
  refine (Finset.expect_le_expect fun s _ ↦ he s).trans ?_
  rw [Finset.expect_add_distrib]
  exact (add_le_add (slack_mean k A hk V F)
    (slack_mean k A hk V (SpareColumns.reject k F))).trans_eq (by ring)

def Pays (d : ℕ) (F : Raw) (u : RowsAt h) (ε : ℝ) :=
  (𝔼 X, ∑ p, price k (u X p)) ≤ ε ∧
    ∀ V : phaseOf, (𝔼 s, overrun k F u s (V s)) ≤ 4 * pay k d h

theorem pays (hk : 1 ≤ k) (D : offer) {ε : ℝ} (ha : SpareColumns.Typical k D d h ε) :
    ∃ u : RowsAt h, Pays k d (rawTest D) u (((Card * W : ℕ) : ℝ) * (ε + (1/2:ℝ)^h)) := by
  obtain ⟨I,_,A,hf,he⟩ := ha
  exact ⟨fun X ↦ A.spare (A.read X),(SpareColumns.risk_le k A).trans
    (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by positivity)),overrun_mean k hk A _ hf⟩

theorem selected {ε : ℝ} (F : (Obs) → Raw) (u : (Obs) → RowsAt h)
    (hp : ∀ y, Pays k d (F y) (u y) ε) (T : Drew) (ht : NativeAux.Short k T) (V : phaseOf) :
    (𝔼 s, overrun k (F (T s)) (u (T s)) s (V s)) ≤ Points * (4 * pay k d h) := by
  obtain ⟨a,b,he⟩ := ht
  let Z (z : Img) (s : Ks) := overrun k (F (b z)) (u (b z)) s (V s)
  have hl (s : Ks) : overrun k (F (T s)) (u (T s)) s (V s) ≤ ∑ z, Z z s := by
    rw [he]
    exact Finset.single_le_sum (f := fun z ↦ Z z s) (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ (a s))
  refine (Finset.expect_le_expect fun s _ ↦ hl s).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun z _ ↦ (hp (b z)).2 V).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]

end

/-! ## The conditional comparison after a same-key auxiliary observation -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k

local notation "Obs" => HelperEntropy.Observation k

local notation "Card" => count k
local notation "rawTest" => liftObserver (native k) (dimension k) (publicSamples k)

local notation "W" => width k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool

local notation "phaseOf" => Bits (dimension k) → Affine.Body k

local notation "flags" h:arg => (Fin (count k) × Fin (width k)) × Option (Limited (dimension k) h)

local notation "Points" => (Fintype.card (HelperEntropy.Image k) : ℝ)

variable {h : ℕ}
local notation "excess" h:arg => (Fintype.card (flags h) : ℝ) * ProjectedEvents.lossAt k h

variable {d : ℕ} {J : Type}
local notation "Drew" => Bits (dimension k) → HelperEntropy.Observation k

local notation "RowsAt" h:arg => HelperEntropy.Observation k → (Fin (count k) × Fin (width k)) →
  Option (Limited (dimension k) h)

open Mini.Remix.Roll.Wet (supported)
open NativeAux (draw)
local notation "cap" => Sketch.Rectangle.Envelope.depth k
local notation "tiny" => (1/2:ℝ)^k

noncomputable def amount (d h : ℕ) (ε : ℝ) :=
  penalty k + (ε + excess h) + Points * (4 * pay k d h)

theorem compare (hk : atRoot k ≤ k) {ε : ℝ} (F : (Obs) → Raw)
    (u : (Obs) → RowsAt h) (hp : ∀ y, Pays k d (F y) (u y) ε) (V : phaseOf) :
    expectation (draw k hk) (fun T ↦ 𝔼 s, |centeredAt k s (V s) (F (T s))|) ≤ amount k d h ε := by
  let a (T : Drew) := 𝔼 s, bill k (u (T s)) s
  let b (T : Drew) := 𝔼 s, overrun k (F (T s)) (u (T s)) s (V s)
  have ha : expectation (draw k hk) a ≤ ε + excess h :=
    ProjectedEvents.auxiliary k hk u (fun y ↦ (hp y).1)
  have hb : expectation (draw k hk) b ≤ Points * (4 * pay k d h) := by
    rw [← expectation_const (draw k hk) (Points * (4 * pay k d h))]
    exact supported _ fun T ht ↦ selected k F u hp T (NativeAux.draw_short k hk T ht) V
  have he (T : Drew) : (𝔼 s, |centeredAt k s (V s) (F (T s))|) ≤ penalty k + a T + b T := by
    refine (Finset.expect_le_expect fun s _ ↦ basic k (F (T s)) (u (T s)) s (V s)).trans_eq ?_
    rw [Finset.expect_add_distrib,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  refine (supported (draw k hk) (fun T _ ↦ he T)).trans ?_
  rw [expectation_add,expectation_add,expectation_const]
  exact add_le_add (add_le_add le_rfl ha) hb

noncomputable def rate (h : ℕ) (ε : ℝ) :=
  penalty k + (((Card * W : ℕ) : ℝ) * (ε + (1/2:ℝ)^h) + tiny) + 4 * tiny

theorem short (hk : 1 ≤ k) (hr : ProjectedEvents.Room k h) (ε : ℝ) :
    amount k cap h (((Card * W : ℕ) : ℝ) * (ε + (1/2:ℝ)^h)) ≤ rate k h ε := by
  refine add_le_add (add_le_add le_rfl (add_le_add le_rfl (ProjectedEvents.errors k hr))) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ProjectedEvents.groups k hk hr) (by norm_num)

theorem absolute (hk : atRoot k ≤ k) (hk' : 1 ≤ k) (hr : ProjectedEvents.Room k h)
    {ε : ℝ} (D : (Obs) → offer) (ht : ∀ y, SpareColumns.Typical k (D y) cap h ε)
    (V : phaseOf) :
    expectation (draw k hk)
        (fun T ↦ 𝔼 s, |centeredAt k s (V s) (rawTest (D (T s)))|) ≤ rate k h ε := by
  choose u hp using fun y ↦ pays k hk' (D y) (ht y)
  exact (compare k hk (fun y ↦ rawTest (D y)) u hp V).trans (short k hk' hr ε)

end

end FormalProof4FHE.LWE.GSWOneCircular.SpareEvents
