import FormalProof4FHE.LWE.GSWOneCircularSpareColumnsBounds

/-! # Statistical comparison with variable groups and omitted bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SpareColumns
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

/-! ## Exact expected cost of a missed bit on uniform data -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Obs" => HelperEntropy.Observation k

local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept

local notation "CP" => Fin (count k) × Fin (width k)

local notation "sets" d:arg => Limited (count k) d
local notation "pool" h:arg => Option (Limited (dimension k) h)
local notation "flags" h:arg => (Fin (count k) × Fin (width k)) × Option (Limited (dimension k) h)
variable {J : Type} {d h : ℕ}

variable (A : Plan k J d h)

noncomputable def report (I : sets d) (a : flags h) : Raw := fun X ↦
  pure (decide (A.full (A.read X) = I ∧ A.spare (A.read X) a.1 = a.2))

noncomputable def price : pool h → ℝ
  | none => 0
  | some U => (1/2:ℝ)^U.val.card

noncomputable def miss (s : Ks) (U : pool h) : ℝ :=
  if Missed k s U then 1 else 0

noncomputable def risk :=
  𝔼 X : Obs, ∑ p, price k (A.spare (A.read X) p)

theorem miss_avg (U : pool h) : (𝔼 s, miss k s U) = price k U := by
  cases U with
  | none => simp [miss,Missed,price]
  | some U =>
    change (𝔼 s, if Off k U.val s then (1:ℝ) else 0) = (1/2:ℝ)^U.val.card
    rw [div_pow,one_pow,eq_div_iff (by positivity),mul_comm,ErasedRows.condition k U.val (fun _ ↦ 1)]
    rw [Finset.expect_const Finset.univ_nonempty]

theorem reported (I : sets d) (a : flags h) (X : Obs) :
    ac (report k A I a) X =
      if A.full (A.read X) = I ∧ A.spare (A.read X) a.1 = a.2 then 1 else 0 := by
  by_cases he : A.full (A.read X) = I ∧ A.spare (A.read X) a.1 = a.2 <;>
    simp [NativeParity.accept,report,he]

theorem paid (I : sets d) (s : Ks) (X : Obs) :
    (∑ a : flags h, if Missed k s a.2 then ac (report k A I a) X else 0) =
      if A.full (A.read X) = I then ∑ p, miss k s (A.spare (A.read X) p) else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases he : A.full (A.read X) = I
  · rw [ite_eq_left he]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single (A.spare (A.read X) p)]
    · simp [miss,reported,he]
    · intro U _ hu
      simp [reported,Ne.symm hu]
    simp
  simp [reported,he]

theorem mean :
    (𝔼 X : Obs, 𝔼 s, ∑ I, ∑ a : flags h, if Missed k s a.2 then ac (report k A I a) X else 0)
      = risk k A := by
  simp only [paid,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [Finset.expect_sum_comm,miss_avg,risk]

theorem cover (F : Raw) (I : sets d) (s : Ks) (X : Obs) :
    ac (piece k A F I) X ≤ ac (keep k A F I s) X +
      ∑ a : flags h, if Missed k s a.2 then ac (report k A I a) X else 0 := by
  rw [paid,keep_eq,piece_eq]
  by_cases hi : A.full (A.read X) = I
  · simp only [hi,ite_true]
    have hn (p : CP) (_ : p ∈ Finset.univ) : 0 ≤ miss k s (A.spare (A.read X) p) := by
      unfold miss
      split <;> norm_num
    split
    · exact le_add_of_nonneg_right (Finset.sum_nonneg hn)
    rename_i hg
    unfold Good at hg
    push Not at hg
    obtain ⟨p,hp⟩ := hg
    rw [zero_add]
    refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ p))
    rw [miss,ite_eq_left hp]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one
  simp [hi]

end

/-! ## A statistical bound for an input-dependent collection of complete columns -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k

local notation "Obs" => HelperEntropy.Observation k

local notation "rawTest" => liftObserver (native k) (dimension k) (publicSamples k)

local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept
local notation "idealScore" => score ($ᵗ HelperEntropy.Observation k)

local notation "Slot" => Option (Fin (dimension k))

local notation "CP" => Fin (count k) × Fin (width k)

local notation "phaseOf" => Bits (dimension k) → Affine.Body k

local notation "sets" d:arg => Limited (count k) d
local notation "flags" h:arg => (Fin (count k) × Fin (width k)) × Option (Limited (dimension k) h)
variable {J : Type} {d h : ℕ}

variable (A : Plan k J d h)

noncomputable def pay (d h : ℕ) :=
  (Fintype.card (sets d) : ℝ) * fee k d (Fintype.card (flags h))

noncomputable def total := penalty k + risk k A + pay k d h

noncomputable def bias (V : phaseOf) (F : Raw) :=
  (𝔼 s, run (fresh k) s (0,V s) F) - idealScore F

theorem lower [Fintype J] (hk : 1 ≤ k) (F : Raw) (ha : Valid k A F) (V : phaseOf) :
    -total k A ≤ bias k V F := by
  have hc := FreeColumns.combine k (J := flags h) (L := sets d) hk Subtype.val
    (fun i ↦ size i) V F (piece k A F) (keep k A F)
    (fun _ a s ↦ Missed k s a.2) (report k A) (pieces k A F) (flat k A F ha)
    (disjoint k A F) (cover k A F) (mean k A).le
  unfold total bias pay
  linarith only [hc]

def reject (F : Raw) : Raw := fun X ↦ (!·) <$> F X

theorem reject_eq (F : Raw) (X : Obs) : ac (reject k F) X = 1 - ac F X := by
  unfold reject NativeParity.accept
  rw [probOutput_not_map,Bool.not_true,complement]
  rfl

theorem valid_reject (F : Raw) (ha : Valid k A F) : Valid k A (reject k F) := by
  have hh (j : J) (p : CP) (r : Slot) (h : Free k F A.read j p r) :
      Free k (reject k F) A.read j p r := by
    intro X hx X' hm
    obtain ⟨he,ht⟩ := h X hx hm
    exact ⟨he,by rw [reject_eq,reject_eq,ht]⟩
  intro j p hp hb
  have ht := ha j p hp hb
  cases hu : A.spare j p with
  | none => rw [hu] at ht; exact hh j p none ht
  | some U =>
    rw [hu] at ht
    exact fun i hi ↦ hh j p (some i) (ht i hi)

theorem reject_bias (F : Raw) (V : phaseOf) : bias k V (reject k F) = -bias k V F := by
  simp only [bias,FreeColumns.formula,UniformCover.average,IntervalBits.mass,reject_eq,
    Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,expectation_sub,
    expectation_const]
  ring

theorem absolute [Fintype J] (hk : 1 ≤ k) (F : Raw) (ha : Valid k A F) (V : phaseOf) :
    |bias k V F| ≤ total k A := by
  have hu := lower k A hk _ (valid_reject k A F ha) V
  rw [reject_bias] at hu
  exact abs_le.mpr ⟨lower k A hk F ha V,neg_le_neg_iff.mp hu⟩

theorem branch [Fintype J] (hk : 1 ≤ k) (D : offer) (ha : Valid k A (rawTest D)) (Z : Label) :
    |centered k Z D| ≤ total k A := by
  rw [NativeMeasure.centered,NativePublic.ideal_eq]
  simp only [NativeMeasure.law,offset_run (fresh k) _ (Z _)]
  exact absolute k A hk _ ha (fun s ↦ NativeParity.offset s (Z s))

theorem finite [Fintype J] (hk : 1 ≤ k) (D : offer) (ha : Valid k A (rawTest D)) :
    adv k D ≤ total k A + total k A := by
  refine (ErasedRows.smaller k D).trans (add_le_add ?_ ?_)
  · rw [ErasedRows.relation]
    exact branch k A hk D ha _
  simpa only [NativeMeasure.centered,NativeMeasure.zero_law,ErasedRows.zeroGap] using branch k A hk D ha 0

end

end FormalProof4FHE.LWE.GSWOneCircular.SpareColumns
