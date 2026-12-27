import FormalProof4FHE.LWE.GSWOneCircularProjectedEventsSampler

/-! # Conditional errors for a record with a choice of complete columns -/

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

/-! ## Separating the conditional errors at a fixed choice of full columns -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Obs" => HelperEntropy.Observation k

local notation "Y" => Affine.Body k

local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept
local notation "idealScore" => score ($ᵗ HelperEntropy.Observation k)

local notation "SetC" => Finset (Fin (count k))
local notation "phaseOf" => Bits (dimension k) → Affine.Body k
local notation "budget" a:arg => Real.sqrt (2 * ((2:ℝ)^scale k)^a / (2:ℝ)^dimension k)

local notation "sets" d:arg => Limited (count k) d
local notation "flags" h:arg => (Fin (count k) × Fin (width k)) × Option (Limited (dimension k) h)

variable {h : ℕ}

variable {d : ℕ} {J : Type}
local notation "iflags" h:arg => Fintype.card ((Fin (count k) × Fin (width k)) ×
  Option (Limited (dimension k) h))

local notation "tests" h:arg => ((Fin (count k) × Fin (width k)) × Option
  (Limited (dimension k) h)) → HelperEntropy.Observation k → ProbComp Bool

noncomputable def changeAt (I : SetC) (s : Ks) (v : Y) (F : Raw) :=
  |retained k I s v F - idealScore F|

noncomputable def costAt (I : sets d) (s : Ks) (v : Y) (F : Raw) (H : tests h) :=
  changeAt k I.val s v F + ∑ a, changeAt k I.val s v (H a)

theorem criterion {α : Type} [Fintype α] (f : α → ℝ) {c : ℝ}
    (h : ∀ P : α → Prop, |𝔼 s, if P s then f s else 0| ≤ c) :
    (𝔼 s, |f s|) ≤ 2*c := by
  apply Sketch.Rectangle.Envelope.absolute
  intro B
  refine le_trans ?_ (h (fun s ↦ s ∈ B))
  apply le_of_eq
  congr 1
  apply Finset.expect_congr rfl
  intro s _
  by_cases ht : s ∈ B <;> simp [ht]

theorem charges {t f b e u x y : ℝ} (h : t ≤ f + x) (ha : f ≤ b + u)
    (hb : u ≤ e + y) : t ≤ b + e + (x + y) := by
  linarith only [h,ha,hb]

theorem change_mean (hk : 1 ≤ k) (I : sets d) (V : phaseOf) (F : Raw) :
    (𝔼 s, changeAt k I.val s (V s) F) ≤ 2 * (2 * budget d) := by
  have he := criterion
    (fun s ↦ retained k I.val s (V s) F - idealScore F)
    (FreeColumns.selector k hk I.val V F)
  have hb : budget I.val.card ≤ budget d :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (SpareColumns.size I))
        (by norm_num)) (by positivity))
  exact he.trans (by linarith only [hb])

theorem cost_mean (hk : 1 ≤ k) (I : sets d) (V : phaseOf) (F : Raw) (H : tests h) :
    (𝔼 s, costAt k I s (V s) F H) ≤ 2 * fee k d (iflags h) := by
  simp only [costAt,Finset.expect_add_distrib,Finset.expect_sum_comm]
  refine (add_le_add (change_mean k hk I V F)
    (Finset.sum_le_sum fun a _ ↦ change_mean k hk I V (H a))).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,FreeColumns.fee]
  ring

theorem charge (I : SetC) (s : Ks) (v : Y) (F : Raw) (P : Prop) :
    (if P then retained k I s v F else 0) ≤
      (𝔼 X : Obs, if P then ac F X else 0) + changeAt k I s v F := by
  by_cases hp : P
  · simp only [hp,ite_true,← UniformCover.average]
    exact sub_le_iff_le_add'.mp (le_abs_self _)
  simp only [hp,ite_false,Finset.expect_const Finset.univ_nonempty,zero_add]
  exact abs_nonneg _

theorem one (I : sets d) (s : Ks) (v : Y) (F B : Raw) (H : tests h)
    (hf : ∀ X : Obs, ac F X ≤ ac B X + ∑ a, if Missed k s a.2 then ac (H a) X else 0) :
    idealScore F ≤ retained k I.val s v B +
      (𝔼 X : Obs, ∑ a, if Missed k s a.2 then ac (H a) X else 0) + costAt k I s v F H := by
  have ht : idealScore F ≤ retained k I.val s v F + changeAt k I.val s v F :=
    by
      rw [changeAt,abs_sub_comm]
      exact sub_le_iff_le_add'.mp (le_abs_self _)
  have hp := FreeColumns.paid k I.val s v F B (fun (a : flags h) t ↦ Missed k t a.2) H hf
  have he := Finset.sum_le_sum (s := Finset.univ) fun a ↦ fun _ ↦
    charge k I.val s v (H a) (Missed k s a.2)
  rw [Finset.sum_add_distrib,← Finset.expect_sum_comm] at he
  exact charges ht hp he

end

/-! ## One conditional estimate with separate error terms -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Obs" => HelperEntropy.Observation k

local notation "Y" => Affine.Body k

local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept
local notation "idealScore" => score ($ᵗ HelperEntropy.Observation k)

local notation "phaseOf" => Bits (dimension k) → Affine.Body k

local notation "flags" h:arg => (Fin (count k) × Fin (width k)) × Option (Limited (dimension k) h)

variable {h : ℕ}

variable {d : ℕ} {J : Type}
local notation "mid" => run (fresh k)

variable (A : Plan k J d h)
open SpareColumns (reject)

noncomputable def slack (s : Ks) (v : Y) (F : Raw) :=
  ∑ I, costAt k I s v (piece k A F I) (report k A I)

noncomputable def due (s : Ks) := bill k (fun X ↦ A.spare (A.read X)) s

noncomputable def centeredAt (s : Ks) (v : Y) (F : Raw) :=
  mid s (0,v) F - idealScore F

theorem slack_nonneg (s : Ks) (v : Y) (F : Raw) : 0 ≤ slack k A s v F :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem slack_mean (hk : 1 ≤ k) (V : phaseOf) (F : Raw) :
    (𝔼 s, slack k A s (V s) F) ≤ 2 * pay k d h := by
  rw [show (𝔼 s, slack k A s (V s) F) =
    ∑ I, 𝔼 s, costAt k I s (V s) (piece k A F I) (report k A I)
    from Finset.expect_sum_comm _ _ _]
  refine (Finset.sum_le_sum fun I _ ↦ cost_mean k hk I V (piece k A F I) (report k A I)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,SpareColumns.pay]
  ring

theorem bill_eq (s : Ks) :
    (∑ I, 𝔼 X : Obs, ∑ a : flags h, if Missed k s a.2 then ac (report k A I a) X else 0) =
      due k A s := by
  rw [← Finset.expect_sum_comm]
  simp only [SpareColumns.paid,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

theorem lower [Fintype J] (F : Raw) (ha : Valid k A F) (s : Ks) (v : Y) :
    -centeredAt k s v F ≤ penalty k + due k A s + slack k A s v F := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun I _ ↦
    one k I s v (piece k A F I) (keep k A F I s) (report k A I) (cover k A F I s)
  rw [← FreeColumns.add_all k F (piece k A F) (pieces k A F),Finset.sum_add_distrib,
    Finset.sum_add_distrib,bill_eq] at hh
  have ht := FreeColumns.disjoint k s v F (fun I ↦ keep k A F I s) Subtype.val
    (fun I ↦ SpareColumns.flat k A F ha I s) (SpareColumns.disjoint k A F s)
  have hl := hh.trans (add_le_add (add_le_add ht le_rfl) le_rfl)
  rw [centeredAt,neg_sub,sub_le_iff_le_add']
  exact hl.trans_eq (by simp only [add_assoc,slack])

theorem reverse (F : Raw) (s : Ks) (v : Y) :
    centeredAt k s v (reject k F) = -centeredAt k s v F := by
  simp only [centeredAt,FreeColumns.formula,UniformCover.average,IntervalBits.mass,
    SpareColumns.reject_eq,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
    expectation_sub,expectation_const]
  ring

theorem point [Fintype J] (F : Raw) (ha : Valid k A F) (s : Ks) (v : Y) :
    |centeredAt k s v F| ≤ penalty k + due k A s +
      (slack k A s v F + slack k A s v (reject k F)) := by
  have hb := lower k A _ (SpareColumns.valid_reject k A F ha) s v
  rw [reverse,neg_neg] at hb
  exact abs_le'.mpr ⟨hb.trans (add_le_add le_rfl (le_add_of_nonneg_left (slack_nonneg k A _ _ _))),
    (lower k A F ha s v).trans (add_le_add le_rfl (le_add_of_nonneg_right (slack_nonneg k A _ _ _)))⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.SpareEvents
