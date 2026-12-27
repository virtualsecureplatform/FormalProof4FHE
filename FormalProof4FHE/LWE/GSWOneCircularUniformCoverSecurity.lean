import FormalProof4FHE.LWE.GSWOneCircularUniformCoverRecords

/-! # Statistical security from unread bits on uniform inputs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.UniformCover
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
open IntervalBits (Covered Active digit)
open NativeHints (penalty)

/-! ## Counting uncovered bits on a uniform input -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Obs" => HelperEntropy.Observation k

local notation "Rows" => Finset (Fin (dimension k))

local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept

variable {J : Type}
local notation "Slot" => Option (Fin (dimension k))
local notation "inc" => IntervalBits.bump k

local notation "CP" => Fin (count k) × Fin (width k)
local notation "tax" h:arg => ((count k * width k : ℕ) : ℝ) * (1/2:ℝ)^h

def Free (F : Raw) (f : (Obs) → J) (j : J) (p : CP) (r : Slot) :=
  ∀ X, digit k X r p.1 p.2.val = false →
    let X' := X + inc r p.1 p.2.val
    f X = j ∨ f X' = j → f X' = f X ∧ ac F X' = ac F X

noncomputable def rows (F : Raw) (f : (Obs) → J) (j : J) (p : CP) : Rows :=
  Finset.univ.filter (fun i ↦ Free k F f j p (some i))

/-- The response may be read whenever enough mask bits are free. -/
def Spare (F : Raw) (f : (Obs) → J) (j : J) (h : ℕ) :=
  ∀ p : CP, cutoff k ≤ p.2.val →
    Free k F f j p none ∨ h ≤ (rows k F f j p).card

noncomputable def uncovered (F : Raw) (f : (Obs) → J) (j : J) (p : CP) (s : Ks) : ℝ :=
  if cutoff k ≤ p.2.val ∧ ¬ Free k F f j p none ∧ Off k (rows k F f j p) s then 1 else 0

theorem absent (F : Raw) (f : (Obs) → J) (j : J) (p : CP) (h : ℕ)
    (hv : Spare k F f j h) : (𝔼 s, uncovered k F f j p s) ≤ (1/2:ℝ)^h := by
  by_cases hp : cutoff k ≤ p.2.val ∧ ¬ Free k F f j p none
  · let U := rows k F f j p
    have hu : h ≤ U.card := (hv p hp.1).resolve_left hp.2
    refine le_trans ?_ (pow_le_pow_of_le_one (a := (1/2:ℝ)) (by norm_num) (by norm_num) hu)
    simp only [uncovered,hp.1,hp.2,not_false_eq_true,true_and]
    rw [div_pow,one_pow,le_div_iff₀ (by positivity),mul_comm,ErasedRows.condition k U (fun _ ↦ 1)]
    rw [Finset.expect_const Finset.univ_nonempty]
  have he (s : Ks) : uncovered k F f j p s = 0 := by
    unfold uncovered
    exact ite_eq_right (fun a ↦ hp ⟨a.1,a.2.1⟩)
  simp only [he,Finset.expect_const Finset.univ_nonempty]
  positivity

theorem detect (F : Raw) (f : (Obs) → J) (s : Ks) (X : Obs) :
    missRate k F f s X ≤ ∑ p, uncovered k F f (f X) p s := by
  have hn (p : CP) (_ : p ∈ Finset.univ) : 0 ≤ uncovered k F f (f X) p s := by
    unfold uncovered
    split <;> norm_num
  unfold missRate
  split
  · exact Finset.sum_nonneg hn
  rename_i hu
  unfold Safe at hu
  push Not at hu
  obtain ⟨c,b,hc,hm⟩ := hu
  let p : CP := (c,b)
  have ht (r : Slot) (h : Active k s r) : ¬ Free k F f (f X) p r := by
    intro hr
    obtain ⟨A,ha,hg⟩ := hm r h
    exact hg (hr A ha)
  have he : Off k (rows k F f (f X) p) s := by
    intro i hi
    exact Bool.not_eq_true _ |>.mp (fun h ↦ ht (some i) h (Finset.mem_filter.mp hi).2)
  refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ p))
  rw [uncovered,ite_eq_left (show cutoff k ≤ p.2.val ∧ _ ∧ _ from ⟨hc,ht none trivial,he⟩)]

theorem count_miss (F : Raw) (f : (Obs) → J) (X : Obs) (h : ℕ)
    (hv : Spare k F f (f X) h) : (𝔼 s, missRate k F f s X) ≤ tax h := by
  refine (Finset.expect_le_expect fun s _ ↦ detect k F f s X).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun p _ ↦ absent k F f (f X) p h hv).trans ?_
  simp [Fintype.card_prod]

end

/-! ## Security when the independent uniform experiment usually has enough spare bits -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k

local notation "Obs" => HelperEntropy.Observation k

local notation "rawTest" => liftObserver (native k) (dimension k) (publicSamples k)

variable {J : Type} [Fintype J]

local notation "tax" h:arg => ((count k * width k : ℕ) : ℝ) * (1/2:ℝ)^h

noncomputable def failure (D : offer) (f : (Obs) → J) (h : ℕ) :=
  𝔼 X, if Spare k (rawTest D) f (f X) h then (0:ℝ) else 1

theorem estimate (D : offer) (f : (Obs) → J) (h : ℕ) :
    adv k D ≤ (failure k D f h + tax h) + (penalty k + penalty k) := by
  refine (recorded k D (fun _ ↦ f)).trans (add_le_add ?_ le_rfl)
  unfold failure
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Obs))) Finset.univ_nonempty
    (tax h),← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro X _
  split
  · rw [zero_add]
    exact count_miss k _ _ X h ‹_›
  refine le_trans (b := (1:ℝ)) ?_ (le_add_of_nonneg_right (by positivity))
  apply Finset.expect_le Finset.univ_nonempty
  intro s _
  unfold missRate
  split <;> norm_num

def Typical (D : offer) (h : ℕ) (ε : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (f : (Obs) → I), failure k D f h ≤ ε

def Enough (D : offer) (h : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (f : (Obs) → I), ∀ X, Spare k (rawTest D) f (f X) h

theorem typical {D : offer} {h : ℕ} (hd : Enough k D h) : Typical k D h 0 := by
  obtain ⟨I,_,f,hf⟩ := hd
  exact ⟨I,inferInstance,f,by simp [failure,hf]⟩

theorem unconditional {D : offer} {h : ℕ} {ε : ℝ} (hd : Typical k D h ε) :
    adv k D ≤ (ε + tax h) + (penalty k + penalty k) := by
  obtain ⟨_,_,f,hf⟩ := hd
  exact (estimate k D f h).trans (add_le_add (add_le_add hf le_rfl) le_rfl)

end

section

theorem statistical (D : ∀ i, ViewObserver i) (h : ℕ → ℕ) (ε : ℕ → ℝ)
    (hh : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^h i)))
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (ht : ∀ᶠ i in atTop, Typical i (D i) (h i) (ε i)) :
    negligible (fun i ↦ ENNReal.ofReal (adv i (D i))) := by
  have hp := NativeHints.penalty_small
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add he (scaled (rowPolynomial * (Polynomial.X+1)^2) hh))
    (negligible_ofReal_add hp hp))
  filter_upwards [ht] with i hi
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_mul,rowPolynomial_eval,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one]
  exact unconditional i hi

/-- No computational premise and no bound on the number of records. -/
theorem sparse (D : ∀ i, ViewObserver i)
    (ht : ∀ᶠ i in atTop, Enough i (D i) (IntervalBits.band i)) :
    negligible (fun i ↦ ENNReal.ofReal (adv i (D i))) := by
  apply statistical D IntervalBits.band (fun _ ↦ 0) IntervalBits.decay
  · simp only [ENNReal.ofReal_zero]
    exact negligible_zero
  exact ht.mono fun i hi ↦ typical i hi

end

end FormalProof4FHE.LWE.GSWOneCircular.UniformCover
