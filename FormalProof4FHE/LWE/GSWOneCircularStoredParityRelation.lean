import FormalProof4FHE.LWE.GSWOneCircularStoredParityFingerprint

/-! # Any binary relation passing a public test on n+k bits -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Relation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LatticeCrypto
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "j₀" => Swap.first k


local notation "q" => modulus k

local notation "L" => TopBit.length k
local notation "atRow" => TopBit.row k
local notation "H" => modulus k / 2

open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Fingerprint (delta bad failures)
local notation "read" => unpack (native k) (publicSamples k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "avg" => Conditional.mean k
local notation "E" => ProbComp.sampleIID M (fresh k)

def Valid (v : View k) (t : Secret k) : Prop :=
  t ∈ Fibers.solutions k (read v).1 ∧
    ∀ j, TopBit.tag k ((read v).2 (atRow j)) = TopBit.tag k (TopBit.phase k t (read v).1 j)

def instanceView (s : Secret k) (B : AType) (x : Batch k) :=
  Exterior.patch k (Exterior.side k s x) B 0

theorem masks (s : Secret k) (B : AType) (x : Batch k) (i : Fin N) (j : Fin M) :
    (read (instanceView k s B x)).1 i j = if j = j₀ then B i j else x.1 i j := by
  simp only [instanceView,Exterior.side,Exterior.patch,Conditional.draw,unpack,
    readView_storeTranscript]
  by_cases h : j = j₀ <;>
    simp [Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Local.splice,h]

theorem equation (s : Secret k) (B : AType) (x : Batch k) :
    Fibers.solutions k (read (instanceView k s B x)).1 = Fibers.solutions k B := by
  have he : Coefficients.high k (read (instanceView k s B x)).1 = Coefficients.high k B := by
    funext i
    simp only [Coefficients.high,masks,ite_true]
  unfold Fibers.solutions
  apply Finset.filter_congr
  intro t _
  simp only [Kernel.code,he]

theorem body (s : Secret k) (B : AType) (x : Batch k) (j : Fin L) :
    (read (instanceView k s B x)).2 (atRow j) = TopBit.phase k s x.1 j + x.2 (atRow j) := by
  simp only [instanceView,Exterior.side,Exterior.patch,Conditional.draw,unpack,
    readView_storeTranscript,Function.update_of_ne (TopBit.different k j),
    Pi.add_apply,TopBit.plain,add_zero,TopBit.phase]

theorem phase (s t : Secret k) (B : AType) (x : Batch k) (j : Fin L) :
    TopBit.phase k t (read (instanceView k s B x)).1 j = TopBit.phase k t x.1 j := by
  simp only [TopBit.phase,vecMul,dotProduct,masks,TopBit.different,ite_false]

theorem valid (s t : Secret k) (B : AType) (x : Batch k) :
    Valid k (instanceView k s B x) t ↔
      t ∈ Fibers.solutions k B ∧ ∀ j, delta k s t x.1 x.2 j = false := by
  rw [Valid,equation]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  rw [body,phase,delta]
  cases TopBit.tag k (TopBit.phase k s x.1 j + x.2 (atRow j)) <;>
    cases TopBit.tag k (TopBit.phase k t x.1 j) <;> decide

variable (f : Guess k)

noncomputable def accept (v : View k) : ℝ := if Valid k v (f v) then 1 else 0

noncomputable def error := (1/2:ℝ)^k + L * (3 * (1/2:ℝ)^k)

theorem point (s : Secret k) (B : AType) (hs : s ∈ Fibers.solutions k B) (x : Batch k) :
    |accept k f (instanceView k s B x) - Equation.point k f s x B 0| ≤
      bad k s x.1 x.2 + failures k s x.1 x.2 := by
  have hn := Fingerprint.nn k s x.1 x.2
  have hp : 0 ≤ failures k s x.1 x.2 :=
    Finset.sum_nonneg fun _ _ ↦ by unfold TopBit.miss; split <;> norm_num
  change |accept k f (instanceView k s B x) - Swap.hit k s (f (instanceView k s B x))| ≤ _
  unfold accept Swap.hit
  by_cases ht : f (instanceView k s B x) = s
  · rw [ht,ite_eq_left rfl]
    split
    · simp; linarith
    next hh =>
      have hm := Fingerprint.missed k s x.1 x.2 (fun h ↦ hh ((valid k s s B x).mpr ⟨hs,h⟩))
      norm_num; linarith
  rw [ite_eq_right ht,sub_zero]
  split
  next hh =>
    have hm := Fingerprint.pay k s _ x.1 x.2 ht ((valid k s _ B x).mp hh).2
    rw [abs_one]; linarith
  rw [abs_zero]; linarith

theorem cost (hk : 1 ≤ k) (s : Secret k) (hs : s ≠ Swap.fallback k) :
    avg (fun x ↦ bad k s x.1 x.2 + failures k s x.1 x.2) ≤ error k := by
  rw [Conditional.expand]
  rw [Rigidity.Public.swap _ _ (fun A e ↦ bad k s A e + failures k s A e)]
  rw [← expectation_const E (error k)]
  unfold expectation
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases he : e ∈ support E
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    change expectation ($ᵗ AType) (fun A ↦ bad k s A e + failures k s A e) ≤ error k
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
      Finset.expect_add_distrib]
    exact add_le_add (Fingerprint.sound k s e) (Fingerprint.stable k hk s hs e fun i ↦
      fresh_bound k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he i))
  simp [probOutput_eq_zero_of_not_mem_support he]

noncomputable def rate (s : Secret k) (B : AType) :=
  avg (fun x ↦ accept k f (instanceView k s B x))

noncomputable def success := Fibers.conditioned k (rate k f)

theorem bound (hk : 1 ≤ k) (s : Secret k) (B : AType) (hs : s ∈ Fibers.solutions k B) :
    |rate k f s B - Planted.reward k f s B| ≤ error k := by
  refine le_trans ?_ (cost k hk s (Finset.mem_filter.mp hs).2.1)
  simp only [rate,Planted.reward,Conditional.mean,← Finset.sum_sub_distrib,← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  have hw : 0 ≤ Conditional.weight k x := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [abs_mul,abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (point k f s B hs x) hw

theorem comparison (hk : 1 ≤ k) : |success k f - Planted.success k f| ≤ error k := by
  simp only [success,Planted.success,Fibers.conditioned,Fibers.above,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_)
  rcases (Fibers.solutions k B).eq_empty_or_nonempty with h|h
  · simp [h,error]; positivity
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le h fun s hs ↦ bound k f hk s B hs)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

theorem error_negligible : negligible (fun j ↦ ENNReal.ofReal (error j)) := by
  apply negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_le ?_ (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible
    ((size + Polynomial.X)*3))
  intro j
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp [size_eq,TopBit.length,mul_assoc]

theorem equivalent (F : ∀ j, Guess j) :
    negligible (fun j ↦ ENNReal.ofReal (Planted.success j (F j))) ↔
    negligible (fun j ↦ ENNReal.ofReal (success j (F j))) := by
  have he := error_negligible
  constructor
  · intro h
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h he)
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (comparison j (F j) hj)).2]
  · intro h
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h he)
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (comparison j (F j) hj)).1]

def Secure : Prop :=
  ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
    (∀ j l, Builds (Circuit.wires j) {fun x ↦ F j x l} (B.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (success j (F j)))

theorem oneWay_iff : OneWay ↔ Secure := by
  rw [Planted.oneWay_iff]
  exact ⟨fun h B F hf ↦ (equivalent F).mp (h B F hf),
    fun h B F hf ↦ (equivalent F).mpr (h B F hf)⟩

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure :=
  (circular_iff_oneWay hl).trans oneWay_iff


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Relation
