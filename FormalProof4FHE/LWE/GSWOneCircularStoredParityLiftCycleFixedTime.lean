import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleConstant
import FormalProof4FHE.LWE.GSWOneCircularSearchRatio

/-! # Native binary LWE bounds recovery after a fixed polynomial number of cycles -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

variable (f : Guess k)
local notation "src" => Correction.source k

open Tangent.Clique.Direct.Flip.Original (size size_eq)

noncomputable def duration : Polynomial ℕ := Polynomial.C 18 * size^6 + 1

theorem duration_eval : duration.eval k = 18 * N^6 + 1 := by
  simp only [duration,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,size_eq]

theorem enough : threshold k ≤ duration.eval k := by
  have hs : slots k ≤ nSq*3 := by
    unfold slots
    apply Nat.mul_le_mul_right
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [duration_eval]
  unfold threshold
  apply (Nat.mul_le_mul hs (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hs))).trans
  apply Nat.le_succ_of_le
  exact le_of_eq (by ring)

variable (hl : Hard dimension) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))

include hl hf in
theorem recovery_decay (m : ℕ → ℕ) (hm : ∀ j, threshold j ≤ m j) :
    negligible (fun j ↦ ENNReal.ofReal (recoveryAt j (F j) (m j))) := by
  obtain ⟨ε,he,hu⟩ := uniform_affine F hl hf
  refine SearchFiber.decay_of_square _ (fun _ ↦ recovery_nonneg _ _ _) ?_
  have hn := scaled (size+1) he
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hn hn)
  filter_upwards [Filter.eventually_ge_atTop 7] with j hj
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_add,Polynomial.eval_one,size_eq,← two_mul]
  exact constant_loss j (F j) hj _ (hm j) (hu j)

include hl hf in
theorem sis_decay (m : ℕ → ℕ) (hm : ∀ j, threshold j ≤ m j) :
    negligible (fun j ↦ ENNReal.ofReal (sisAt j (F j) (m j))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (recovery_decay hl B F hf m hm)
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  exact ENNReal.ofReal_le_ofReal (sandwich j _ hj _).2

theorem fixed_comparison (hk : 3 ≤ k) :
    wins k f ≤ (duration.eval k : ℕ) * searchDrop k f (duration.eval k) +
      sisAt k f (duration.eval k) := by
  have hp : 0 < duration.eval k := by rw [duration_eval]; omega
  rw [search_eq,mul_div_cancel₀ _ (by positivity),sub_add_cancel]
  simpa only [recovery_zero] using (sandwich k f hk 0).1

include hl hf in
theorem recovery_iff_fixed :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) ↔
    negligible (fun j ↦ ENNReal.ofReal (searchDrop j (F j) (duration.eval j))) := by
  constructor
  · intro hw
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hw
      DiscreteGaussianTail.half_pow_negligible)
    filter_upwards [Filter.eventually_ge_atTop 3] with j hj
    exact ENNReal.ofReal_le_ofReal (upper j _ hj _)
  intro hs
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (scaled duration hs)
    (sis_decay hl B F hf _ enough))
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  exact ENNReal.ofReal_le_ofReal (fixed_comparison j (F j) hj)

include hl in
theorem circular_iff_fixed :
    Circular ↔ ∀ (P : Polynomial ℕ) (G : ∀ j, Guess j),
      (∀ j i, Builds (wires j) {fun v ↦ G j v i} (P.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (searchDrop j (G j) (duration.eval j))) := by
  rw [circular_iff_oneWay hl]
  exact ⟨fun hw P G hg ↦ (recovery_iff_fixed hl P G hg).mp (hw P G hg),
    fun hs P G hg ↦ (recovery_iff_fixed hl P G hg).mpr (hs P G hg)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
