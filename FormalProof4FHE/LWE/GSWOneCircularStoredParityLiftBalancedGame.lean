import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftBalanced

/-! # Security under uniform changes with zero vertex sums -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice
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

variable (D : ViewObserver k)

noncomputable def score :=
  𝔼 z : Balanced k, Leakage.gap k (adjusted k z.val) (readout k D)

noncomputable def localScore (j : Fin (N+1)) :=
  𝔼 z : Balanced k, expectation ($ᵗ Secret k) fun s ↦
    if Holds k (layer k j) s then centered k (adjusted k z.val) (readout k D) s else 0

theorem split_score (hk : 7 ≤ k) :
    score k D = ∑ j, localScore k D j := by
  unfold score localScore Leakage.gap
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro z _
  simp only [expectation]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  obtain ⟨j,hj,hu⟩ := layer_unique k hk s
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left hj]
  · intro i _ hi
    rw [ite_eq_right (fun h ↦ hi (hu i h)),mul_zero]
  simp

theorem switch {X Y : Type} [Fintype X] [Fintype Y] (p : ProbComp X) (F : Y → X → ℝ) :
    (𝔼 y, expectation p (F y)) = expectation p (fun x ↦ 𝔼 y, F y x) := by
  simp only [expectation,Finset.expect_sum_comm,Finset.mul_expect]

theorem local_eq (hk : 7 ≤ k) (j : Fin (N+1)) :
    ∃ w : Batch k, localScore k D j =
      𝔼 z : Balanced k, part k D 0 (layer k j) (w + (0,expand k z.val)) := by
  obtain ⟨w,hw⟩ := patch_layer k hk j
  refine ⟨w,?_⟩
  unfold localScore part
  rw [switch,switch]
  apply congrArg (expectation _)
  funext s
  by_cases hs : Holds k (layer k j) s
  · obtain ⟨y,hy⟩ := hw s hs
    symm
    refine Fintype.expect_equiv (Equiv.addRight y) _ _ fun z ↦ ?_
    simp only [hs,ite_true,response,centered,Equiv.coe_addRight,hy,zero_add]
  simp [hs]

theorem estimate (hk : 7 ≤ k) {ε : ℝ}
    (h : ∀ L, (∀ a ∈ L, Admissible k a) → ∀ z, |part k D 0 L z| ≤ ε) :
    |score k D| ≤ ((N+1:ℕ) : ℝ) * ε := by
  rw [split_score k D hk]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans (b := ∑ _ : Fin (N+1), ε) (Finset.sum_le_sum fun j _ ↦ ?_) (by simp)
  obtain ⟨w,hw⟩ := local_eq k D hk j
  rw [hw]
  apply (Finset.abs_expect_le _ _).trans
  refine Finset.expect_le Finset.univ_nonempty fun z _ ↦ h _ ?_ _
  simp only [layer,List.mem_singleton]
  rintro _ rfl
  exact admissible_overlap k hk _ _

open Tangent.Clique.Direct.Flip.Original (size size_eq)

theorem secure (hl : Hard dimension) (P : Polynomial ℕ)
    (O : ∀ j, ViewObserver j) (ho : Small O P) :
    negligible (fun j ↦ ENNReal.ofReal |score j (O j)|) := by
  obtain ⟨ε,he,hu⟩ := simultaneous hl P
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul he (size+1))
  filter_upwards [Filter.eventually_ge_atTop 7] with j hj
  apply (ENNReal.ofReal_le_ofReal (estimate j (O j) hj (hu j _ (ho j)))).trans
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    Polynomial.eval_add,Polynomial.eval_one,size_eq]

noncomputable def change := Leakage.gap k Q (readout k D) - score k D

def Stable : Prop :=
  ∀ (P : Polynomial ℕ) (O : ∀ j, ViewObserver j), Small O P →
    negligible (fun j ↦ ENNReal.ofReal |change j (O j)|)

theorem circular_iff (hl : Hard dimension) : Circular ↔ Stable := by
  rw [circular_iff_oneWay hl,← pseudorandom_iff_oneWay,pseudo_iff]
  constructor
  · intro h P O ho
    refine negligible_of_le ?_ (negligible_ofReal_add (h P O ho) (secure hl P O ho))
    intro j
    exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
  intro h P O ho
  refine negligible_of_le ?_ (negligible_ofReal_add (h P O ho) (secure hl P O ho))
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold change
  exact sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice
