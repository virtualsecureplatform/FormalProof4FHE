import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBox

/-! # A finite comparison using only unit pair coefficients -/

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


variable (D : ViewObserver k) (hk : 7 ≤ k) {ε δ : ℝ}

include hk in
theorem peeled (z : Piv)
    (h : ∀ L, (∀ a ∈ L, Admissible k a) → ∀ t, |part k D 0 L t| ≤ ε) :
    |expectation ($ᵗ Secret k) (fun s ↦ pointScore k D s (z - sig s))| ≤
      ((N+1:ℕ):ℝ) * ε := by
  let T := fun j : Fin (N+1) ↦ expectation ($ᵗ Secret k) fun s ↦
    if Holds k (layer k j) s then pointScore k D s (z - sig s) else 0
  have he : (expectation ($ᵗ Secret k) (fun s ↦ pointScore k D s (z - sig s))) = ∑ j, T j := by
    simp only [T,expectation]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    obtain ⟨j,hj,hu⟩ := layer_unique k hk s
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left hj]
    · intro i _ hi
      rw [ite_eq_right (fun h ↦ hi (hu i h)),mul_zero]
    simp
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans (b := ∑ _ : Fin (N+1), ε) (Finset.sum_le_sum fun j _ ↦ ?_) (by simp)
  obtain ⟨w,hw⟩ := patch k hk j
  have ht : T j = part k D 0 (layer k j) (w + (0,expand k (project k z))) := by
    apply congrArg (expectation _)
    funext s
    by_cases hs : Holds k (layer k j) s
    · simp only [hs,ite_true,response,pointScore,centered,hw s hs,zero_add]
    simp [hs]
  rw [ht]
  refine h _ ?_ _
  simp only [layer,List.mem_singleton]
  rintro _ rfl
  exact admissible_overlap k hk _ _

include hk in
theorem unit_bound (L : ℕ) [NeZero L]
    (h : ∀ T, (∀ a ∈ T, Admissible k a) → ∀ t, |part k D 0 T t| ≤ ε)
    (hd : 0 ≤ δ)
    (hu : ∀ i : J, ∀ z, |test k D (z + project k (atom k i)) - test k D z| ≤ δ) :
    |Leakage.gap k Q (readout k D)| ≤
      ((N*N:ℕ):ℝ) * ((L:ℝ)*δ) + (((N*N:ℕ):ℝ) * (4 / (L:ℝ)) + ((N+1:ℕ):ℝ)*ε) := by
  obtain ⟨p,hp,hg⟩ := smooth L (atom k) (fun z ↦ test k D (project k z)) hd
    (fun i z ↦ by rw [map_add]; exact hu i _) Finset.univ
  have ha := hp 0
  simp only [zero_add,map_zero,test_zero] at ha
  have hn : (Finset.univ (α := J)).card ≤ N*N := by
    simp only [Finset.card_univ,Triangle.Index,Fintype.card_fin,Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  let B := expectation p (fun z ↦ test k D (project k z))
  have hb := abs_sub_le (Leakage.gap k Q (readout k D)) B 0
  simp only [sub_zero] at hb
  apply hb.trans
  refine add_le_add ?_ ?_
  · rw [abs_sub_comm]
    exact ha.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity))
  let C := expectation p (fun z ↦ expectation ($ᵗ Secret k) fun s ↦ pointScore k D s (z - sig s))
  have hc : |C| ≤ ((N+1:ℕ):ℝ)*ε := bounded _ _ fun z ↦ peeled k D hk z h
  have he : |B-C| ≤ ((N*N:ℕ):ℝ) * (4 / (L:ℝ)) := by
    unfold B C test Leakage.gap
    rw [Public.swap,Public.swap p,← SquaredBias.expectation_sub]
    exact bounded _ _ fun s ↦ absorb k D p L s (fun i ↦ hg i (Finset.mem_univ _))
  have ht := abs_sub_le B C 0
  simp only [sub_zero] at ht
  exact ht.trans (add_le_add he hc)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
