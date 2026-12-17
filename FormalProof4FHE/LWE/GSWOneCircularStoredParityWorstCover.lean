import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFlip

/-! # Simultaneous coverage of all binary secrets by one short list -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "φ" => shape (native k) N (publicSamples k)
local notation "ω" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "blind" => ($ᵗ Secret k)
local notation "idealErr" => UniformInterval.draw (modulus k) (wideRadius k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)
variable (f : Guess k) (s b : Secret k)

open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (sum_expect)

variable (p : ℕ)

noncomputable def miss : ℝ :=
  if wins k f ≤ score k f (GSWBinaryRandomization.flip b s) + (p:ℝ)⁻¹ then 0 else 1

theorem miss_bound (hp : 0 < p) :
    expectation blind (miss k f s · p) ≤ 1 - (p:ℝ)⁻¹ := by
  have he : expectation blind (fun t ↦ score k f (GSWBinaryRandomization.flip t s)) =
      wins k f := by
    rw [mean_score,← expectation_map,expectation_congr_evalDist
      (GSWBinaryRandomization.flip_uniform_evalDist s)]
  have hi : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp)
  by_cases h : wins k f ≤ (p:ℝ)⁻¹
  · have hz (t : Secret k) : miss k f s t p = 0 :=
      ite_eq_left (h.trans (le_add_of_nonneg_left (bounds k f _).1))
    simp only [hz,expectation_const]
    linarith
  have ht (t : Secret k) :
      score k f (GSWBinaryRandomization.flip t s) + miss k f s t p ≤
        wins k f - (p:ℝ)⁻¹ + 1 := by
    unfold miss
    split <;> linarith [(bounds k f (GSWBinaryRandomization.flip t s)).2]
  have hu := Span.mono_E blind ht
  rw [expectation_add,expectation_const,he] at hu
  linarith

theorem shrink (hp : 0 < p) (m : ℕ) :
    ∃ v : Fin m → Secret k, (∑ s, ∏ i, miss k f s (v i) p) ≤
      (2:ℝ)^N * (1 - (p:ℝ)⁻¹)^m := by
  induction m with
  | zero =>
    refine ⟨fun i ↦ i.elim0,?_⟩
    simp [Secret,Bits]
  | succ m ih =>
    obtain ⟨v,hv⟩ := ih
    let a := fun s ↦ ∏ i, miss k f s (v i) p
    let g := fun t ↦ ∑ s, miss k f s t p * a s
    obtain ⟨t,_,ht⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
    refine ⟨Fin.cons t v,?_⟩
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,pow_succ,← mul_assoc]
    have hr : 0 ≤ 1 - (p:ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp))
    refine le_trans (b := expectation blind g) ?_ ?_
    · change g t ≤ _
      conv_lhs => rw [← expectation_const blind (g t)]
      exact Span.mono_E _ fun u ↦ ht u (Finset.mem_univ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hv hr)
    unfold g
    rw [sum_expect,Finset.sum_mul]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    simp_rw [mul_comm (miss k f u _ p) (a u),expectation_const_mul]
    apply mul_le_mul_of_nonneg_left (miss_bound k f u p hp)
    exact Finset.prod_nonneg fun _ _ ↦ by unfold miss; split <;> norm_num

theorem decay (hp : 0 < p) :
    (2:ℝ)^N * (1 - (p:ℝ)⁻¹)^(p*(N+1)) < 1 := by
  have ht : (0:ℝ) < p := by exact_mod_cast hp
  have hr : 0 ≤ 1 - (p:ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp))
  have h1 : 2 ≤ (1 + (p:ℝ)⁻¹)^p := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith [inv_pos.mpr ht] :
      (-2:ℝ) ≤ (p:ℝ)⁻¹) p)
    rw [mul_inv_cancel₀ ht.ne']
    norm_num
  have hh : 2 * (1 - (p:ℝ)⁻¹)^p ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg (p:ℝ)⁻¹])
  have h2 := pow_le_one₀ (by positivity) hh (n := N+1)
  rw [mul_pow,pow_succ (2:ℝ)] at h2
  rw [pow_mul _ p]
  linarith

theorem cover (hp : 0 < p) :
    ∃ v : Fin (p*(N+1)) → Secret k, ∀ t, ∃ i,
      wins k f ≤ score k (retarget k f (v i)) t + loss k + (p:ℝ)⁻¹ := by
  obtain ⟨v,hv⟩ := shrink k f p hp (p*(N+1))
  refine ⟨v,fun t ↦ ?_⟩
  have ht : ∃ i, wins k f ≤ score k f (GSWBinaryRandomization.flip (v i) t) + (p:ℝ)⁻¹ := by
    by_contra! h
    have hu := Finset.single_le_sum (f := fun u ↦ ∏ i, miss k f u (v i) p)
      (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by unfold miss; split <;> norm_num)
      (Finset.mem_univ t)
    have he (i) : miss k f t (v i) p = 1 := ite_eq_right (not_le.mpr (h i))
    simp only [he,Finset.prod_const_one] at hu
    exact (decay k p hp).not_ge (hu.trans hv)
  obtain ⟨i,hi⟩ := ht
  exact ⟨i,hi.trans (add_le_add_left (retarget_bound k f t (v i)) _)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
