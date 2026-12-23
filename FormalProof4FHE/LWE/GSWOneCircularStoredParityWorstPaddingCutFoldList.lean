import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFoldGates

/-! # A list verifier that ignores all half-digit labels -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


noncomputable def foldList (g : Fin m → System k → Secret k) (b : ℕ) (X : System k) :=
  decide (∃ a, checkFold k (g a) b X = true)

noncomputable def foldListCost (J M : Polynomial ℕ) := M * (foldCost J + 1)

theorem fold_list_gates (hk : 1 ≤ k) (J M : Polynomial ℕ)
    (g : Fin (M.eval k) → System k → Secret k)
    (hg : ∀ a o, Builds (systemWires k) {fun X ↦ g a X o} (J.eval k)) (b : ℕ) :
    Builds (systemWires k) {foldList k g b} ((foldListCost J M).eval k) := by
  have h (a) : Builds (systemWires k) {fun X ↦ decide (checkFold k (g a) b X = true)}
      ((foldCost J).eval k) := by
    simpa using fold_gates k hk _ J (hg a) b
  have ht := table_or (fun a X ↦ checkFold k (g a) b X = true) h
  rw [Fintype.card_fin] at ht
  simp only [foldListCost,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one]
  refine ht.series (n := 0) (.wires (Set.singleton_subset_iff.mpr ?_))
  apply Set.mem_singleton_iff.mpr
  funext X
  apply Bool.eq_iff_iff.mpr
  simp only [foldList,decide_eq_true_eq]


theorem fold_complete (hk : 1 ≤ k) (C : Coefficients k) (s : Secret k) (e : NoiseT)
    (b : ℕ) (he : ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ b) (v : Edge k → Bool)
    (g : Fin m → System k → Secret k) (hg : ∃ a, g a (cutSystem k C s e v) = s) :
    foldList k g b (cutSystem k C s e v) = true := by
  obtain ⟨a,ha⟩ := hg
  refine decide_eq_true ⟨a,?_⟩
  unfold checkFold
  rw [ha]
  apply decide_eq_true
  intro j
  unfold closeRow rowResidue
  rw [cut_phase k hk,map_add,map_sub]
  have hz (c : Bool) : folded k (if c then halfDigit k else 0) = 0 := by
    cases c <;> simp [folded_half k hk]
  rw [hz,hz,sub_zero,zero_add,two_mul]
  exact (lower_norm k _).trans ((centeredRepr_add_natAbs_le (e j) (e j)).trans
    (Nat.add_le_add (he j) (he j)))

theorem fold_uniform (hk : 3 ≤ k) (g : Fin m → System k → Secret k) (b : ℕ)
    (hb : (4*b+2)*2 ≤ radixSize k) : uniformMean k (foldList k g b) ≤ 2/(2:ℝ)^N := by
  let f (t : Secret k) (X : System k) := if ∀ j, closeRow k b t j (X j) then (1:ℝ) else 0
  have hp (t : Secret k) : (𝔼 X, f t X) ≤ 1/2^E₀ := by
    let s : Secret k := fun i ↦ !t i
    have hn : s ≠ t := by
      intro h
      have hd : 0 < N := by change 0 < 2*(k+1)^5*1; positivity
      have ha := congrFun h ⟨0,hd⟩
      simp [s] at ha
    exact (near_uniform k s t hn b).symm.le.trans (near_small k s t hn b hb)
  refine le_trans (b := 𝔼 X, ∑ t, f t X) (Finset.expect_le_expect ?_) ?_
  · intro X _
    have hn (t : Secret k) (_ : t ∈ Finset.univ) : 0 ≤ f t X := by unfold f; split <;> norm_num
    cases hx : foldList k g b X
    · simpa [outputValue,hx] using Finset.sum_nonneg hn
    obtain ⟨a,ha⟩ := of_decide_eq_true hx
    unfold checkFold at ha
    rw [decide_eq_true_eq] at ha
    refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ (g a X)))
    simp [f,ha]
  rw [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _t : Secret k, (1:ℝ)/2^E₀) (Finset.sum_le_sum (fun t _ ↦ hp t)) ?_
  have hs : packCost k ≤ 2/(2:ℝ)^N := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (packed_small k hk).trans (by norm_num)
  simpa [Secret,packCost] using hs

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
