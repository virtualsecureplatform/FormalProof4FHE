import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileTangent

/-! # A uniform recovery bound for arbitrary affine corrections -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


open Correction.Affine.Rigidity.Public.Rows (index)
open GSWQuadraticPreimageGSW
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem validAt_of_correct (a s : Secret k) (X : Batch k) (hx : X ∈ support (fixedKey s))
    (h : f (save (revise k e a s X)) = s) : validAt k f e a s X := by
  rw [validAt,test_iff,h]
  intro j
  have hz : residual k e a s (index k j) = 0 := by
    change Layout.cross g N PP _ (Fin.castAdd (columns g N)
      (Fin.castLE (Correction.Affine.Rigidity.Public.Rows.available k) j)) = 0
    simp only [Layout.cross,Fin.addCases_left]
  have ha := passes_prefix k s X (valid k s X hx) j
  simpa only [Function.comp_apply,revise,sub_zero,Pi.sub_apply,hz] using ha

theorem uniformAt (P : Polynomial ℕ) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (ε j)) ∧
      ∀ j, 3 ≤ j → ∀ F : Guess j, Fits j F (P.eval j) → ∀ E : LayoutAt r j,
        ∀ a, mass j (validAt j F E a) ≤ ε j := by
  obtain ⟨ε,he,hm⟩ := prefix_menu P 1 hl
  refine ⟨ε,he,?_⟩
  intro j hj F hf E a
  unfold mass
  rw [← Fintype.expect_equiv (Restriction.join E Bool)
    (fun x ↦ expectation (fixedRealView (p := publicSamples j) (native j) (fresh j)
      (Restriction.join E Bool x)) (fun X ↦
        if validAt j F E a (Restriction.join E Bool x) X then (1:ℝ) else 0)) _ (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro b _
  simp_rw [revised_face]
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro B _
  exact hm j hj F hf E _ (fun _ ↦ tangent j E a) (fun _ ↦ ⟨0,by simp⟩)


def closeAt (d : ℕ) (a s : Secret k) (X : Batch k) : Prop :=
  ∃ i, distance k (f (save (revise k (grid k i) a s X))) s ≤ d

noncomputable def averageClose (d : ℕ) :=
  𝔼 a, mass k (closeAt k f d a)

theorem close_secure (hl : Hard depth) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) (d : ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (averageClose j (F j) d)) := by
  obtain ⟨ε,he,hm⟩ := uniformAt (B+1) hl
  let Q := (Tangent.Clique.Direct.Flip.Original.size+1)^d
  let P : Polynomial ℕ := (2 * (Polynomial.X+1)^3)^2 * Q
  refine negligible_of_eventuallyLE ?_ (scaled P he)
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  apply ENNReal.ofReal_le_ofReal
  apply Finset.expect_le Finset.univ_nonempty
  intro a _
  let G := fun l ↦ repair j (F j) (codes j d l)
  have hg (l) : Fits j (G l) ((B+1).eval j) := repair_size j _ B (hf j) _
  let U := fun i : Fin (prime j ^ 2) × Fin (Q.eval j) ↦ validAt j (G i.2) (grid j i.1) a
  refine (union_bound j _ U ?_).trans ?_
  · rintro s X hx ⟨i,hi⟩
    obtain ⟨u,hu⟩ := repair_exists j (F j) _ s d hi
    obtain ⟨l,rfl⟩ := (codes j d).surjective u
    exact ⟨(i,l),validAt_of_correct j (G l) (grid j i) a s X hx hu⟩
  have hc : Fintype.card (Fin (prime j ^ 2) × Fin (Q.eval j)) ≤ P.eval j := by
    simp only [Fintype.card_prod,Fintype.card_fin,P,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_ofNat,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ (prime_bounds j).2
  have hpos : 0 ≤ ε j := by
    have hp : 0 < prime j ^ 2 := (Nat.zero_le _).trans_lt (prime_bounds j).1
    refine le_trans ?_ (hm j hj (G ((codes j d).symm (fun _ ↦ none))) (hg _)
      (grid j ⟨0,hp⟩) a)
    apply Finset.expect_nonneg
    intro s _
    apply Disclosure.Selective.nonneg_mean
    intro X
    split <;> norm_num
  refine (Finset.sum_le_sum (fun i _ ↦ hm j hj (G i.2) (hg _) (grid j i.1) a)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hpos

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
