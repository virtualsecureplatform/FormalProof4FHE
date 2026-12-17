import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountLarge

/-! # Noise absorption with a different displacement on each path -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

open IntervalCover

abbrev Tickets (n r : ℕ) := (Fin n → Fin (2 * r + 1))

noncomputable def share (n r B : ℕ) : ℝ :=
  (Fintype.card (Tickets n r) : ℝ) / Fintype.card (Tickets n (r+B))

theorem share_lower (n r B : ℕ) :
    1 - share n r B ≤ 2 * n * ((B:ℝ) / (2*r+1)) := by
  simp only [share,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,
    Nat.cast_one,Nat.cast_ofNat]
  let x : ℝ := 2*r+1
  let y : ℝ := 2*((r:ℝ)+B)+1
  have hy : 0 < y := by unfold y; positivity
  have hx : 0 < x := by unfold x; positivity
  have hb : -2 ≤ x/y - 1 := by linarith [div_nonneg hx.le hy.le]
  have he := one_add_mul_le_pow hb n
  rw [show 1 + (x/y - 1) = x/y by ring, div_pow] at he
  have hv : 1 - x/y ≤ 2 * (B:ℝ) / x := by
    rw [show 1 - x/y = (2*(B:ℝ))/y by
      field_simp
      unfold x y
      ring]
    exact div_le_div_of_nonneg_left (by positivity) hx (by unfold x y; linarith)
  change 1 - x^n/y^n ≤ 2 * n * ((B:ℝ)/x)
  have ht := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_div_assoc (2:ℝ) _ x] at ht
  linarith

theorem share_pos (n r B : ℕ) : 0 ≤ share n r B := by unfold share; positivity

theorem ticket_embed {n q : ℕ} [NeZero q] (r B : ℕ)
    (d : Fin n → ZMod q) (hd : ∀ j, (LatticeCrypto.centeredRepr (d j)).natAbs ≤ B)
    (D : (Fin n → ZMod q) → ℝ) (hn : ∀ e, 0 ≤ D e) :
    share n r B * expectation (ProbComp.sampleIID n (UniformInterval.draw q r)) D ≤
    expectation (ProbComp.sampleIID n (UniformInterval.draw q (r+B))) (fun e ↦ D (d+e)) := by
  rw [← expectation_congr_evalDist (IntervalCover.law (q := q) (m := n) r),← expectation_congr_evalDist (IntervalCover.law (q := q) (m := n) (r+B)),
    expectation_map,expectation_map,SquaredBias.expectation_uniform_eq_sum_div,
    SquaredBias.expectation_uniform_eq_sum_div]
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image (embed r B d hd)))
    (f := fun e ↦ D (d+errors (r+B) e)) (fun _ _ _ ↦ hn _)
  rw [Finset.sum_image (inject r B d hd).injOn] at hs
  simp only [IntervalCover.translate] at hs
  unfold share
  rw [div_mul_div_comm,mul_comm (Fintype.card (Tickets n (r+B)) : ℝ),
    mul_div_mul_left _ _ (by positivity)]
  exact div_le_div_of_nonneg_right hs (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
