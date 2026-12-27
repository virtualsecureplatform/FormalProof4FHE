import FormalProof4FHE.LWE.GSWOneCircularSelectedMaskComparison

/-! # One changed mask digit per group -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SelectedMask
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

section

open scoped Topology
open BlockChoice (Draw secret place)

variable (r : ℕ → ℕ)

/-- Cap only to keep the construction defined at every parameter. -/
def rows (k : ℕ) := min (r k) (k+1)

theorem room (k : ℕ) : rows r k * (k+1) ≤ dimension k := by
  refine (Nat.mul_le_mul_right _ (min_le_right (r k) (k+1))).trans ?_
  rw [← sq]
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (PrecisionGates.twoWidths_fits k)

abbrev Indices (k : ℕ) := Draw (rows r k) (k+1)

def pattern (k : ℕ) : Indices r k → Bits (dimension k) := secret (place (room r k))

theorem chosen (k : ℕ) (x : Indices r k) :
    (Finset.univ.filter fun i ↦ pattern r k x i = true).card = rows r k := by
  have he : (Finset.univ.filter fun i ↦ pattern r k x i = true) =
      BlockChoice.support (place (room r k)) x := by
    ext
    simp [pattern,secret,SparseFlip.indicator]
  rw [he,BlockChoice.size]

theorem injective (k : ℕ) : Function.Injective (pattern r k) := by
  intro x y h
  funext i
  have ht := congrFun h (place (room r k) (i,y i))
  simp only [pattern,BlockChoice.inside] at ht
  simpa using ht

theorem collision (k : ℕ) :
    SelectedOrbit.collision k (pattern r k) = 1 / ((k+1:ℕ) : ℝ)^(rows r k) := by
  rw [SelectedOrbit.injected _ _ (injective r k),BlockChoice.volume,Nat.cast_pow]

theorem growing (h : Tendsto r atTop atTop) : Tendsto (rows r) atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [h.eventually (eventually_ge_atTop b),eventually_ge_atTop b] with i hi h₁
  exact le_min hi (Nat.le_succ_of_le h₁)

theorem sparse (h : Tendsto r atTop atTop) : SelectedOrbit.Sparse (pattern r) := by
  unfold SelectedOrbit.Sparse
  simp_rw [collision]
  rw [negligible_ofReal_iff (fun _ ↦ by positivity)]
  intro b
  have ht : Tendsto (fun i : ℕ ↦ (i:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun i ↦ by positivity) ?_ ht
  filter_upwards [(growing r h).eventually (eventually_ge_atTop (b+1)),
    eventually_ge_atTop 1] with i hi hp
  have he : i^b * i ≤ (i+1)^rows r i := by
    rw [← pow_succ]
    exact (Nat.pow_le_pow_left (Nat.le_succ i) _).trans
      (Nat.pow_le_pow_right (by omega) hi)
  change (i:ℝ)^b * (1 / ((i+1:ℕ) : ℝ)^rows r i) ≤ (i:ℝ)⁻¹
  rw [← mul_div_assoc,mul_one,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast he

theorem original (hl : Hard dimension) (h : Tendsto r atTop atTop) :
    Circular ↔ Secure (pattern r) key :=
  circular_iff _ hl (sparse r h)

theorem ordinary (hl : Hard dimension) (h : Tendsto r atTop atTop) :
    Secure (pattern r) (fun i ↦ actual i 0) :=
  zero_secure _ hl (sparse r h)

end

end FormalProof4FHE.LWE.GSWOneCircular.SelectedMask
