import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountHighSIS

/-! # Carries under signed SIS translations -/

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

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k

variable (B : Batch k)


open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows (index)
open Correction.Affine.Rigidity.Public.Rows.Projection (HSeed Columns Lift.Image Lift.project pack)
local notation "J" => Option (Fin N) × Fin M
local notation "U" => ZMod W
local instance unit_modulus : NeZero W := ⟨(chunk_pos k).ne'⟩


def entry (X : Batch k) (j : J) : R :=
  match j.1 with
  | none => X.2 j.2
  | some i => X.1 i j.2

def low := ZMod.castHom (chunk_dvd k) U

theorem low_val (x : R) : (low k x).val = x.val % W := by
  have h := congrArg (low k) (ZMod.natCast_zmod_val x)
  rw [map_natCast] at h
  rw [← h,ZMod.val_natCast]

def border (X : Batch k) := ∃ j : J, ∃ b : Bool,
  low k (entry k X j) = if b then -1 else 0

def rotate (X : Batch k) := replug k (X+B) X

theorem rotation_loss (P : Batch k → Prop) :
    (expectation (key s) fun X ↦ if P X then (1:ℝ) else 0) ≤
    (expectation (key s) fun X ↦ if P (rotate k B X) then (1:ℝ) else 0) + penalty k := by
  have h := permute_lower k s _ (body_inj k B) (body_near k s B)
    (fun X ↦ P (prefixCycle k B N X))
  simp only [cycle_eq] at h
  rw [penalty,add_mul,one_mul,add_comm ((N:ℝ)*_),← add_assoc]
  exact (prefix_loss k s B P N le_rfl).trans (add_le_add h le_rfl)

theorem entry_rotate (X : Batch k) (j : J) :
    entry k (rotate k B X) j = cycleLow k (entry k B j) (entry k X j) := by
  rcases j with ⟨_|i,c⟩ <;> rfl

def flatBatch (z : U) : Batch k :=
  (Matrix.of fun _ _ ↦ ↑z.val,fun _ ↦ ↑z.val)

theorem flat_low (X : Batch k) (j : J) (z : U) :
    low k (entry k (rotate k (flatBatch k z) X) j) = low k (entry k X j) + z := by
  have hv (x : R) : low k x = (↑(x.val % W) : U) := by
    rw [← low_val,ZMod.natCast_zmod_val]
  have hf : entry k (flatBatch k z) j = ↑z.val := by rcases j with ⟨_|i,c⟩ <;> rfl
  rw [entry_rotate,hf,cycleLow,splice,map_add,map_sub,map_natCast,map_natCast,
    ← hv,← hv,sub_self,zero_add,map_add,map_natCast,ZMod.natCast_zmod_val]

noncomputable def edges := ((2:ℝ) * (N+1) * M) / W

theorem border_count (X : Batch k) :
    (expectation ($ᵗ U) fun z ↦ if border k (rotate k (flatBatch k z) X) then (1:ℝ) else 0) ≤
    edges k := by
  let g : (J) × Bool → U := fun a ↦ (if a.2 then -1 else 0) - low k (entry k X a.1)
  have hs : (Finset.univ.filter fun z ↦ border k (rotate k (flatBatch k z) X)) ⊆
      Finset.univ.image g := by
    intro z hz
    obtain ⟨j,b,h⟩ := (Finset.mem_filter.mp hz).2
    rw [flat_low] at h
    refine Finset.mem_image.mpr ⟨(j,b),Finset.mem_univ _,?_⟩
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using h.symm)
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one,ZMod.card,edges]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (Nat.cast_le.mpr ((Finset.card_le_card hs).trans Finset.card_image_le)) ?_
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  exact le_of_eq (by ring)


theorem border_bound :
    (expectation (key s) fun X ↦ if border k X then (1:ℝ) else 0) ≤
      edges k + penalty k := by
  let F := fun z : U ↦ expectation (key s) fun X ↦
    if border k (rotate k (flatBatch k z) X) then (1:ℝ) else 0
  let a := expectation (key s) fun X ↦ if border k X then (1:ℝ) else 0
  have h : a ≤ expectation ($ᵗ U) F + penalty k := by
    rw [← expectation_const ($ᵗ U) a,← expectation_const ($ᵗ U) (penalty k),
      ← expectation_add]
    apply Span.mono_E
    intro z
    exact rotation_loss k s (flatBatch k z) (border k)
  apply h.trans
  refine add_le_add ?_ le_rfl
  unfold F
  rw [swap ($ᵗ U),← expectation_const (key s) (edges k)]
  exact Span.mono_E _ (border_count k)

theorem edges_small : negligible (fun j ↦ ENNReal.ofReal (edges j)) := by
  have h := scaled (2*(Tangent.Clique.Direct.Flip.Original.size+1)*rowPolynomial)
    DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_eventuallyLE ?_ h
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  apply ENNReal.ofReal_le_ofReal
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_add,Polynomial.eval_one,
    Tangent.Clique.Direct.Flip.Original.size_eq,rowPolynomial_eval,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_add,Nat.cast_one,edges,GSWOneCircular.weight,Nat.cast_pow,one_mul,inv_pow,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  unfold scale
  have : j + 2 * (j+1) ≤ (j+1)^2 := by nlinarith
  omega

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
