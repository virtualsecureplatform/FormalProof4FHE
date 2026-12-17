import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileBalanced

/-! # Balanced hidden signs on the corrected fresh view -/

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


local notation "H" => HalfAt r k
local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

def freshJoint := do
  let s ← $ᵗ Secret k
  let X ← fixedKey s
  return (s,X)

def hiddenBits (s : Secret k) := ((Restriction.join e Bool).symm s).1

variable (u : View k → Bool)
local notation "obs" => (fun v ↦ pure (u v) : ViewObserver k)

theorem normalized (Z : Batch k) (s : Bits (r k)) (t : H) :
    atShift k e obs Z t s = atShift k e obs Z (0,phaseAt t s) s := by
  have h := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.normalize
    g PP obs e (fresh k) Z t s
  unfold sensitivity at h
  unfold atShift
  linarith only [h]

theorem response_law (a : Secret k) (b : Bits (N - r k)) (s : Bits (r k)) :
    let t := Restriction.join e Bool (s,b)
    expectation (fixedKey t) (fun X ↦ if u (save (revise k e a t X)) then (1:ℝ) else 0) =
      𝔼 B, atShift k e obs (exterior g PP e b B) (tangent k e a) s := by
  let t := Restriction.join e Bool (s,b)
  let D : ViewObserver k := fun v ↦ obs (save (revise k e a t
    (readView g (maskingView g v))))
  have hh := face_law k e b s D
  have he (B : Masks (modulus k) (N - r k) M) :
      onHalf g PP D e (pad e (Worst.internal k e s) + exterior g PP e b B) =
      onHalf g PP (obs) e (pad e (0,phaseAt (tangent k e a) s) + exterior g PP e b B) := by
    funext x
    simp only [onHalf,Tangent.Clique.Direct.Reorder.Block.Fixed.shifted,liftObserver,D,
      readView_storeTranscript]
    apply congrArg (obs)
    apply congrArg (fun X ↦ save X)
    refine Prod.ext rfl ?_
    simp only [revise,Prod.snd_add,pad,Worst.internal,← linearize k e a s b,t,
      Restriction.internal]
    abel
  simp_rw [he] at hh
  simp_rw [normalized k e u _ s (tangent k e a)]
  refine Eq.trans ?_ hh
  rw [Extrapolate.score,PartialSearch.event]
  apply congrArg (expectation _)
  funext X
  simp only [D,liftObserver,probOutput_pure,t,readView_storeTranscript]
  by_cases hx : u (save (revise k e a (Restriction.join e Bool (s,b)) X)) = true <;>
    simp [hx,eq_comm]


theorem correlation {ε : ℝ} (h : ∀ Z (t : H), (𝔼 s, |diff k obs e Z t s|) ≤ ε)
    (a : Secret k) (w : Bits (r k) → ℝ) (hw : ∀ s, |w s| = 1) (hz : (𝔼 s, w s) = 0) :
    |expectation (freshJoint k) (fun x ↦ w (hiddenBits k e x.1) *
      (if u (save (revise k e a x.1 x.2)) then (1:ℝ) else -1))| ≤
      2 * (ε + ε) := by
  let R' := fun t : Secret k ↦ expectation (fixedKey t) (fun X ↦
    if u (save (revise k e a t X)) then (1:ℝ) else 0)
  have ha (s : Bits (r k)) (b : Bits (N-r k)) :
      R' (Restriction.join e Bool (s,b)) =
        𝔼 B, atShift k e obs (exterior g PP e b B) (tangent k e a) s :=
    response_law k e u a b s
  have hv (t : Secret k) :
      (expectation (fixedKey t) fun X ↦ if u (save (revise k e a t X)) then (1:ℝ) else -1) =
        2 * R' t - 1 := by
    unfold R'
    rw [← expectation_const_mul]
    rw [sub_eq_add_neg]
    conv_rhs => rhs; rw [← expectation_const (fixedKey t) (-1:ℝ)]
    rw [← expectation_add]
    apply congrArg (expectation _)
    funext X
    split <;> norm_num
  simp only [freshJoint,Span.bind_E,expectation_pure,expectation_const_mul,hv]
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  let L := fun t ↦ w (hiddenBits k e t) * (2 * R' t - 1)
  change |𝔼 t, L t| ≤ _
  rw [← Fintype.expect_equiv (Restriction.join e Bool)
    (fun p ↦ L (Restriction.join e Bool p)) L (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro b _
  simp only [L,hiddenBits,Equiv.symm_apply_apply,ha,mul_sub,mul_one,
    Finset.expect_sub_distrib,hz,sub_zero,mul_left_comm (w _) (2:ℝ),← Finset.mul_expect]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp_rw [Finset.mul_expect]
  rw [Finset.expect_comm]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun B _ ↦ balanced_bound k e obs _ (h _) _ w hw hz)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
