import FormalProof4FHE.LWE.GSWOneCircularPhaseContinuityStability
import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverCorrection

/-! # Compiling exact quadratic phases with data-dependent coefficients -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseContinuity
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open Mini.Remix (index_negligible)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open VectorOnly (useRange)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open GSWQuadraticPreimageGSW
open NativeTriangle (move)
open HelperEntropy (modulus_split)

/-! ## Quadratic forms from arbitrary combinations of the responses -/

section

variable {p d : ℕ} [NeZero p]
local notation "C" => Fin (Nat.choose d 2)
local notation "Mat" => Matrix (Fin d) (Fin (Nat.choose d 2)) (ZMod p)
local notation "Body" => Fin (Nat.choose d 2) → ZMod p
local notation "Tri" => BatchTranscript (ZMod p) d (Nat.choose d 2)
local notation "bits" s:arg => binaryEmbed (R := ZMod p) s
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Plan" => Fin (Nat.choose d 2) → Matrix (Fin d) (Fin (Nat.choose d 2)) (ZMod p)
local notation "phase" s:arg t:arg => TableShift.phase s t

def blend (R : Plan) (b : Body) : Mat :=
  of fun i c ↦ (R c *ᵥ b) i

def transform (U : Tri → Tri) (R : Tri → Plan) (Y : Tri) : Tri :=
  U Y + (blend (R Y) Y.2,0)

def value (s : Bits d) (U : Tri) (R : Plan) (A : Mat) : Body :=
  phase s U - (bits s) ᵥ* blend R ((bits s) ᵥ* A)

omit [NeZero p] in
theorem quadratic (s : Bits d) (U : Tri) (R : Plan) (A : Mat) (c : C) :
    value s U R A c = (phase s U) c -
      (bits s) ⬝ᵥ ((R c * Aᵀ) *ᵥ (bits s)) := by
  rw [value,Pi.sub_apply,← mulVec_mulVec,mulVec_transpose]
  rfl

omit [NeZero p] in
theorem residual (s : Bits d) (U : Tri → Tri) (R : Tri → Plan) (A : Mat) (f : Body) :
    let Y : Tri := (A, (bits s) ᵥ* A + f)
    value s (U Y) (R Y) A - phase s (transform U R Y) =
      (bits s) ᵥ* blend (R Y) f := by
  intro Y
  have h : blend (R Y) Y.2 = blend (R Y) ((bits s) ᵥ* A) + blend (R Y) f := by
    ext i c
    simp only [blend,of_apply,Y,mulVec_add,Pi.add_apply,Matrix.add_apply]
  simp only [value,transform,TableShift.phase,Prod.fst_add,Prod.snd_add,add_zero,h,vecMul_add]
  abel

def Short (R : Plan) (B : ℕ) := ∀ c i j, (mag (R c i j)).natAbs ≤ B

theorem error (s : Bits d) (R : Plan) (f : Body) {B L : ℕ} (hr : Short R B)
    (hf : ∀ j, (mag (f j)).natAbs ≤ L) (c : C) :
    (mag (((bits s) ᵥ* blend R f) c)).natAbs ≤ d * (d.choose 2 * (B * L)) := by
  refine HelperEntropy.inner_bound s _ _ ?_ c
  intro i a
  simp only [blend,of_apply,mulVec,dotProduct]
  refine (centeredRepr_finset_sum_natAbs_le _ _).trans ?_
  refine le_trans (b := ∑ _ : C, B*L) (Finset.sum_le_sum ?_) (by simp)
  exact fun j _ ↦ (centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul (hr a i j) (hf j))

end

/-! ## Boolean circuits with data-dependent coefficients -/

section

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Correction (multiply mulCost)
section

variable {p d : ℕ} [NeZero p]
local notation "C" => Fin (Nat.choose d 2)
local notation "Tri" => BatchTranscript (ZMod p) d (Nat.choose d 2)
local notation "Plan" => Fin (Nat.choose d 2) → Matrix (Fin d) (Fin (Nat.choose d 2)) (ZMod p)

def Work (w d a : ℕ) := (d+1) * d.choose 2 * w *
  (a + d.choose 2 * (mulCost w a 0 + adder w) + adder w)

theorem build {w a : ℕ} (hp : p = 2^w) (U : Tri → Tri) (R : Tri → Plan)
    (hu : BatchSize (batch p d (d.choose 2) w) w U a)
    (hr : ∀ c i j, Has (batch p d (d.choose 2) w) w (fun Y ↦ R Y c i j) a) :
    Builds (batch p d (d.choose 2) w) (pull (transform U R) (batch p d (d.choose 2) w))
      (Work w d a) := by
  refine bundle ⟨?_,?_⟩
  · intro i c
    have hc (j : C) := multiply hp (hr c i j) (input.body j)
    have hx := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hp _ hc Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at hx
    exact plus hp (hu.mask i c) hx
  intro c
  simp only [transform,Prod.snd_add,add_zero]
  exact (hu.body c).budget (by omega)

end

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseContinuity
