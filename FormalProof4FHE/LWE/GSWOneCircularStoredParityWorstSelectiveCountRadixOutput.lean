import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixLinear

/-! # The image of a secret-indexed response on a fixed linear input -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic



open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

variable (G : Response k)


def outputSet (x : View k) : Finset (Secret k) := Finset.univ.image (fun s ↦ G s x)

def Limited : Prop := ∀ x, (outputSet k G x).card * 2^(charge k + k) ≤ 2^N

theorem packed_point (h : Limited k G) (C : Seed k) (X : Record k → View k) :
    (expectation secrets fun s ↦ if G s (X (counts k C s)) = s then (1:ℝ) else 0) ≤
      (1/2:ℝ)^k := by
  let p := fun s ↦ G s (X (counts k C s))
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ
    (fun b ↦ (outputSet k G (X b)).card) Finset.univ_nonempty
  refine range_success k p k ?_
  have hb := union_range k p (fun s b ↦ G s (X b))
    (fun t ↦ ⟨counts k C t,rfl⟩) (outputSet k G (X u)).card
    (fun b ↦ hu b (Finset.mem_univ _))
  refine (Nat.mul_le_mul_right _ (hb.trans (Nat.mul_le_mul_right _ (record_card k)))).trans ?_
  rw [Nat.mul_comm (2^_),Nat.mul_assoc,← pow_add]
  exact h (X u)


theorem packed_bound (h : Limited k G) : packedRate k G ≤ (1/2:ℝ)^k := by
  have he (A B : AType) : mix k allCols A B = A := by ext; simp [mix]
  have hb (a b : Body k) : joinBody k allCols a b = a := by ext; simp [joinBody]
  simp only [packedRate,compressed,he,hb,Affine.Lossy.check,PartialSearch.event,
    probOutput_pure,apply_ite ENNReal.toReal,ENNReal.toReal_one,ENNReal.toReal_zero,
    true_eq_decide_iff,strip_save,expectation_const,counts_eq]
  conv_rhs => rw [← expectation_const ($ᵗ HType) ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro H
  conv_rhs => rw [← expectation_const (seeds k) ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro C
  conv_rhs => rw [← expectation_const Z ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro E
  rw [swap secrets,← expectation_const err ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro e
  exact packed_point k G h C (fun u ↦ save (embedRows k C * H + E,liftRecord k u ᵥ* H + e))

theorem linear_secure (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Response j)
    (hf : ∀ j s, Fits j (F j s) (B.eval j)) (h : ∀ᶠ j in Filter.atTop, Limited j (F j)) :
    negligible (fun j ↦ ENNReal.ofReal (linearRate j (F j))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (linear_transfer hl B F hf)
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [h] with j hj
  exact ENNReal.ofReal_le_ofReal ((sub_le_iff_le_add.mp (le_abs_self _)).trans
    (add_le_add le_rfl (packed_bound j (F j) hj)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
