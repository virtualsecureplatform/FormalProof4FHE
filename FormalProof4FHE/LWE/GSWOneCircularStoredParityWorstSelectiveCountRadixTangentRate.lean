import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixAbundance

/-! # Recovery rates for genuine and tangent phases -/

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


variable (s : Secret k)

open Tangent.Clique Interaction

def tangentFamily : Response k := fun u ↦
  Correction.shifted k f (-(Affine.tangent k u).1,(Affine.tangent k u).2)

theorem tangent_fits (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) (u : Secret k) :
    Fits k (tangentFamily k f u) ((queryPoly B).eval k) := by
  intro i
  rw [query_eval]
  exact (translate (native k) (publicSamples k) (show modulus k = 2^width k by
    unfold modulus; rfl) (fun x ↦ f x i) (hf i)
    (-(Affine.tangent k u).1,(Affine.tangent k u).2)).budget (Nat.le_succ _)

noncomputable def phaseRate (b : Body k) :=
  expectation ($ᵗ AType) fun A ↦ expectation err fun e ↦
    if f (save (A,binaryEmbed s ᵥ* A + e + b)) = s then (1:ℝ) else 0

theorem affine_rate (z : Batch k) :
    linearAt k (Correction.shifted k f (-z.1,z.2)) s =
      phaseRate k f s (Affine.applyShift k z s).2 := by
  unfold linearAt phaseRate
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  symm
  refine congrArg (fun x : ℝ ↦ x / _) ?_
  refine Fintype.sum_equiv (Equiv.addRight z.1) _ _ fun A ↦ ?_
  apply congrArg (expectation _)
  funext e
  simp only [Correction.shifted,unpack,readView_storeTranscript,Prod.mk_add_mk,
    Equiv.coe_addRight,add_neg_cancel_right,vecMul_add,Affine.applyShift]
  simp only [add_assoc,add_left_comm e (vecMul _ z.1)]

noncomputable def genuineRate := phaseRate k f s (sig s)

theorem genuine_linear : genuineRate k f s = linearAt k (putSignal k f s) s := by
  simp only [genuineRate,phaseRate,linearAt,put_save]

theorem genuine_average (F : ∀ j, Guess j) :
    (expectation secrets fun t ↦ genuineRate k (F k) t) = wins k (F k) := by
  simp_rw [genuine_linear]
  rw [← linear_average,native_linear]

noncomputable def mismatchRate (T : Groups N) :=
  phaseRate k f s (Tangent.Clique.Direct.signal (native k) (publicSamples k) s T)

theorem mismatch_linear (T : Groups N) :
    linearAt k (tangentFamily k f (guessAt s T)) s = mismatchRate k f s T := by
  rw [tangentFamily,affine_rate,Affine.mismatch]
  rfl

noncomputable def alternatives (a : ℝ) :=
  Finset.univ.filter fun T : Groups N ↦ a ≤ mismatchRate k f s T

theorem alternatives_count (a : ℝ) :
    (alternatives k f s a).card = (Finset.univ.filter fun u ↦
      a ≤ linearAt k (tangentFamily k f u) s).card := by
  rw [← Finset.card_image_of_injective (alternatives k f s a) (guessAt s).injective]
  apply congrArg Finset.card
  ext u
  obtain ⟨T,rfl⟩ := (guessAt s).surjective u
  simp [alternatives,mismatch_linear]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
