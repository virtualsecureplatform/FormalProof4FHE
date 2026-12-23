import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixBallGates

/-! # Approximate recovery with a secret-dependent choice of quadratic corrections -/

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

open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (s : Secret k) (C : Seed k) (m : ℕ)
variable (G : Secret k → Response k)

open IntervalCover.Circuit.Gates.Validation (interval select)
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
open Fragile (distance)
local notation "w" => width k
variable (d : ℕ)

variable (J : Secret k → Finset (Secret k))

def ballSize := (Finset.univ.filter fun T : Groups N ↦ T.card ≤ d).card

theorem ball_pos : 0 < ballSize k d := by
  exact Finset.card_pos.mpr ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩⟩

theorem ball_card (y : Secret k) :
    (Finset.univ.filter fun t ↦ distance k y t ≤ d).card ≤ ballSize k d := by
  let flip := fun t : Secret k ↦ Finset.univ.filter fun i ↦ y i ≠ t i
  have hi : Function.Injective flip := by
    intro t u h
    funext i
    have he : i ∈ flip t ↔ i ∈ flip u := by rw [h]
    clear h
    cases hy : y i <;> cases ht : t i <;> cases hu : u i <;>
      simp_all [flip]
  rw [← Finset.card_image_of_injective _ hi]
  apply Finset.card_le_card
  intro T h
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ht).2⟩

def ballFamily (t : Secret k) : Response k := tangentFamily k (ballAnswer k f t d)

theorem ball_lists (hk : 2 * N < modulus k) :
    listBound k (ballSize k d) (ballFamily k f d) := by
  intro u v
  refine le_trans (Finset.card_le_card ?_) (ball_card k d (tangentFamily k f u v))
  intro t ht
  have he := (Finset.mem_filter.mp ht).2
  unfold ballFamily tangentFamily Correction.shifted at he
  rw [ball_answer,ball_exact k t d hk] at he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩

def skewView (A : Table k) (e : Body k) (u : Secret k) :=
  save (A,binaryEmbed s ᵥ* A + e + (Affine.applyShift k (Affine.tangent k u) s).2)

theorem ball_linear (hk : 2 * N < modulus k) (u : Secret k) :
    linearAt k (ballFamily k f d s u) s =
    expectation ($ᵗ AType) fun A ↦ expectation err fun e ↦
      if distance k (f (skewView k s A e u)) s ≤ d then (1:ℝ) else 0 := by
  rw [ballFamily,tangentFamily,affine_rate,phaseRate]
  simp only [ball_answer,ball_exact k s d hk,skewView]
  rfl

noncomputable def closeCount (A : Table k) (e : Body k) :=
  ((J s).filter fun u ↦ distance k (f (skewView k s A e u)) s ≤ d).card

noncomputable def closeRate :=
  expectation secrets fun t ↦ expectation ($ᵗ AType) fun A ↦ expectation err fun e ↦
    (closeCount k f t d J A e : ℝ) / ((J t).card : ℝ)

theorem close_eq (hk : 2 * N < modulus k) :
    closeRate k f d J = listRate k (ballFamily k f d) J := by
  unfold closeRate listRate listAt closeCount
  apply congrArg (expectation _)
  funext t
  simp_rw [ball_linear k f t d hk]
  have he (A : Table k) (e : Body k) :
      (((J t).filter fun u ↦ distance k (f (skewView k t A e u)) t ≤ d).card : ℝ) =
        ∑ u ∈ J t, if distance k (f (skewView k t A e u)) t ≤ d then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp_rw [he]
  unfold expectation
  simp only [← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (s := J t)]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.sum_comm (s := J t)]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
