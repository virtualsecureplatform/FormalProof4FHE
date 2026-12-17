import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotCertified

/-! # Counting successful secret guesses on compressed inputs -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

open FormalProof4FHE.BlockBinary

def countView (H : HType) (C : Seed k) (E : AType) (e : Body k) (b : Record k) :=
  save (embedRows k C * H + E,liftRecord k b ᵥ* H + e)

noncomputable def baseMean (J : Secret k → View k → ℝ) :=
  expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun C ↦
    expectation Z fun E ↦ expectation err fun e ↦ expectation secrets fun s ↦
      J s (countView k H C E e (counts k C s))

set_option maxHeartbeats 800000 in
theorem packed_mean (G : Response k) :
    packedRate k G = baseMean k (fun s v ↦ if G s v = s then 1 else 0) := by
  have he (A B : AType) : Disclosure.Selective.mix k allCols A B = A := by ext; simp [Disclosure.Selective.mix]
  have hb (a b : Body k) : joinBody k allCols a b = a := by ext; simp [joinBody]
  simp only [packedRate,compressed,he,hb,Affine.Lossy.check,PartialSearch.event,
    probOutput_pure,apply_ite ENNReal.toReal,ENNReal.toReal_one,ENNReal.toReal_zero,
    true_eq_decide_iff,strip_save,expectation_const,counts_eq]
  simp_rw [swap secrets err]
  rfl

noncomputable def threshold := Dcard / ((2:ℝ)^Counts.charge k * 2^k)

theorem base_light (J : Secret k → View k → ℝ) (hn : ∀ s v, 0 ≤ J s v)
    (hj : ∀ v, ∑ s, J s v ≤ threshold k) : baseMean k J ≤ (1/2:ℝ)^k := by
  unfold baseMean
  conv_rhs => rw [← expectation_const ($ᵗ HType) ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro H
  conv_rhs => rw [← expectation_const (seeds k) ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro C
  conv_rhs => rw [← expectation_const Z ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro E
  conv_rhs => rw [← expectation_const err ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro e
  let X := countView k H C E e
  have ht : 0 ≤ threshold k := by unfold threshold; positivity
  have hc : (Fintype.card (Record k) : ℝ) ≤ (2:ℝ)^Counts.charge k := by exact_mod_cast record_card k
  rw [SquaredBias.expectation_uniform_eq_sum_div]
  apply (div_le_iff₀ (by positivity : 0 < Dcard)).mpr
  calc
    _ ≤ ∑ s, ∑ b : Record k, J s (X b) :=
      Finset.sum_le_sum fun s _ ↦ Finset.single_le_sum (f := fun b ↦ J s (X b))
        (fun b _ ↦ hn s (X b)) (Finset.mem_univ (counts k C s))
    _ ≤ ∑ _b : Record k, threshold k := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun b _ ↦ hj (X b)
    _ ≤ (2:ℝ)^Counts.charge k * threshold k := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc ht
    _ = _ := by rw [threshold,div_pow,one_pow]; field_simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
