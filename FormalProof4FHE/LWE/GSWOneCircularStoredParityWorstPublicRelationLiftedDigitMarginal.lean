import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitOpenings

/-! # The marginal law of a public opening -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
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

open Correction.Affine.Lossy (noise flood negligible_noise)
local notation "slope" => Prod.fst (Correction.Affine.genuine k)

open Correction.Affine.Rigidity.Public
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open IntervalCover.Circuit.Gates.Validation
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (BatchSize)
attribute [local instance] response_dim

noncomputable def localMean (C : Seed k) (F : Secret k → ℝ) (u : Record k) :=
  (∑ s ∈ bucket k C u, F s) / population k C u

theorem local_mean (C : Seed k) (F : Secret k → ℝ) :
    (expectation secrets fun s ↦ localMean k C F (counts k C s)) = expectation secrets F := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  congr 1
  have hm : ∀ s ∈ Finset.univ, counts k C s ∈ Finset.univ := fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to (g := counts k C) hm]
  conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to (g := counts k C) hm]
  apply Finset.sum_congr rfl
  intro u _
  trans ∑ _s ∈ bucket k C u, localMean k C F u
  · exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
  by_cases h : (bucket k C u).Nonempty
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_div_cancel₀ _ (show population k C u ≠ 0 from
      (Nat.cast_pos.mpr (Finset.card_pos.mpr h)).ne')
  change _ = ∑ s ∈ bucket k C u, F s
  simp [Finset.not_nonempty_iff_eq_empty.mp h]

noncomputable def accepted (f : Guess k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (s : Secret k) : ℝ :=
  if opens k f (drawBatch k H C E s e) then 1 else 0

theorem first_marginal (f g : Guess k) (H : HType) (C : Seed k) (E : AType) (e : Body k) :
    (expectation secrets fun s ↦ withinRecord k f g H C E e (counts k C s)) ≤
      expectation secrets (accepted k f H C E e) := by
  rw [← local_mean k C (accepted k f H C E e)]
  apply Span.mono_E
  intro s
  let u := counts k C s
  have hp : 0 < population k C u := population_pos k C s
  change withinRecord k f g H C E e u ≤ localMean k C (accepted k f H C E e) u
  unfold withinRecord localMean
  rw [pow_two]
  conv_rhs => rw [← mul_div_mul_right _ _ hp.ne',Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ (mul_nonneg hp.le hp.le)
  apply Finset.sum_le_sum
  intro t _
  have he : accepted k f H C E e t * population k C u =
      ∑ _r ∈ bucket k C u, accepted k f H C E e t := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]; rfl
  rw [he]
  apply Finset.sum_le_sum
  intro r _
  unfold accepted
  split
  next h => rw [ite_eq_left h.1]
  split <;> norm_num

noncomputable def openPair (f g : Guess k) :=
  expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun C ↦
    expectation Z fun E ↦ expectation err fun e ↦
      expectation secrets fun s ↦ withinRecord k f g H C E e (counts k C s)

theorem double_le_openPair (G : Algorithm k) :
    doubleRate k G ≤ openPair k (reader k G) (reader k G) := by
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro C
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  exact Span.mono_E _ fun s ↦ pair_le_public k G H C E e _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
