import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeTradeoff

/-! # Security from a bounded-rank extension of the paired success event -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection

theorem economical_paired (f : Guess k) (B : Polynomial ℕ) (hf : Fits k f (B.eval k))
    (h : ∀ u, ∃ J, Economical k f u J ∧ Extends k f u J) :
    paired k (rightAnswer k f) ≤ Real.sqrt ((1/2:ℝ)^k) + peak k ((feedPoly+B).eval k) := by
  let a := Real.sqrt ((1/2:ℝ)^k) + peak k ((feedPoly+B).eval k)
  have he : contextMean k (fun _ ↦ a) = a := by
    simp only [contextMean,average,expectation_const]
  refine le_trans ?_ he.le
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  apply Span.mono_E
  intro s
  obtain ⟨J,hj,hx⟩ := h (H,E,e,s)
  exact (extends_bound k f (H,E,e,s) J hj.1 hx).trans
    (economical_bound k f _ J hj B hf)

theorem fresh_of_paired (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j))
    (hp : negligible (fun j ↦ ENNReal.ofReal (paired j (rightAnswer j (F j))))) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  have h := paired_decay _ (fun j H E e C s ↦ by unfold rightAnswer; split <;> norm_num) hp
  simp_rw [baseline_eq] at h
  refine negligible_of_le ?_ (negligible_ofReal_add (recover_transfer hl B F hf) h)
  intro j
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_abs_self _))

theorem fresh_of_extension (hl : Hard depth) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j))
    (h : ∀ j u, ∃ J, Economical j (F j) u J ∧ Extends j (F j) u J) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  have hd : Hard size := Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Suffix.raise
    depth_size Tangent.Clique.Direct.Reorder.Block.fits hl
  have hn : negligible (fun j ↦ ENNReal.ofReal (Real.sqrt ((1/2:ℝ)^j))) := by
    apply SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _)
    refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
    intro j
    rw [Real.sq_sqrt (by positivity)]
  exact fresh_of_paired hd B F hf (negligible_of_le
    (fun j ↦ ENNReal.ofReal_le_ofReal (economical_paired j _ B (hf j) (h j)))
    (negligible_ofReal_add hn (peak_small hl (feedPoly+B))))

theorem fresh_of_protocol (hl : Hard depth) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j))
    (hm : ∀ j u, ∃ J d b, BitPanel j J ∧ Sound j (F j) u J ∧ Extends j (F j) u J ∧
      Communicates j d J ∧ Multiplicity j (F j) u J (2^b) ∧ d + b + j ≤ dimension j) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  apply fresh_of_extension hl B F hf
  intro j u
  obtain ⟨J,d,b,hj,hs,hx,hc,ha,hd⟩ := hm j u
  refine ⟨J,⟨hj,hs,2^b,ha,?_⟩,hx⟩
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (protocol_rank j hc))).trans ?_
  rw [← pow_add,← pow_add]
  simpa only [Secret,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    Nat.pow_le_pow_right (by decide : 0 < 2) hd

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
