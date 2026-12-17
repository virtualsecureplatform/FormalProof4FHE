import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeIncidence

/-! # Average real rank of the successful planted pairs -/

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

noncomputable def exactPanel (f : Guess k) (u : Context k) : Panel k := fun C t ↦
  if t ∈ alternatives k u.2.2.2 C ∧ evaluateAt k f u u.2.2.2 C = u.2.2.2 ∧
    evaluateAt k f u t C = t then 1 else 0

theorem exact_bit (f : Guess k) (u : Context k) : BitPanel k (exactPanel k f u) := by
  intro C t
  unfold exactPanel
  split <;> simp

theorem exact_support (f : Guess k) (u : Context k) :
    SupportedOn k u.2.2.2 (exactPanel k f u) := by
  intro C t h
  unfold exactPanel at h
  split at h
  next he => exact he.1
  norm_num at h

theorem exact_extension (f : Guess k) (u : Context k) :
    Extends k f u (exactPanel k f u) := by
  intro C t h he ha hb
  exact ite_eq_left ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,he⟩,ha,hb⟩

theorem exact_unique (f : Guess k) (u : Context k) :
    Multiplicity k f u (exactPanel k f u) 1 := by
  intro C b
  apply Finset.card_le_one.mpr
  have he (t) (ht : t ∈ (acceptedSet k (exactPanel k f u) C).filter
      (fun t ↦ evaluateAt k f u t C = b)) : t = b := by
    obtain ⟨h,hb⟩ := Finset.mem_filter.mp ht
    have hh := (Finset.mem_filter.mp h).2
    unfold exactPanel at hh
    split at hh
    next hv => exact hv.2.2.symm.trans hb
    norm_num at hh
  intro t ht v hv
  exact (he _ ht).trans (he _ hv).symm

noncomputable def rankFraction (f : Guess k) :=
  contextMean k fun u ↦ (panelRank k (exactPanel k f u) : ℝ) / Dcard

theorem mean_rank_bound (f : Guess k) :
    paired k (rightAnswer k f) ≤ 4 * rankFraction k f := by
  unfold rankFraction contextMean average paired twins
  simp only [average,← expectation_const_mul]
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  apply Span.mono_E
  intro s
  let u : Context k := (H,E,e,s)
  exact (extends_bound k f u _ (exact_bit k f u) (exact_extension k f u)).trans
    (planted_fraction k _ _ (exact_bit k f u) (exact_support k f u))

theorem fresh_of_mean_rank (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j))
    (hr : negligible (fun j ↦ ENNReal.ofReal (rankFraction j (F j)))) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  apply fresh_of_paired hl B F hf
  have hh := negligible_ofReal_add hr hr
  refine negligible_of_le ?_ (negligible_ofReal_add hh hh)
  intro j
  exact ENNReal.ofReal_le_ofReal ((mean_rank_bound j _).trans_eq (by ring))

theorem exact_protocol_small (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j))
    (hc : ∀ j u, ∃ d, Communicates j d (exactPanel j (F j) u) ∧ d + j ≤ dimension j) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  apply fresh_of_mean_rank hl B F hf
  refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
  intro j
  apply ENNReal.ofReal_le_ofReal
  refine (le_abs_self _).trans (context_bound j _ _ ?_)
  intro u
  obtain ⟨d,hd,hh⟩ := hc j u
  rw [abs_of_nonneg (by positivity),div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  have h := (Nat.mul_le_mul_right (2^j) (protocol_rank j hd)).trans
    (show 2^d * 2^j ≤ Fintype.card (Secret j) by
      rw [← pow_add]
      simpa only [Secret,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using
        Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  exact_mod_cast h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
