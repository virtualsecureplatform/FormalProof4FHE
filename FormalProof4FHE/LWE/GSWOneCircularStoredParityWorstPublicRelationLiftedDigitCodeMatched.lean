import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeOneOpening

/-! # Predicting the second answer from one opening and the public matrix -/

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



abbrev Candidates (r : ℕ) := Secret k → Fin (r+1) → Finder k
variable {r : ℕ}

noncomputable def matched (f : Guess k) (H : HType) (E : AType) (e : Body k)
    (G : Candidates k r) (C : CType) (s t : Secret k) : ℝ :=
  if ∃ i, G s i C = predict k f H E e t C then checkPair k f H E e C s t else 0

def optionsFor (f : Guess k) (H : HType) (E : AType) (e : Body k)
    (G : Candidates k r) : Options k r :=
  fun s i ↦ Disclosure.Selective.extract k (predict k f H E e s) (G s i)

theorem matched_le (f : Guess k) (H : HType) (E : AType) (e : Body k)
    (G : Candidates k r) (C : CType) (s t : Secret k) (he : imageOf k C s = imageOf k C t) :
    matched k f H E e G C s t ≤ found k (optionsFor k f H E e G) C s := by
  have hn : 0 ≤ found k (optionsFor k f H E e G) C s := by unfold found; split <;> norm_num
  unfold matched
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    simp only [checkPair]
    split
    next hv =>
      have hb : Accept k (C,imageOf k C s) (G s i C) (predict k f H E e s C) := by
        rw [hi,predict_query,predict_query,← he]
        exact ⟨hv.2.1,hv.1,hv.2.2.symm⟩
      obtain ⟨hz,hs,hm⟩ := accept_sis k _ _ _ hb
      have ho : relationOK k (optionsFor k f H E e G s i) C := by
        refine ⟨hz,hm,?_⟩
        intro j
        have hu : (LatticeCrypto.centeredRepr (1:R)).natAbs ≤ wideRadius k := by
          have hh := TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := modulus k) 1
          rw [Nat.cast_one] at hh
          exact hh.trans (Nat.succ_le_of_lt (by unfold wideRadius GSWOneCircular.weight radius; positivity))
        have hx : (LatticeCrypto.centeredRepr (0:R)).natAbs ≤ wideRadius k := by
          simpa using (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
            (Nat.zero_le (wideRadius k))
        change (LatticeCrypto.centeredRepr ((binaryEmbed (G s i C) -
          binaryEmbed (predict k f H E e s C) : Fin N → R) j)).natAbs ≤ _
        rcases hs j with h|h|h <;> rw [h] <;>
          first | exact hx | exact hu | rw [LatticeCrypto.centeredRepr_natAbs_neg]; exact hu
      unfold found
      rw [ite_eq_left (show ∃ l, relationOK k (optionsFor k f H E e G s l) C from ⟨i,ho⟩)]
    exact hn
  exact hn

abbrev Strategies (r : ℕ) := HType → AType → Body k → Candidates k r

noncomputable def matchRate (f : Guess k) (G : Strategies k r) :=
  average k fun H E e ↦ expectation secrets fun s ↦ expectation secrets fun t ↦
    if s = t then 0 else expectation ($ᵗ CType) fun C ↦
      matched k f H E e (G H E e) (plant k s t C) s t

theorem fix_coins (f : Guess k) (G : Strategies k r) :
    ∃ H E e, matchRate k f G ≤ firstMean k
      (found k (optionsFor k f H E e (G H E e))) := by
  obtain ⟨⟨H,E,e⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun u : HType × AType × Body k ↦ firstMean k
      (found k (optionsFor k f u.1 u.2.1 u.2.2 (G u.1 u.2.1 u.2.2)))) Finset.univ_nonempty
  refine ⟨H,E,e,?_⟩
  let b := firstMean k (found k (optionsFor k f H E e (G H E e)))
  have hb : average k (fun _ _ _ ↦ b) = b := by simp only [average,expectation_const]
  refine le_trans ?_ hb.le
  apply Span.mono_E
  intro A
  apply Span.mono_E
  intro B
  apply Span.mono_E
  intro x
  refine le_trans ?_ (hm (A,B,x) (Finset.mem_univ _))
  apply Span.mono_E
  intro s
  apply Span.mono_E
  intro t
  by_cases h : s = t
  · simp [h]
  rw [ite_eq_right h,ite_eq_right h]
  exact Span.mono_E _ fun C ↦ matched_le k f A B x _ _ s t (plant_eq k s t h C)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
