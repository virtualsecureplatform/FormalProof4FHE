import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitSplit

/-! # Equivalence with ternary SIS on an exactly uniform matrix using two correlated observations -/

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

open TFHE.NoiseBounds LatticeCrypto
local notation "D" => scale k
local notation "Mat" => Matrix (Fin D) (Fin N) R
local notation "Vec" => Fin N → R
local notation "DD" => Fin (size k)

open Correction.Affine.Rigidity.Public.Rows.Projection.Dual (mag half close)
open LeftoverHash
local notation "χ" => RecursiveQuadraticParameters.narrow k
local notation "challenge" => binary D N χ
local notation "boundN" => N * narrowPrecision k
local notation "In" => Mat × Vec
local notation "inputsN" => batch (modulus k) D N W


open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open Tangent.Clique.Direct.Flip.Original (size_eq)

open Disclosure.Selective (codeWires feedPoly extractPoly decodeAt)
local notation "liftBits" => fun A : Mat ↦ embedRows k (bits k A)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "Ct" => Matrix (Fin N) DD R

theorem split_upper (f g : Guess k) :
    splitRate k f g ≤ packedRate k (aligned k f) + badRate k f := by
  rw [split_mean,← exact_average]
  simp only [oneView,badRate,← expectation_add]
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro C
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  refine le_trans (split_marginal k f g H C E e) ?_
  apply Span.mono_E
  intro s
  simp only [hitsTarget,exactAnswer,bad,output]
  split_ifs <;> first | norm_num; done | grind

theorem split_secure (hl : Hard scale) (hc : Circular) (B : Polynomial ℕ)
    (F G : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (splitRate j (F j) (G j))) := by
  have hn := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits (at_size hl)
  have hp : negligible (fun j ↦ ENNReal.ofReal (packedRate j (aligned j (F j)))) := by
    refine negligible_of_le ?_ (negligible_ofReal_add (transfer (at_size hl) B F hf)
      ((circular_iff_oneWay hn).mp hc B F hf))
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (le_abs_self _)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (split_upper j _ _))
    (negligible_ofReal_add hp (preimage_binding hl B F hf))

theorem circular_iff_split (hl : Hard scale) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (splitRate j (F j) (F j))) := by
  constructor
  · exact fun hc B F hf ↦ split_secure hl hc B F F hf
  intro h
  apply (circular_iff_double (at_size hl)).mpr
  intro B G hg
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (double_le_split j (G j)))
    (h B (fun j ↦ reader j (G j)) (fun j ↦ small j _ (hg j)))

theorem failure_iff_split (hl : Hard scale) :
    ¬Circular ↔ ∃ (B : Polynomial ℕ) (G : ∀ j, Algorithm j),
      (∀ j, FitsAll j (G j) (B.eval j)) ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (success j (G j))) ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (splitRate j (reader j (G j)) (reader j (G j)))) := by
  constructor
  · intro h
    obtain ⟨B,G,hg,hs,hd⟩ := (failure_iff_double (at_size hl)).mp h
    refine ⟨B,G,hg,hs,fun hx ↦ hd ?_⟩
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (double_le_split j (G j))) hx
  rintro ⟨B,G,hg,_,hs⟩ hc
  exact hs ((circular_iff_split hl).mp hc B (fun j ↦ reader j (G j)) (fun j ↦ small j _ (hg j)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
