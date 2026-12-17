import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitOrdinary

/-! # The effect of a correlated observation on binary preimage search -/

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

local notation "RangeY" => Fin D → R
local notation "Key" => Mat × RangeY
local notation "coinsA" => ($ᵗ Mat)

theorem assisted_transfer (hl : Hard scale) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal |wins j (F j) - assistedRate j (F j)|) := by
  refine negligible_of_le ?_ (negligible_ofReal_add (transfer (at_size hl) B F hf)
    (negligible_ofReal_add (negligible_ofReal_add target_negligible target_negligible)
      (preimage_binding hl B F hf)))
  intro j
  exact ENNReal.ofReal_le_ofReal ((abs_sub_le _ (packedRate j (aligned j (F j))) _).trans
    (add_le_add le_rfl (hint_bound j _)))

theorem circular_iff_assisted (hl : Hard scale) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (assistedRate j (F j))) := by
  have hn := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits (at_size hl)
  rw [circular_iff_oneWay hn]
  constructor
  · intro hw B F hf
    refine negligible_of_le ?_ (negligible_ofReal_add (assisted_transfer hl B F hf) (hw B F hf))
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (le_abs_self _)
  intro h B F hf
  refine negligible_of_le ?_ (negligible_ofReal_add (assisted_transfer hl B F hf) (h B F hf))
  intro j
  apply ENNReal.ofReal_le_ofReal
  exact sub_le_iff_le_add.mp (le_abs_self _)


/-- The solver on the ordinary instance may be different from the view solver. -/
def RemoveObservation : Prop :=
  ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
    ∃ (P : Polynomial ℕ) (G : ∀ j, Inverter j), (∀ j, inverterFits j (G j) (P.eval j)) ∧
      negligible (fun j ↦ ENNReal.ofReal (assistedRate j (F j) - ordinaryRate j (G j)))

theorem circular_iff_removal (hl : Hard scale) : Circular ↔ RemoveObservation := by
  rw [circular_iff_assisted hl]
  constructor
  · intro h B F hf
    refine ⟨0,fun _ _ _ ↦ false,fun j i ↦ ?_,?_⟩
    · rw [Polynomial.eval_zero]
      exact Builds.constant _ _
    refine negligible_of_le ?_ (h B F hf)
    intro j
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_self
    unfold ordinaryRate
    conv_lhs => rw [← expectation_const ($ᵗ (Matrix (Fin (scale j)) (Fin (dimension j))
      (ZMod (modulus j)) × (Fin (scale j) → ZMod (modulus j)))) (0:ℝ)]
    apply Span.mono_E
    intro p
    unfold prize
    split <;> norm_num
  intro h B F hf
  obtain ⟨P,G,hg,ht⟩ := h B F hf
  refine negligible_of_le ?_ (negligible_ofReal_add ht (ordinary_hard hl P G hg))
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [sub_add_cancel]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
