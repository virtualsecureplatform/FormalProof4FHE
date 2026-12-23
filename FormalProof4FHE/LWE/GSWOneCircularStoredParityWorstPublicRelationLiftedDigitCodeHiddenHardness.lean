import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenGates

/-! # Binary LWE rules out partial kernel answers on a partially disclosed LWE column -/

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

open Correction.Affine.Digits.Feedback (Plan delta)
open FormalProof4FHE.BlockBinary

open Correction.Affine.Rigidity.Public.Rows.Projection
open LatticeCrypto TFHE.NoiseBounds
local notation "V" => Fin N → R
local notation "U" => Fin (size k - 1)
local notation "A0" => Matrix U (Fin N) R
local notation "Challenge" => A0 × (Fin N → R)
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "smallErr" => ProbComp.sampleIID N chi
local notation "smallLWE" => binary (size k - 1) N chi
local notation "blanks" => ($ᵗ (Fin N → R))

open Lift.Full.Leakage.Slice.Cycle (scaled)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (adder)

private theorem gap_dimension : dimension k = 2 * scale k ^ 5 := by
  simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]

noncomputable def gapPoly (B : Polynomial ℕ) :=
  let m := 2*(Polynomial.X+1)^5
  let w := (Polynomial.X+1)^2
  let u := w*(4*w+2)
  let t := m*(w*(B+u+1)+u)
  B+(t+w+(t+w)+1)+1

theorem gap_eval (B : Polynomial ℕ) :
    (gapPoly B).eval k = gapCost N W (B.eval k) := by
  simp only [gapPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X]
  rw [gap_dimension]
  rfl

theorem window_negligible : negligible (fun i ↦ ENNReal.ofReal (windowCost i)) := by
  let P : Polynomial ℕ := 2*(2*(Polynomial.X+1)^5*(Polynomial.X+1)^4)+1
  refine negligible_of_le ?_ (scaled P DiscreteGaussianTail.half_pow_negligible)
  intro i
  apply ENNReal.ofReal_le_ofReal
  have he : P.eval i = 2*(dimension i * narrowPrecision i)+1 := by
    simp only [P,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
      Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X]
    rw [gap_dimension]
    rfl
  simp only [he,windowCost,modulus,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,
    Nat.cast_one,div_pow,one_pow,← mul_div_assoc,mul_one]
  have hi : i ≤ scale i ^ 2 := (Nat.le_succ i).trans (Nat.le_self_pow (by decide) _)
  gcongr
  norm_num

abbrev shorter (i : ℕ) := size i - 1

theorem compile_gap (T : Finset (Fin N)) (j : Fin N) (r : V) (f : Finder k)
    (B : Polynomial ℕ) (hf : SmallFinder k f (B.eval k)) :
    ∃ g : Input shorter k → Bool, Builds (inputs shorter k) {g} ((gapPoly B).eval k) ∧
      LearningWithErrors.realAdvantage smallLWE (gapTest k T j r f) =
        Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost shorter k g := by
  rw [gap_eval]
  exact extendSamples chi (DigitResponse.n_le k) (checkGap k T j r f)
    (check_gates k T j r f hf)

theorem partial_lwe_secure (hl : Hard shorter) (B : Polynomial ℕ)
    (T : ∀ i, Finset (Fin (dimension i))) (j : ∀ i, Fin (dimension i))
    (hj : ∀ i, j i ∉ T i) (r : ∀ i, Fin (dimension i) → ZMod (modulus i))
    (f : ∀ i, Finder i) (hf : ∀ i, SmallFinder i (f i) (B.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (partialLaw i (T i) (j i) (r i) (f i))) := by
  choose g hg he using fun i ↦ compile_gap i (T i) (j i) (r i) (f i) B (hf i)
  refine negligible_of_le ?_ (negligible_ofReal_add (hl (gapPoly B) g hg) window_negligible)
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [← he i]
  exact partial_finite i _ _ _ _ (hj i)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
