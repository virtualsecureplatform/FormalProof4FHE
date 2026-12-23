import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitHardness
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveFeed
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveVerify
import FormalProof4FHE.LWE.GSWOneCircularMaskCellSuffix

/-! # Computing a single correlated observation from the uniform matrix -/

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

theorem at_size (hl : Hard scale) : Hard size :=
  Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Suffix.raise
    (fun _ ↦ Nat.le_self_pow (by decide : 3 ≠ 0) _) Tangent.Clique.Direct.Reorder.Block.fits hl

theorem bits_pack (C : Seed k) : bits k (pack k C) = C :=
  (pack_bijective k).injective (pack_bits k _)

noncomputable def bitCost : Polynomial ℕ :=
  Tangent.Clique.Direct.Flip.Original.size * (Polynomial.X+1)^3 *
    (Polynomial.X+1)^2 * (Polynomial.X+1)^2

theorem bit_gates : Builds (matrixSignals k) (pull (liftBits) (codeWires k)) (bitCost.eval k) := by
  have hh (p : Fin N × DD) : Has (matrixSignals k) W
      (fun A ↦ embedRows k (bits k A) p.1 p.2) (W*(0+0+1)) := by
    have hw : Builds (matrixSignals k) {fun A ↦ bits k A p.1 p.2} 0 := by
      apply Builds.wires
      exact Set.singleton_subset_iff.mpr ⟨(((slot k).symm p.2).1,p.1,((slot k).symm p.2).2),rfl⟩
    exact select hw (constant (1:R))
  have hc := collect hh
  simp only [Fintype.card_prod,Fintype.card_fin,zero_add,mul_one] at hc
  have he : bitCost.eval k = N * size k * W * W := by
    simp only [bitCost,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,size_eq]
    rfl
  rw [he]
  refine (hc.series (Builds.wires ?_)).budget (by simp [dimension,RecursiveFeatureBootstrapParameters.dimension,RecursiveFeaturePublicKeyParameters.dimension])
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  exact Or.inr ⟨t,rfl⟩

def replay (f : Guess k) (H : HType) (E : AType) (e : Body k) (s : Secret k) : Ct → Secret k :=
  decodeAt k allCols f id (fun _ ↦ slope) (residual k) H E e 0 s

theorem replay_eq (f : Guess k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (s : Secret k) :
    replay k f H E e s (embedRows k C) = f (save (drawBatch k H C E s e)) := by
  unfold replay decodeAt Disclosure.Selective.feed Disclosure.Selective.fill
  congr 2
  apply Prod.ext
  · ext i j
    simp [Disclosure.Selective.mix,drawBatch,variant,setup]
  funext j
  simp [Disclosure.Selective.joinBody,drawBatch,variant,setup,counts_eq,add_assoc]

def derive (f : Guess k) (H : HType) (E : AType) (e : Body k) (s : Secret k) : KernelSolver k :=
  fun A ↦ Disclosure.Selective.extract k (fun _ ↦ s) (replay k f H E e s) (embedRows k (bits k A))

noncomputable def deriveCost (B : Polynomial ℕ) := bitCost + extractPoly (feedPoly+B)

theorem derive_gates (f : Guess k) (H : HType) (E : AType) (e : Body k) (s : Secret k)
    (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    kernelFits k (derive k f H E e s) ((deriveCost B).eval k) := by
  have hh : Disclosure.Selective.SmallFinder k (replay k f H E e s) ((feedPoly+B).eval k) :=
    Disclosure.Selective.decode_gates k allCols f id (fun _ ↦ slope) (residual k) H E e 0 s B hf
  intro i
  have ht := (Disclosure.Selective.extract_gates k _ _ (feedPoly+B)
    (Disclosure.Selective.fixed_small k s _) hh i).subst (liftBits)
  unfold pull Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires at ht
  rw [← Set.range_comp] at ht
  rw [deriveCost,Polynomial.eval_add]
  exact (bit_gates k).series ht

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
