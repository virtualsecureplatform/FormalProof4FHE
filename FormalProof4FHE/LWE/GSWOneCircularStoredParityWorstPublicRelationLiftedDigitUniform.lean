import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitSystematic

/-! # The count seed as a uniform modular SIS instance -/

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

theorem expand_bits (w x : ℕ) (hx : x < 2^w) :
    (∑ j : Fin w, (if x.testBit j.val then 1 else 0) * 2^j.val) = x := by
  induction w generalizing x with
  | zero => simp at hx; simp [hx]
  | succ w ih =>
    rw [Fin.sum_univ_succ]
    have hs (i : Fin w) : x.testBit (i.val + 1) = (x / 2).testBit i.val := by
      change x.testBit (i.val + 1) = (x / 2^1).testBit i.val
      rw [Nat.testBit_div_two_pow]
    have hh : x / 2 < 2^w := by rw [Nat.div_lt_iff_lt_mul (by decide)]; rwa [pow_succ] at hx
    simp only [hs,Fin.val_succ,pow_succ,← mul_assoc,← Finset.sum_mul,ih _ hh,
      Fin.val_zero,Nat.testBit_zero,pow_zero,mul_one]
    simp only [decide_eq_true_eq]
    split <;> omega

def slot : Fin D × Fin W ≃ DD :=
  finProdFinEquiv.trans (finCongr (show D * W = size k by
    unfold width size; ring))

def bits (A : Mat) : Seed k := fun i j ↦
  (word W (A ((slot k).symm j).1 i)).getLsbD ((slot k).symm j).2.val

def pack (C : Seed k) : Mat := Matrix.of fun a i ↦
  ∑ j : Fin W, embedRows k C i (slot k (a,j)) * (2:R)^j.val

theorem pack_bits (A : Mat) : pack k (bits k A) = A := by
  ext a i
  have hx : (A a i).val < 2^W := by
    rw [← show modulus k = 2^W by unfold modulus; rfl]
    exact (A a i).val_lt
  have h := congrArg (Nat.cast : ℕ → R) (expand_bits W _ hx)
  simp only [pack,Matrix.of_apply,embedRows,binaryEmbed,bits,Equiv.symm_apply_apply,
    word,BitVec.getLsbD_ofNat]
  simpa [Nat.cast_ite] using h

theorem pack_bijective : Function.Bijective (pack k) := by
  have he : Fintype.card (Seed k) = Fintype.card Mat := by
    rw [← Fintype.card_congr (Matrix.of : (Fin D → Fin N → R) ≃ Mat)]
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,ZMod.card]
    rw [show modulus k = 2^W by unfold modulus; rfl]
    simp only [← pow_mul]
    congr 1
    unfold width size
    ring
  exact (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨fun A ↦ ⟨bits k A,pack_bits k A⟩,he⟩

theorem uniform_matrix :
    evalDist (pack k <$> seeds k) = evalDist ($ᵗ Mat) := by
  have he : evalDist (seeds k) = evalDist ($ᵗ Seed k) :=
    FormalProof4FHE.FiniteProduct.evalDist_sampleIID_uniform (alpha := DD → Bool) N
  exact (evalDist_map_eq_of_evalDist_eq he (pack k)).trans
    (evalDist_map_bijective_uniform_cross (α := Seed k) (β := Mat) (pack k) (pack_bijective k))

theorem pack_mul (C : Seed k) (s : Secret k) (a : Fin D) :
    (pack k C *ᵥ binaryEmbed s) a =
      ∑ j : Fin W, liftRecord k (counts k C s) (slot k (a,j)) * (2:R)^j.val := by
  rw [← counts_eq]
  simp only [pack,mulVec,dotProduct,vecMul,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
