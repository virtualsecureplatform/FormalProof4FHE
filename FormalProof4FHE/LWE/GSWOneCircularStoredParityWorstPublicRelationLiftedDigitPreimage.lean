import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitReplay

/-! # A different preimage for the uniform matrix would solve ordinary ternary SIS -/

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

def hash (C : Seed k) (a : Secret k) := pack k C *ᵥ binaryEmbed a

def sameHash (C : Seed k) (s a : Secret k) := hash k C a = hash k C s

theorem hash_sis (C : Seed k) (s a : Secret k) (hm : sameHash k C s a) (hne : a ≠ s) :
    ternary k (pack k C) (binaryEmbed a - binaryEmbed s) := by
  have h0 : (centeredRepr (0:R)).natAbs ≤ 1 := by
    simpa using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans (by decide : 0 ≤ 1)
  have h1 := centeredRepr_natCast_natAbs_le (q := modulus k) 1
  rw [Nat.cast_one] at h1
  refine ⟨?_,?_,?_⟩
  · intro hz
    apply hne
    apply Disclosure.Selective.delta_injective k s
    unfold Disclosure.Selective.delta
    rw [hz,sub_self]
  · intro i
    cases ha : a i <;> cases hs : s i <;>
      simp [mag,binaryEmbed,ha,hs,h1,h0,centeredRepr_natAbs_neg]
  rw [Matrix.mulVec_sub,sub_eq_zero]
  exact hm

def output (f : Guess k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (s : Secret k) :=
  f (save (drawBatch k H C E s e))

theorem derive_eq (f : Guess k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (s : Secret k) :
    derive k f H E e s (pack k C) =
      binaryEmbed (output k f H C E e s) - binaryEmbed s := by
  simp only [derive,Disclosure.Selective.extract,Disclosure.Selective.delta,
    bits_pack,replay_eq,output]

noncomputable def bad (f : Guess k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (s : Secret k) : ℝ :=
  let a := output k f H C E e s
  if sameHash k C s a ∧ a ≠ s then 1 else 0

theorem bad_single (f : Guess k) (H : HType) (E : AType) (e : Body k) (s : Secret k) :
    (expectation (seeds k) fun C ↦ bad k f H C E e s) ≤ kernelRate k (derive k f H E e s) := by
  rw [kernelRate,← expectation_congr_evalDist (uniform_matrix k),expectation_map]
  apply Span.mono_E
  intro C
  simp only [bad,derive_eq]
  split
  next h => rw [ite_eq_left (hash_sis k C s _ h.1 h.2)]
  split <;> norm_num

noncomputable def badRate (f : Guess k) :=
  expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun C ↦
    expectation Z fun E ↦ expectation err fun e ↦ expectation secrets (bad k f H C E e)

theorem bad_fixed (f : Guess k) :
    ∃ (H : HType) (E : AType) (e : Body k) (s : Secret k),
      badRate k f ≤ kernelRate k (derive k f H E e s) := by
  obtain ⟨⟨H,E,e,s⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun x : HType × AType × Body k × Secret k ↦
      kernelRate k (derive k f x.1 x.2.1 x.2.2.1 x.2.2.2)) Finset.univ_nonempty
  refine ⟨H,E,e,s,?_⟩
  let r := kernelRate k (derive k f H E e s)
  change badRate k f ≤ r
  rw [← expectation_const ($ᵗ HType) r]
  apply Span.mono_E
  intro H'
  rw [swap (seeds k) Z,← expectation_const Z r]
  apply Span.mono_E
  intro E'
  rw [swap (seeds k) err,← expectation_const err r]
  apply Span.mono_E
  intro e'
  rw [swap (seeds k) secrets,← expectation_const secrets r]
  apply Span.mono_E
  intro s'
  exact (bad_single k f H' E' e' s').trans (hm (H',E',e',s') (Finset.mem_univ _))

theorem preimage_binding (hl : Hard scale) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (badRate j (F j))) := by
  choose H E e s h using fun j ↦ bad_fixed j (F j)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (h j))
    (uniform_hard hl (deriveCost B) _ (fun j ↦ derive_gates j _ _ _ _ _ B (hf j)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
