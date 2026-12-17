import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeRankGame

/-! # Planting two binary openings by changing one modular row -/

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



def gap (s t : Secret k) (C : CType) := imageOf k C s - imageOf k C t

def pivots (s t : Secret k) := Finset.univ.filter fun i ↦ s i ≠ t i

def correction (s t : Secret k) (w : Y) : CType :=
  if h : (pivots k s t).Nonempty then
    let i := (pivots k s t).min' h
    Matrix.of fun l j ↦ if l = i then (if s i then w j else -w j) else 0
  else 0

theorem gap_correction (s t : Secret k) (hne : s ≠ t) (w : Y) :
    gap k s t (correction k s t w) = w := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hne
  have h : (pivots k s t).Nonempty := ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
  let i := (pivots k s t).min' h
  have hi : s i ≠ t i := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  funext j
  simp only [gap,Pi.sub_apply,imageOf,correction,dite_eq_left h,vecMul,dotProduct,
    Matrix.of_apply,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  cases hs : s i <;> cases ht : t i <;> simp [binaryEmbed,← show i = (pivots k s t).min' h from rfl,hs,ht] at hi ⊢

def plant (s t : Secret k) (C : CType) :=
  C - correction k s t (gap k s t C)

theorem gap_sub (s t : Secret k) (C B : CType) :
    gap k s t (C-B) = gap k s t C - gap k s t B := by
  simp only [gap,imageOf,vecMul_sub]
  abel

theorem plant_eq (s t : Secret k) (hne : s ≠ t) (C : CType) :
    imageOf k (plant k s t C) s = imageOf k (plant k s t C) t := by
  apply sub_eq_zero.mp
  change gap k s t (C - _) = 0
  rw [gap_sub,gap_correction k s t hne,sub_self]

theorem plant_law (s t : Secret k) (hne : s ≠ t) (J : CType → ℝ) :
    expectation ($ᵗ CType) (fun C ↦ J (plant k s t C)) =
      (Fintype.card (Y) : ℝ) * expectation ($ᵗ CType)
        (fun C ↦ if imageOf k C s = imageOf k C t then J C else 0) := by
  let F := fun C ↦ if imageOf k C s = imageOf k C t then J C else (0:ℝ)
  have h (C : CType) : J (plant k s t C) = ∑ w : Y, F (C - correction k s t w) := by
    have he (B : CType) : imageOf k B s = imageOf k B t ↔ gap k s t B = 0 := sub_eq_zero.symm
    simp only [F,he,gap_sub,gap_correction k s t hne,
      sub_eq_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,plant]
  simp_rw [h]
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div,
    Finset.sum_comm,← mul_div_assoc]
  congr 1
  have ht (w : Y) : (∑ C, F (C - correction k s t w)) = ∑ C, F C :=
    Equiv.sum_comp (Equiv.subRight (correction k s t w)) F
  simp only [ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,F]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
