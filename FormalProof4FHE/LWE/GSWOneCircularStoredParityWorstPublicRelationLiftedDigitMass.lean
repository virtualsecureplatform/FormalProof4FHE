import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCertified

/-! # The cost of discarding sparse records of valid solutions -/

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

theorem mass_bound (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (hk : 31 ≤ k) :
    solveRate k G H C E e ≤ mass k G H C E e + (1/2:ℝ)^k := by
  let S (u : Record k) := if (witnesses k G H C E e u).card ≤ threshold k then
    witnesses k G H C E e u else ∅
  let U := Finset.univ.biUnion S
  have hs (u) : (S u).card ≤ threshold k := by
    unfold S
    split
    · assumption
    simp
  have hc : U.card * 2^k ≤ 2^N := by
    have hb := (Finset.card_biUnion_le (s := Finset.univ) (t := S)).trans
      (Finset.sum_le_sum (fun u _ ↦ hs u))
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hb
    exact (Nat.mul_le_mul_right _ (hb.trans (Nat.mul_le_mul_right _ (record_card k)))).trans_eq
      (threshold_eq k hk)
  have hb : (expectation secrets fun s ↦ if s ∈ U then (1:ℝ) else 0) ≤ (1/2:ℝ)^k := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one,
      Secret,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
      div_pow,one_pow]
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    simp only [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,mul_one] at hc
    exact_mod_cast hc
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [mass,← expectation_add]
  apply Span.mono_E
  intro s
  by_cases h : solved k G H C E e s
  · by_cases hl : threshold k < (witnesses k G H C E e (counts k C s)).card
    · simp only [h,hl,and_self,ite_true]
      split <;> norm_num
    have hu : s ∈ U := by
      refine Finset.mem_biUnion.mpr ⟨counts k C s,Finset.mem_univ _,?_⟩
      unfold S
      rw [ite_eq_left (Nat.le_of_not_lt hl)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,h⟩
    simp [h,hl,hu]
  simp only [h,false_and,ite_false]
  split <;> norm_num

theorem cover (f : Guess k) (H : HType) (C : Seed k) (E : AType) (e : Body k) :
    hit k f C (base k H C E e) ≤ solveRate k (complete k f) H C E e +
      expectation secrets fun s ↦ if drawBatch k H C E s e ∈ support (freshKey s)
        then (0:ℝ) else 1 := by
  rw [solveRate,← expectation_add]
  apply Span.mono_E
  intro s
  by_cases h : marked k f C (base k H C E e) s
  · by_cases hs : drawBatch k H C E s e ∈ support (freshKey s)
    · have hf : f (save (drawBatch k H C E s e)) = s := by
        simpa only [marked,base,aligned_save,drawBatch,variant,setup] using h
      have hg : solved k (complete k f) H C E e s := complete_certifies k f s _ hs hf
      rw [ite_eq_left h,ite_eq_left hg,ite_eq_left hs,add_zero]
    rw [ite_eq_left h,ite_eq_right hs]
    split <;> norm_num
  rw [ite_eq_right h]
  split_ifs <;> norm_num

theorem average_bound (f : Guess k) (H : HType) (C : Seed k) (E : AType)
    (he : E ∈ support Z) (hk : 31 ≤ k) :
    (expectation err fun e ↦ hit k f C (base k H C E e)) ≤
      (expectation err (mass k (complete k f) H C E)) + ((1/2:ℝ)^k + loss k) := by
  refine le_trans (Span.mono_E err (cover k f H C E)) ?_
  rw [expectation_add,swap err secrets,← add_assoc]
  apply add_le_add
  · conv_rhs => rhs; rw [← expectation_const err ((1/2:ℝ)^k)]
    rw [← expectation_add]
    exact Span.mono_E err (fun e ↦ mass_bound k _ H C E e hk)
  rw [← expectation_const secrets (loss k)]
  exact Span.mono_E secrets (unsupported k H C E he)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
