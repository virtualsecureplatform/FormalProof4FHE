import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitTransfer
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountBudget

/-! # Simultaneous fixed points at a common record -/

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

variable (f : Guess k) (C : Seed k) (X : Record k → View k)

def threshold := 2 ^ (dimension k - (Disclosure.Selective.Counts.charge k + k))

def points (u : Record k) : Finset (Secret k) :=
  Finset.univ.filter fun s ↦ counts k C s = u ∧ aligned k f s (X u) = s

def marked (s : Secret k) := aligned k f s (X (counts k C s)) = s

noncomputable def sparse :=
  Finset.univ.filter fun s ↦ marked k f C X s ∧
    (points k f C X (counts k C s)).card ≤ threshold k

theorem threshold_eq (hk : 31 ≤ k) :
    2 ^ Disclosure.Selective.Counts.charge k * threshold k * 2^k = 2^N := by
  have hc := Disclosure.Selective.Counts.charge_bound k hk
  have hn : scale k ^ 4 ≤ N := by
    simp only [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
    have := Nat.pow_le_pow_right (show 0 < scale k by unfold scale; omega)
      (by decide : 4 ≤ 5)
    omega
  rw [threshold,← pow_add,← pow_add,show Disclosure.Selective.Counts.charge k + (N - (Disclosure.Selective.Counts.charge k + k)) + k = N by omega]

theorem sparse_bound (hk : 31 ≤ k) :
    (sparse k f C X).card * 2^k ≤ 2^N := by
  let S (u : Record k) := if (points k f C X u).card ≤ threshold k then
    points k f C X u else ∅
  have hs (u) : (S u).card ≤ threshold k := by
    unfold S
    split
    · assumption
    simp
  have he : sparse k f C X ⊆ Finset.univ.biUnion S := by
    intro s h
    obtain ⟨_,hm,hc⟩ := Finset.mem_filter.mp h
    refine Finset.mem_biUnion.mpr ⟨counts k C s,Finset.mem_univ _,?_⟩
    unfold S
    rw [ite_eq_left hc]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,hm⟩
  have hb := (Finset.card_le_card he).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun u _ ↦ hs u)))
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hb
  exact (Nat.mul_le_mul_right _ (hb.trans (Nat.mul_le_mul_right _ (record_card k)))).trans_eq
    (threshold_eq k hk)

noncomputable def hit :=
  expectation secrets fun s ↦ if marked k f C X s then (1:ℝ) else 0

noncomputable def dense :=
  expectation secrets fun s ↦ if marked k f C X s ∧
    threshold k < (points k f C X (counts k C s)).card then (1:ℝ) else 0

theorem dense_le : dense k f C X ≤ hit k f C X := by
  apply Span.mono_E
  intro s
  split_ifs <;> first | norm_num; done | grind

theorem hit_bound (hk : 31 ≤ k) :
    hit k f C X ≤ dense k f C X + (1/2:ℝ)^k := by
  have hb : (expectation secrets fun s ↦ if s ∈ sparse k f C X then (1:ℝ) else 0)
      ≤ (1/2:ℝ)^k := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one,
      Secret,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
      div_pow,one_pow]
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hc := sparse_bound k f C X hk
    simp only [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,mul_one] at hc
    exact_mod_cast hc
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [dense,← expectation_add]
  apply Span.mono_E
  intro s
  simp only [sparse,Finset.mem_filter,Finset.mem_univ,true_and]
  split_ifs <;> first | norm_num; done | grind

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
