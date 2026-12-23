import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixUniform

/-! # Reducing the modulus of the full fresh batch -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k


local notation "D" => radixSize k
local notation "S" => ZMod (radixSize k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
open GSWBinaryRandomization (monomialValue)

local notation "φ" => GSWBinaryRandomization.signal gshape gwt (binaryEmbed s)
local notation "A₀" => Matrix (Fin N) (Fin M) S
local notation "b₀" => Fin M → S

local notation "I" => Option (Fin N)
local notation "E" => ProbComp.sampleIID M (fresh k)

local notation "SmallBatch" => BatchTranscript S N M

local notation "w" => (width k - L)
local notation "read" => unpack (native k) (publicSamples k)

open Correction.Affine.Rigidity.Public.Rows (rows index Coords available)
open Correction.Affine.Rigidity.Public.Rows.Projection
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
local notation "r" => rows k
local notation "d₀" => depth k


local notation "V₀" => (Fin d₀ → S)
local notation "B₀" => Matrix (Fin N) (Fin d₀) S

open Correction.Affine.Rigidity.Public.Rows (narrowBox collisions count_bound enough Close)
open TFHE.NoiseBounds
local notation "Rad" => radius k

def lowResidual (X : SmallBatch) := (X.2 - binaryEmbed s ᵥ* X.1) ∘ index k

def lowCandidate (X : SmallBatch) : LowSolution k :=
  Sum.elim (fun _ ↦ -1) (Sum.elim (binaryEmbed s) (lowResidual k s X))

def lowAccepts (X : SmallBatch) := narrowBox Rad (lowResidual k s X)

theorem low_kernel (H : LowSeed k) (X : SmallBatch) :
    (Matrix.of (projectLow k H X))ᵀ *ᵥ lowCandidate k s X = 0 := by
  funext j
  simp only [projectLow,packLow,lowCandidate,lowResidual,mulVec,transpose_apply,Matrix.of_apply,
    dotProduct,Pi.zero_apply,Fintype.sum_sum_type,Fintype.sum_unique,Sum.elim_inl,Sum.elim_inr,
    mul_neg,mul_one,compressRows,compress,AddMonoidHom.coe_mk,ZeroHom.coe_mk,vecMul,
    Function.comp_apply,Pi.sub_apply]
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_comm,mul_left_comm]
  abel

theorem low_solves_iff (H : LowSeed k) (X : SmallBatch) :
    LowSolves k (projectLow k H X) (lowCandidate k s X) ↔ lowAccepts k s X := by
  have hlt : 1 < D := by
    unfold radixSize
    apply one_lt_pow₀ (by decide)
    have hp : 0 < scale k := by unfold scale; omega
    unfold width GSWOneCircular.cutoff
    have h : 0 < scale k ^ 2 := by positivity
    omega
  let _ : Fact (1 < D) := ⟨hlt⟩
  have hn : lowCandidate k s X ≠ 0 := by
    intro h
    have he := congrFun h (.inl ())
    simp [lowCandidate] at he
  rw [LowSolves,and_iff_right hn,and_iff_left (low_kernel k s H X)]
  constructor
  · exact fun h j ↦ h (.inr (.inr j))
  intro h i
  have hu : (LatticeCrypto.centeredRepr (1 : S)).natAbs ≤ Rad := by
    have hb := centeredRepr_natCast_natAbs_le (q := D) 1
    rw [Nat.cast_one] at hb
    exact hb.trans (Nat.succ_le_of_lt (by unfold radius; positivity))
  rcases i with _|a|c
  · simpa only [lowCandidate,Sum.elim_inl,LatticeCrypto.centeredRepr_natAbs_neg] using hu
  · cases ha : s a <;> simp [lowCandidate,binaryEmbed,ha,hu]
    simpa using (centeredRepr_natCast_natAbs_le (q := D) 0).trans (Nat.zero_le Rad)
  exact h c

theorem public_low_zero (j : Fin r) : reducedSignal k s (index k j) = 0 := by
  have he : gwt (index k j) = 0 := by
    change GSWMixedRandomization.jointWeight N (native k).levels (publicSamples k)
      (TFHE.Gadget.Base.gadget (native k))
      (Fin.castAdd (N * ((N+1) * (native k).levels)) (Fin.castLE (available k) j)) = 0
    simp [GSWMixedRandomization.jointWeight]
  apply digit_vanishes
  rw [he]
  have hz := centeredRepr_natCast_natAbs_le (q := modulus k) 0
  rw [Nat.cast_zero] at hz
  exact lt_of_le_of_lt hz (chunk_pos k)

theorem correct_low (X : SmallBatch) (h : X ∈ support (smallKey k s)) :
    lowAccepts k s X := by
  simp only [smallKey,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨A,_,e,he,rfl⟩ := h
  intro j
  simp only [lowResidual,Function.comp_apply,Pi.sub_apply,Pi.add_apply,public_low_zero,
    add_zero,add_sub_cancel_left]
  exact small_error k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
