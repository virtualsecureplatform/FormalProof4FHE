import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixGridUniform

/-! # Binary witnesses on a block of public masks -/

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

variable (g : RadixGuess k)

local notation "J" => (2 * radius k)
local notation "Z" => ZMod (2 * radius k)
local notation "U" => (Fin M → Z)
local notation "V" => (Fin M → Fin W)
local notation "wide" => wideRadius k
local notation "idealNoise" => ProbComp.sampleIID M (UniformInterval.draw (modulus k) wide)
local notation "cost₀" => GSWOneCircular.overhead M k

attribute [local instance] unit_modulus
open Correction.Affine.Rigidity.Public (swap)


variable (i : Fin (dimension k)) (z : Fin (count k) → ZMod (2 * radius k))

local notation "secrets" => ($ᵗ Secret k)
local notation "masks" => ($ᵗ (A₀))


local notation "blocks" => ($ᵗ (B₀))
variable (A : Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (radixSize k)))
  (B : Matrix (Fin (dimension k)) (Fin (depth k)) (ZMod (radixSize k)))


def directVector : LowSolution k :=
  Sum.elim (fun _ ↦ -1) (Sum.elim (binaryEmbed s) (fun _ ↦ 0))

def directMatrix (H : LowSeed k) := packLow k H B (binaryEmbed s ᵥ* B)

theorem direct_solves (H : LowSeed k) : LowSolves k (directMatrix k s B H) (directVector k s) := by
  have hlt : 1 < D := by
    unfold radixSize
    apply one_lt_pow₀ (by decide)
    have hp : 0 < scale k := by unfold scale; omega
    unfold width GSWOneCircular.cutoff
    have h : 0 < scale k ^ 2 := by positivity
    omega
  let _ : Fact (1 < D) := ⟨hlt⟩
  refine ⟨?_,?_,?_⟩
  · intro h
    have he := congrFun h (.inl ())
    simp [directVector] at he
  · have hu : (LatticeCrypto.centeredRepr (1 : S)).natAbs ≤ Rad := by
      have hb := centeredRepr_natCast_natAbs_le (q := D) 1
      rw [Nat.cast_one] at hb
      exact hb.trans (Nat.succ_le_of_lt (by unfold radius; positivity))
    have hz : (LatticeCrypto.centeredRepr (0 : S)).natAbs ≤ Rad := by
      simpa using (centeredRepr_natCast_natAbs_le (q := D) 0).trans (Nat.zero_le Rad)
    rintro (_|a|c)
    · simpa only [directVector,Sum.elim_inl,LatticeCrypto.centeredRepr_natAbs_neg] using hu
    · cases ha : s a <;> simp [directVector,binaryEmbed,ha,hu,hz]
    exact hz
  funext j
  simp only [directMatrix,packLow,directVector,mulVec,transpose_apply,Matrix.of_apply,
    dotProduct,Pi.zero_apply,Fintype.sum_sum_type,Fintype.sum_unique,Sum.elim_inl,Sum.elim_inr,
    mul_neg,mul_one,vecMul,mul_zero,Finset.sum_const_zero]
  simp only [mul_comm]
  abel

def directDraw : ProbComp (LowColumns k) := do
  let H ← $ᵗ LowSeed k
  let B ← blocks
  let t ← secrets
  return directMatrix k t B H

def directPost (K : LowColumns k → ProbComp Bool) (x : (B₀) × V₀) : ProbComp Bool :=
  ($ᵗ LowSeed k) >>= fun H ↦ K (packLow k H x.1 x.2)

theorem direct_distance (K : LowColumns k → ProbComp Bool) :
    (directDraw k >>= K).boolDistAdvantage (($ᵗ LowColumns k) >>= K) ≤
      Real.sqrt ((D:ℝ)^d₀ / 2^N) / 2 := by
  let F := fun _ : Secret k ↦ (0 : V₀)
  let l := AddMonoidHom.id (V₀)
  have hr : evalDist (directDraw k >>= K) =
      evalDist (hashed (Sketch.hash l F) >>= directPost k K) := by
    simp only [directDraw,hashed,bind_assoc,pure_bind,directPost,Sketch.hash,F,l,
      AddMonoidHom.id_apply,add_zero,directMatrix]
    rw [evalDist_bind_bind_swap]
    exact evalDist_bind_congr' _ fun _ ↦ evalDist_bind_bind_swap _ _ _
  have hi : evalDist (LeftoverHash.ideal >>= directPost k K) =
      evalDist (($ᵗ LowColumns k) >>= K) := by
    rw [evalDist_bind,SeededProductTV.evalDist_ideal_eq_joint,← evalDist_bind,
      ← random_low k K]
    simp only [SeededProductTV.joint,bind_assoc,pure_bind,directPost]
    conv_rhs => rw [evalDist_bind_bind_swap]
    exact evalDist_bind_congr' _ fun _ ↦ evalDist_bind_bind_swap _ _ _
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl hr,← probOutput_congr (rfl : true = true) hi]
  refine (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_bind_right_le _ _ _).trans ?_)
  simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow] using
    Sketch.distance l F (fun x ↦ ⟨x,rfl⟩)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
