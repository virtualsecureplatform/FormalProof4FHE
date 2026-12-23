import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixAlphabet

/-! # Deterministic rounding of the genuine public verification equations -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim
open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public (swap)
open GSWMixedStoredView TFHE.NoiseBounds
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash

variable (f : Guess k) (s : Secret k) (A : Table k) (b : Body k) (W : Columns k)
variable (P : Polynomial ℕ)

theorem depth_public : depth k ≤ publicSamples k := by
  have hg : N+1 ≤ growth k := Nat.le_mul_of_pos_right _ (by unfold scale; positivity)
  have := depth_le k
  unfold publicSamples
  omega

theorem depth_count : depth k ≤ M := by
  have := depth_public k
  unfold count errorCount
  omega

def slot (i : Fin (depth k)) := i.castLE (depth_count k)

theorem slot_zero (i : Fin (depth k)) : sig s (slot k i) = 0 := by
  apply Selective.public_zero
  exact decide_eq_true ⟨i.castLE (depth_public k),rfl⟩

def snapped := Matrix.of fun i j ↦ snap k (A i j)

def coarseResidual (t : Secret k) (j : Fin M) :=
  snap k (b j) - (binaryEmbed t ᵥ* snapped k A) j

def passes (t : Secret k) : Prop :=
  ∀ i, Dual.mag (coarseResidual k A b t (slot k i)) ≤ checkRadius k

theorem coarse_error (t : Secret k) (j : Fin M) :
    Dual.mag ((b j - (binaryEmbed t ᵥ* A) j) - coarseResidual k A b t j) ≤
      (N+1) * unitError k := by
  have hb : Dual.mag ((binaryEmbed t ᵥ* (A - snapped k A)) j) ≤ N * unitError k := by
    unfold Dual.mag vecMul dotProduct
    refine (centeredRepr_finset_sum_natAbs_le _ _).trans ?_
    have ht (i : Fin N) :
        Dual.mag (binaryEmbed t i * (A - snapped k A) i j) ≤ unitError k := by
      cases h : t i
      · simp only [binaryEmbed,h,Bool.false_eq_true,ite_false,zero_mul]
        simpa [Dual.mag] using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
          (Nat.zero_le (unitError k))
      simpa [binaryEmbed,h,snapped] using snap_error k (A i j)
    exact (Finset.sum_le_sum (fun i _ ↦ ht i)).trans (by simp)
  rw [vecMul_sub,Pi.sub_apply] at hb
  unfold coarseResidual
  rw [sub_sub_sub_comm,add_mul,one_mul,add_comm (N * unitError k)]
  exact (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (snap_error k _) hb)

def actual := binaryEmbed s ᵥ* A + b + sig s

theorem true_equation (i : Fin (depth k)) :
    actual k s A b (slot k i) - (binaryEmbed s ᵥ* A) (slot k i) = b (slot k i) := by
  simp [actual,slot_zero]

theorem true_pass (he : b ∈ support err) : passes k A (actual k s A b) s := by
  intro i
  have h := coarse_error k A (actual k s A b) s (slot k i)
  rw [true_equation] at h
  have hb := GSWOneCircular.fresh_bound k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply
    _ _ b he (slot k i))
  exact (by simpa [Dual.mag,checkRadius] using (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add hb h))

theorem false_bound (he : b ∈ support err) (t : Secret k)
    (ht : passes k A (actual k s A b) t) (i : Fin (depth k)) :
    Dual.mag ((delta k s t ᵥ* A) (slot k i)) ≤ 2 * checkRadius k := by
  let j := slot k i
  have hb := GSWOneCircular.fresh_bound k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply
    _ _ b he j)
  have h₁ := coarse_error k A (actual k s A b) t j
  have h₂ := ht i
  have h₃ := (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add h₁ h₂)
  rw [show slot k i = j from rfl,sub_add_cancel] at h₃
  have h₄ := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add hb h₃)
  rw [show actual k s A b j = (binaryEmbed s ᵥ* A) j + b j by simp [actual,j,slot_zero]] at h₄
  rw [delta,sub_vecMul,Pi.sub_apply]
  change Dual.mag ((binaryEmbed t ᵥ* A) j - (binaryEmbed s ᵥ* A) j) ≤ _
  rw [show (binaryEmbed t ᵥ* A) j - (binaryEmbed s ᵥ* A) j =
    b j - ((binaryEmbed s ᵥ* A) j + b j - (binaryEmbed t ᵥ* A) j) by abel]
  exact h₄.trans (by unfold checkRadius; omega)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
