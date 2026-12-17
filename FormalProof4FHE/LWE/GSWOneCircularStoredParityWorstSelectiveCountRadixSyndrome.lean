import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixManySolutions

/-! # Grouping successful recoveries by an external SIS syndrome -/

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
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)

open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

variable (G : Response k)

variable (s : Secret k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active (ones ceiling concentration)
variable (C : Seed k)

open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (Q : Polynomial ℕ)
local notation "factor" => (((Q.eval k : ℕ) : ℝ) + 1)

variable {l : ℕ} (tag : Secret k → Fin l → Bool) (m : ℕ)
variable (A : Table k) (b : Record k → Body k)

open Correction.Affine.Rigidity.Public.Rows (witness index)
open Correction.Affine.Rigidity.Public.Rows.Projection
open TFHE.NoiseBounds
variable (H : Matrix (Fin (size k)) (Fin (count k)) (ZMod (modulus k))) (E : Table k)
local notation "Y₀" => (embedRows k C * H + E)

variable (J : HSeed k) (y : Body k)


variable (W : Columns k)

noncomputable def syndromeCode : Reduced k ≃ (Fin (scale k ^ 4) → Bool) :=
  Fintype.equivOfCardEq (by
    unfold Reduced Vec
    rw [Fintype.card_fun,Fintype.card_fun,ZMod.card,Fintype.card_bool,Fintype.card_fin,
      Fintype.card_fin,modulus,depth,← pow_mul]
    congr 1
    ring)

noncomputable def syndromeTag (t : Secret k) :=
  syndromeCode k (asMatrix k W *ᵥ candidate k (save (A,0)) t)

def syndromeSize (j : ℕ) := 2^(dimension j - 2 * scale j ^ 4)

theorem syndrome_room (hk : 31 ≤ k) : room k (scale k ^ 4) (syndromeSize k) := by
  have hn : 2 * scale k ^ 4 ≤ N := by
    rw [dimension_exact]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold scale; omega) (by decide))
  have hq : quota k ≤ 2^(scale k ^ 4) :=
    (Nat.le_mul_of_pos_right _ (by unfold scale; positivity)).trans
      ((quota_saving k (by omega)).trans (Nat.pow_le_pow_right (by decide) (charge_bound k hk)))
  unfold room syndromeSize
  refine (Nat.mul_le_mul_left _ hq).trans ?_
  rw [← pow_add,← pow_add,show scale k ^ 4 + (N - 2 * scale k ^ 4) + scale k ^ 4 = N by omega]

theorem syndrome_solves (hk : 11 ≤ k) (he : E ∈ support Z)
    (h : shared k f s C Q (syndromeTag k Y₀ W) m Y₀ b)
    (t : Secret k) (ht : t ∈ peers k f s C Q (syndromeTag k Y₀ W) Y₀ b)
    (hne : t ≠ s) : Solves k W (pairVector k s Y₀ t) := by
  obtain ⟨htag,hc,_⟩ := peer_facts k f s C Q _ m Y₀ b h t ht
  refine ⟨?_,pair_short k s C H E hk he t hc,?_⟩
  · intro hz
    exact hne (pair_injective k s Y₀ (hz.trans (by rw [pairVector,sub_self])))
  rw [pairVector,mulVec_sub,sub_eq_zero]
  exact (syndromeCode k).injective htag

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
