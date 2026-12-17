import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixBlockGame

/-! # Short SIS witnesses from pairs sharing a compressed linear part -/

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


theorem peer_radius (hk : 11 ≤ k) : 2 * (N * narrowPrecision k) ≤ wideRadius k := by
  rw [dimension_exact,narrowPrecision,wideRadius,GSWOneCircular.weight,radius,← pow_add]
  have hs : 12 ≤ scale k := by unfold scale; omega
  have ht : scale k ≤ 2^(scale k) := (Nat.lt_two_pow_self).le
  calc
    _ = 2^2 * scale k ^ 9 := by ring
    _ ≤ 2^2 * (2^scale k)^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have he : 12 * scale k ≤ scale k ^ 2 := by nlinarith
      omega

def pairVector (t : Secret k) : Solution k :=
  candidate k (save (A,0)) t - candidate k (save (A,0)) s

theorem pair_eq (t : Secret k) (y : Body k) :
    pairVector k s A t = candidate k (save (A,y)) t - candidate k (save (A,y)) s := by
  funext i
  rcases i with _|a|c <;>
    simp only [pairVector,Pi.sub_apply,candidate,witness,Sum.elim_inl,Sum.elim_inr,
      Affine.Rigidity.Public.Rows.Projection.residual,raw,readView_storeTranscript,
      Function.comp_apply,sub_sub_sub_cancel_left]

theorem pair_injective : Function.Injective (pairVector k s A) := by
  have hp : 1 < modulus k := by
    unfold modulus
    exact one_lt_pow₀ (by decide) (by unfold scale; positivity)
  let _ : Fact (1 < modulus k) := ⟨hp⟩
  intro t u h
  have he := sub_left_inj.mp h
  funext i
  have ht := congrFun he (.inr (.inl i))
  cases ha : t i <;> cases hb : u i <;> simp_all [candidate,witness,binaryEmbed]

theorem pair_short (hk : 11 ≤ k) (he : E ∈ support Z) (t : Secret k)
    (hc : counts k C t = counts k C s) : Short k (pairVector k s Y₀ t) := by
  have hz : (LatticeCrypto.centeredRepr (0:R)).natAbs ≤ wideRadius k := by
    simpa using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
      (Nat.zero_le (wideRadius k))
  have hu : (LatticeCrypto.centeredRepr (1:R)).natAbs ≤ wideRadius k := by
    have h := centeredRepr_natCast_natAbs_le (q := modulus k) 1
    rw [Nat.cast_one] at h
    exact h.trans (Nat.succ_le_of_lt (by unfold wideRadius GSWOneCircular.weight radius; positivity))
  rintro (_|i|j)
  · simp only [pairVector,Pi.sub_apply,candidate,witness,Sum.elim_inl,sub_self,hz]
  · simp only [pairVector,Pi.sub_apply,candidate,witness,Sum.elim_inr,Sum.elim_inl]
    cases ht : t i <;> cases hs : s i <;>
      simp [binaryEmbed,ht,hs,hz,hu,LatticeCrypto.centeredRepr_natAbs_neg]
  simp only [pairVector,Pi.sub_apply,candidate,witness,Sum.elim_inr,Affine.Rigidity.Public.Rows.Projection.residual,
    raw,readView_storeTranscript,Function.comp_apply,sub_sub_sub_cancel_left,
    vecMul_add,← vecMul_vecMul,counts_eq,hc,Pi.add_apply,add_sub_add_left_eq_sub]
  refine (centeredRepr_sub_natAbs_le _ _).trans ?_
  exact (Nat.add_le_add (small k s E he _) (small k t E he _)).trans
    (by rw [← two_mul]; exact peer_radius k hk)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
