import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeList

/-! # Counting arbitrary answers selected from the matrix, target and coins -/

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


/-- The syndrome uses exactly half the bits of the secret. -/
def capacity := 2 ^ (scale k ^ 5 - k)

theorem capacity_bound :
    (Fintype.card (Y × Fin (capacity k)) : ℝ) / (2:ℝ)^N ≤ (1/2:ℝ)^k := by
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,div_pow,one_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  have ht : k ≤ scale k ^ 5 := le_trans (show k ≤ scale k by unfold scale; omega)
    (Nat.le_self_pow (by decide : 5 ≠ 0) _)
  suffices modulus k ^ D * capacity k * 2^k = 2 ^ N by exact_mod_cast this.le
  unfold modulus size capacity
  rw [← pow_mul, ← pow_add, ← pow_add, hn]
  congr 1
  rw [← pow_add,show 2+3 = (5:ℕ) by decide]
  omega

abbrev Answers := HType → AType → Body k → Key → Fin (capacity k) → Secret k

def listed (g : Answers k) (H : HType) (E : AType) (e : Body k) (p : Key)
    (s : Secret k) : Prop := ∃ i, g H E e p i = s

theorem listed_bound (g : Answers k) (H : HType) (E : AType) (e : Body k) (C : CType) :
    (expectation secrets fun s ↦
      if listed k g H E e (C,imageOf k C s) s then (1:ℝ) else 0) ≤ (1/2:ℝ)^k := by
  let idx := fun s ↦ if h : listed k g H E e (C,imageOf k C s) s then
    Classical.choose h else (⟨0, by unfold capacity; positivity⟩ : Fin (capacity k))
  refine le_trans ?_ ((fixed_guess k (fun s ↦ (imageOf k C s,idx s))
    (fun t ↦ g H E e (C,t.1) t.2)).trans (capacity_bound k))
  apply Span.mono_E
  intro s
  by_cases h : listed k g H E e (C,imageOf k C s) s
  · simp only [idx,dite_eq_left h,ite_eq_left h,Classical.choose_spec h,ite_true,le_refl]
  rw [ite_eq_right h]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
