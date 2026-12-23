import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotExchangeGates

/-! # Completable partial binary witnesses give projected SIS solutions -/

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



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
local notation "TSet" => Finset (Fin N)
local notation "Depth" => Fin (depth k)

variable (T : Finset (Fin (dimension k))) (ht : T.card + depth k ≤ size k)

def agreesOff (t u : Secret k) := ∀ i, i ∉ T → t i = u i

def completable (j : Fin N) (C : CType) (t : Secret k) :=
  ∃ u, u j = true ∧ imageOf k C u = 0 ∧ agreesOff k T t u

def omitRows (t : Secret k) : Fin N → R := fun i ↦ if i ∈ T then 0 else binaryEmbed t i

theorem omitted_solves (j : Fin N) (hj : j ∉ T) (X : CType) (B : Columns k) (t : Secret k)
    (h : completable k T j (injectSIS k T ht X B) t) :
    Solves k B (pad k (omitRows k T t)) := by
  obtain ⟨u,hu,hc,he⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro hz
    have hh := congrFun hz (inr (inl j))
    let _ : Fact (1 < modulus k) := ⟨by unfold modulus; exact one_lt_pow₀ (by decide) (by unfold scale; positivity)⟩
    simp [pad,omitRows,hj,binaryEmbed,he j hj,hu] at hh
  · have hz : (LatticeCrypto.centeredRepr (0:R)).natAbs ≤ wideRadius k := by
      simpa using (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
        (Nat.zero_le (wideRadius k))
    have hb : (LatticeCrypto.centeredRepr (1:R)).natAbs ≤ wideRadius k := by
      have hp := TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := modulus k) 1
      rw [Nat.cast_one] at hp
      exact hp.trans (Nat.succ_le_of_lt (by unfold wideRadius GSWOneCircular.weight radius; positivity))
    rintro (_|i|_)
    · exact hz
    · by_cases hi : i ∈ T <;> cases hti : t i <;> simp [pad,omitRows,hi,binaryEmbed,hti,hz,hb]
    exact hz
  funext l
  let C := injectSIS k T ht X B
  let z := (frame k T ht C).axis l
  have hp : binaryEmbed u ⬝ᵥ (C *ᵥ z) = 0 := by
    rw [dotProduct_mulVec,show binaryEmbed u ᵥ* C = 0 from hc,zero_dotProduct]
  have hq (i) : (C *ᵥ z) i = if i ∈ T then 0 else B (inr (inl i)) l := by
    change projectedRow k T ht C i l = _
    unfold C
    rw [inject_projection]
    split <;> rfl
  simp only [mulVec,dotProduct,asMatrix,pad,Fintype.sum_sum_type,Sum.elim_inl,
    Sum.elim_inr,mul_zero,Finset.sum_const_zero,zero_add,add_zero,Pi.zero_apply]
  refine Eq.trans ?_ hp
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [hq]
  by_cases hi : i ∈ T
  · simp [omitRows,hi]
  simp [omitRows,hi,binaryEmbed,he i hi,mul_comm]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
