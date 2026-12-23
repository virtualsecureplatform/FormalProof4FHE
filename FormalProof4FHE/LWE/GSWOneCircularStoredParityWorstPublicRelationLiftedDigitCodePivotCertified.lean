import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotCertificate

/-! # Fresh recovery with certificates for the partial output -/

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

open Correction.Affine.Digits.Feedback
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem local_certificate (T : TSet) (f : Guess k) (v : Y) (j : Fin N) (r : ℕ)
    (H : HType) (E : AType) (e : Body k) (C : CType) (t : Secret k)
    (u : Secret k) (A : TSet) (ha : 2^A.card ≤ r * Fintype.card (Y))
    (hs : ∀ w : Secret k, (∀ i ∈ A, w i = u i) →
      agreesOff k T (answerAt k f v j H E e (sig w) C) t) :
    Degree.Certificate (r * Fintype.card (Y)) (matchesOff k T f v j H E e C t) := by
  refine ⟨A.card,_,ha,Degree.subcube u A,⟨u,decide_eq_true (fun _ _ ↦ rfl)⟩,?_⟩
  intro w hw
  have hh := of_decide_eq_true hw
  exact decide_eq_true (hs w hh)

theorem fresh_of_certified (hd : Hard depth) (P : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (P.eval j)) (i : ∀ j, Fin (size j))
    (hc : ∀ l : ∀ j, Fin (dimension j),
      ∃ (R' : Polynomial ℕ) (U : ∀ j, Finset (Fin (dimension j))),
        (∀ j, (U j).card + depth j ≤ size j) ∧ (∀ j, l j ∉ U j) ∧
        ∀ j, certified j (U j) (F j) (pivot (i j)) (l j) (R'.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  have hs : Hard size := Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Suffix.raise
    depth_size Tangent.Clique.Direct.Reorder.Block.fits hd
  apply (pivot_equivalent hs P F hf i).mpr
  choose l hb using fun j ↦ kernel_peak j (F j) (i j)
  obtain ⟨R',U,hu,hl,he⟩ := hc l
  have hh := (few_near_equivalent hd P R' F hf i l U hu hl).mpr (by
    simp_rw [fun j ↦ certified_zero j _ _ _ _ _ (he j),ENNReal.ofReal_zero]
    exact negligible_zero)
  let p : Polynomial ℕ := 2 * (Polynomial.X + 1)^5
  refine negligible_of_le ?_ (scaled p (negligible_ofReal_add
    (scaled 4 hh) (scaled 4 inverse_small)))
  intro j
  have hn : p.eval j = dimension j := by
    simp [p,dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]
  rw [hn]
  simp only [Polynomial.eval_ofNat,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (hb j)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
