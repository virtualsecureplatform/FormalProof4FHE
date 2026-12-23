import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectivePieces
import FormalProof4FHE.LWE.GSWOneCircularStoredParityBinaryControls

/-! # Reading all controls incident to a set of secret bits -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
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
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open IntervalCover.Circuit.Gates (samples)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
open scoped Classical

variable {T U : ℕ → Type} [∀ j, Fintype (T j)] [∀ j, Fintype (U j)]
    (J : ∀ j, Fin (count j) → Bool) (r : ℕ → ℕ)
    (obs : ∀ j, Batch j → T j) (G : ∀ j, T j → Plan j (r j))
    (decode : ∀ j, T j → Secret j)
    (hp : ∀ j, partialRead j (J j) (obs j) (G j))
    (B : Polynomial ℕ) (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j))
    (hg : ∀ j X, F j (storeTranscript (native j) (n := dimension j) (p := publicSamples j) X) =
      decode j (obs j X))

include hp hf hg in
theorem piece_secure (hl : Hard size)
    (tag : ∀ j, Secret j → U j) (P : ∀ j, U j → Table j) (out : ∀ j, U j → Body j)
    (ht : ∀ j s l, J j l = true →
      signal (native j) (publicSamples j) s l = (binaryEmbed s ᵥ* P j (tag j s)) l + out j (tag j s) l)
    (u : ℕ → ℕ) (hu : ∀ j, Fintype.card (U j) ≤ 2^(u j))
    (hr : ∀ᶠ j in Filter.atTop, scale j ^ 5 + u j + r j + j ≤ dimension j) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (adjust_transfer hl B J F hf
    (fun j ↦ slope j (J j) (tag j) (P j)))
    (scaled (samples+1) DiscreteGaussianTail.half_pow_negligible))
  filter_upwards [hr] with j hj
  apply ENNReal.ofReal_le_ofReal
  have h := piece_bound j (J j) (F j) (obs j) (G j) (decode j) (hp j) (hg j)
    (tag j) (P j) (out j) (ht j)
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans
    (add_le_add le_rfl (h.trans (estimate j (hu j) hj)))



open Correction.Affine.Digits.BinaryControls (visible menu card decompose hidden)
open Correction.Affine (genuine applyShift cross)

noncomputable def incident (S : Finset (Fin N)) (j : Fin M) : Bool := decide (visible k S j)

theorem incident_affine (S : Finset (Fin N)) :
    ∃ tag : Secret k → Affine.Digits.BinaryControls.menu k S, ∀ s j, incident k S j = true →
      signal (native k) (publicSamples k) s j =
        (binaryEmbed s ᵥ* ((Affine.genuine k).1 + (tag s).val.1)) j + (tag s).val.2 j := by
  choose z hz he using decompose k S
  refine ⟨fun s ↦ ⟨z s,hz s⟩,?_⟩
  intro s j hj
  have hs := congrFun (he s) j
  rw [Pi.add_apply,hidden k S s j (of_decide_eq_true hj),add_zero] at hs
  have h := congrFun (congrArg Prod.snd (Correction.Affine.split_signal k (s,0))) j
  change signal (native k) (publicSamples k) s j =
    (applyShift k (Affine.genuine k) s).2 j + cross k s j at h
  rw [h,← hs,vecMul_add]
  simp only [Affine.genuine,applyShift,Pi.add_apply,add_zero,add_assoc]

include hf hg in
theorem incident_secure (hl : Hard size) (S : ∀ j, Finset (Fin (dimension j)))
    (h : ∀ j, partialRead j (incident j (S j)) (obs j) (G j))
    (hr : ∀ᶠ j in Filter.atTop, (S j).card + r j + j ≤ scale j ^ 5) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  choose tag ht using fun j ↦ incident_affine j (S j)
  refine piece_secure (U := fun j ↦ Affine.Digits.BinaryControls.menu j (S j)) (fun j ↦ incident j (S j)) r obs G decode
    h B F hf hg hl tag (fun j u ↦ (Affine.genuine j).1 + u.val.1) (fun _ u ↦ u.val.2)
    ht (fun j ↦ (S j).card) ?_ ?_
  · intro j
    rw [Fintype.card_coe]
    exact Affine.Digits.BinaryControls.card j (S j)
  filter_upwards [hr] with j hj
  have hn : dimension j = 2 * scale j ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  omega

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
