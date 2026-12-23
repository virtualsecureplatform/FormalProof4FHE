import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveFreeze

/-! # Decomposing full recovery into predictions with fixed selected columns -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open GSWMixedStoredView

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "V" => Fin D → R

variable {U : Type} (tag : Secret k → U) (P : U → Table k) (out : U → Body k)
    (ht : ∀ s j, I j = true → signal (native k) (publicSamples k) s j =
      (binaryEmbed s ᵥ* P (tag s)) j + out (tag s) j)

def code (C : CType) (s : Secret k) : V × U := (binaryEmbed s ᵥ* C,tag s)

def advice (H : HType) (C : CType) (E : AType) (x : Body k) (u : V × U) :=
  freeze k I f (C*H+E - P u.2) ((u.1 ᵥ* H) + (x + out u.2))

include ht in
theorem fixed_hit (H : HType) (C : CType) (E B : AType) (s : Secret k) (x y : Body k) :
    hit k I (adjust k f (slope k I tag P) s) H C E B s (joinBody k I x y) =
    if advice k I f P out H C E x (code k tag C s)
      (save (B,binaryEmbed s ᵥ* B + y + signal (native k) (publicSamples k) s)) = s
    then (1:ℝ) else 0 := by
  have he : joinBody k I ((binaryEmbed s ᵥ* C) ᵥ* H) (binaryEmbed s ᵥ* B) +
      joinBody k I x y + signal (native k) (publicSamples k) s -
      binaryEmbed s ᵥ* slope k I tag P s =
      joinBody k I (((binaryEmbed s ᵥ* C) ᵥ* H) + (x + out (tag s)))
        (binaryEmbed s ᵥ* B + y + signal (native k) (publicSamples k) s) := by
    rw [slope,vec_mix,vecMul_zero]
    funext j
    cases hj : I j
    · simp [joinBody,hj]
    simp only [joinBody,hj,ite_true,Pi.add_apply,Pi.sub_apply,ht s j hj]
    abel
  rw [hit,adjust_save,he,slope,subtract_mask]
  simp only [advice,freeze,raw,readView_storeTranscript,fill,code]

include ht in
theorem fixed_score (H : HType) (C : CType) (E : AType) (s : Secret k) :
    (expectation ($ᵗ AType) fun B ↦ expectation err
      (hit k I (adjust k f (slope k I tag P) s) H C E B s)) =
    expectation err (fun x ↦ score k (advice k I f P out H C E x (code k tag C s)) s) := by
  simp only [advice,freeze_score]
  rw [swap err ($ᵗ AType)]
  apply congrArg (expectation _)
  funext B
  rw [error_split k I]
  apply congrArg (expectation _)
  funext x
  apply congrArg (expectation _)
  funext y
  rw [fixed_hit k I f tag P out ht]
  simp only [advice,freeze,raw,readView_storeTranscript]

noncomputable def byCode (H : HType) (C : CType) (E : AType) (x : Body k) :=
  expectation ($ᵗ Secret k) fun s ↦ score k (advice k I f P out H C E x (code k tag C s)) s

include ht in
theorem fiber_law :
    adjustedRate k I f (slope k I tag P) =
      expectation ($ᵗ CType) fun C ↦ expectation ($ᵗ HType) fun H ↦
        expectation Z fun E ↦ expectation err (byCode k I f tag P out H C E) := by
  unfold adjustedRate indexedGame
  simp only [Correction.Affine.Lossy.check,PartialSearch.event,probOutput_pure,apply_ite ENNReal.toReal,
    ENNReal.toReal_one,ENNReal.toReal_zero,true_eq_decide_iff]
  rw [swap ($ᵗ HType) ($ᵗ CType)]
  apply congrArg (expectation _)
  funext C
  apply congrArg (expectation _)
  funext H
  apply congrArg (expectation _)
  funext E
  rw [swap ($ᵗ AType) ($ᵗ Secret k)]
  unfold byCode
  rw [swap err ($ᵗ Secret k)]
  apply congrArg (expectation _)
  funext s
  exact fixed_score k I f tag P out ht H C E s

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
