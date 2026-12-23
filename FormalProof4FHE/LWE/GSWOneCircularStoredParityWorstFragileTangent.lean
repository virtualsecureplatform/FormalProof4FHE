import FormalProof4FHE.LWE.GSWOneCircularReorderCenter
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileCertificate

/-! # Affine correction about an arbitrary binary guess -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "H" => HalfAt r k
local notation "V" => Fin N → R
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP

def restricted (s : Secret k) : V := hidden e (((Restriction.join e Bool).symm s).1)

def tangent (a : Secret k) : H :=
  tangentAt g PP e (restricted k e a)

def residual (a s : Secret k) : Body k :=
  Layout.cross g N PP (restricted k e s - restricted k e a)

theorem linearize (a : Secret k) (s : Bits (r k)) (b : Bits (N-r k)) :
    Restriction.internal e g PP s - residual k e a (Restriction.join e Bool (s,b)) =
      phaseAt (tangent k e a) s := by
  rw [tangent,Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.evaluate]
  simp only [residual,restricted,Equiv.symm_apply_apply]

theorem prefix_normalize (Z : Batch k) (s : Bits (r k)) (t : H) :
    prefixResponse k f e Z t s = prefixResponse k f e Z (0,phaseAt t s) s := by
  have h := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.normalize
    g PP (prefixTest k f) e (fresh k) Z t s
  unfold sensitivity at h
  unfold prefixResponse
  linarith only [h]

def revise (a s : Secret k) (X : Batch k) : Batch k :=
  (X.1,X.2 - residual k e a s)

def validAt (a s : Secret k) (X : Batch k) :=
  test k f (save (revise k e a s X)) = true

theorem revised_face (a : Secret k) (b : Bits (N - r k)) (s : Bits (r k)) :
    let t := Restriction.join e Bool (s,b)
    expectation (fixedKey t) (fun X ↦ if validAt k f e a t X then (1:ℝ) else 0) =
      𝔼 B, prefixResponse k f e (exterior g PP e b B) (tangent k e a) s := by
  let t := Restriction.join e Bool (s,b)
  let D : ViewObserver k := fun v ↦ prefixTest k f (save (revise k e a t
    (readView g (maskingView g v))))
  have hh := face_law k e b s D
  have he (B : Masks (modulus k) (N - r k) M) :
      onHalf g PP D e (pad e (Worst.internal k e s) + exterior g PP e b B) =
      onHalf g PP (prefixTest k f) e (pad e (0,phaseAt (tangent k e a) s) + exterior g PP e b B) := by
    funext x
    simp only [onHalf,Tangent.Clique.Direct.Reorder.Block.Fixed.shifted,liftObserver,D,
      readView_storeTranscript]
    apply congrArg (prefixTest k f)
    apply congrArg (fun X ↦ save X)
    refine Prod.ext rfl ?_
    simp only [revise,Prod.snd_add,pad,Worst.internal,← linearize k e a s b,t,
      Restriction.internal]
    abel
  simp_rw [he] at hh
  simp_rw [prefix_normalize k f e _ s (tangent k e a)]
  refine Eq.trans ?_ hh
  rw [Extrapolate.score,PartialSearch.event]
  apply congrArg (expectation _)
  funext X
  simp only [validAt,D,prefixTest,liftObserver,probOutput_pure,t,readView_storeTranscript]
  by_cases hx : test k f (save (revise k e a (Restriction.join e Bool (s,b)) X)) = true <;>
    simp [hx,eq_comm]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
