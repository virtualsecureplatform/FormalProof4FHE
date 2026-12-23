import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDecision

/-! # Identifying the comparison with ordinary fresh encryption of arbitrary bits -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "Rad" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

open Sum (inl inr)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has BatchSize)
open IntervalCover.Circuit.Gates.Validation (residue residueCost)
open GSWQuadraticPreimageGSW
local notation "W" => width k
local notation "sig" => StoredParity.signal (native k) pub
local notation "col" => Fin.natAdd (publicSamples k)

open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction
open Worst.Fragile (prefixTest prefixResponse prefix_menu)
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)
local notation "g" => native k
variable {r : ℕ → ℕ} (e : LayoutAt r k)
local notation "Ext" => Masks (modulus k) (N - r k) M
local notation "L" => HalfAt r k
local notation "U" => Bits (r k)
local notation "Y" => Bits (N - r k)
local notation "merge" => Restriction.join e Bool
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g pub

open Tangent.Clique.Direct.Complement (mark zero_score real_score)
local notation "layout" => jointLayout (native k) (dimension k) (publicSamples k)

theorem joint_phase (s t : Secret k) :
    phaseMessage layout (binaryEmbed s) (jointMessages g t) =
      gadgetBlock k *ᵥ message k t s := by
  funext j
  unfold count errorCount at j
  refine Fin.addCases (fun i ↦ ?_) (fun c ↦ ?_) j
  · refine Eq.trans ?_ (at_public k (message k t s) i).symm
    simp [phaseMessage,jointLayout,jointMessages,errorCount]
  let a := selfKeyPosition N (native k).levels c
  have he : selfKeyColumn a.1 a.2.1 a.2.2 = c := by
    simp only [a,selfKeyColumn,selfKeyPosition,Prod.mk.eta,Equiv.apply_symm_apply]
  have hh (u : Fin N) (v : Fin (N+1)) (d : Fin (native k).levels) :
      phaseMessage layout (binaryEmbed s) (jointMessages g t) (levelRow k (u,v) d) =
        (gadgetBlock k *ᵥ message k t s) (levelRow k (u,v) d) := by
    rw [at_level]
    cases v using Fin.cases with
    | zero =>
      cases ht : t u <;>
        simp [phaseMessage,jointLayout,jointMessages,levelRow,errorCount,selfKeyLayout,
          selfKeyMessages,TFHE.Gadget.Base.gadget,message,binaryEmbed,ht,show (native k).base = 2 by rfl]
    | succ v =>
      cases ht : t u <;> cases hs : s v <;>
        simp [phaseMessage,jointLayout,jointMessages,levelRow,errorCount,selfKeyLayout,
          selfKeyMessages,TFHE.Gadget.Base.gadget,message,binaryEmbed,ht,hs,show (native k).base = 2 by rfl]
  simpa only [levelRow,he] using! hh a.1 a.2.1 a.2.2

theorem observe_mark (D : ViewObserver k) (s t : Secret k) :
    observe k D s t = Extrapolate.score (Twin.fixed (fresh k) M s) (mark g pub D t) := by
  unfold observe Extrapolate.score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  simp only [fixedRealView,GSWBinaryRandomization.realView,Twin.fixed,bind_assoc,pure_bind]
  let J := Equiv.addRight (maskShift layout (jointMessages g t))
  conv_lhs => rw [← evalDist_bind_bijective_uniform_cross J J.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun u ↦ ?_
  apply congrArg evalDist
  unfold mark liftObserver
  apply congrArg D
  apply congrArg (storeTranscript g)
  change replaceMessage k s t (J A,binaryEmbed s ᵥ* J A + sig s + u) =
    freshTranscript layout (binaryEmbed s) (jointMessages g t) A u
  rw [freshTranscript_eq_normalized]
  refine Prod.ext rfl ?_
  change binaryEmbed s ᵥ* J A + sig s + u - sig s + gadgetBlock k *ᵥ message k t s =
    binaryEmbed s ᵥ* J A + phaseMessage layout (binaryEmbed s) (jointMessages g t) + u
  rw [joint_phase]
  abel

theorem observe_blank (D : ViewObserver k) (s : Secret k) :
    observe k D s (blank k) =
      Extrapolate.score (Twin.fixed (fresh k) M s) (liftObserver g N pub D) := by
  rw [observe_mark]
  have hs : stamp g pub (blank k) = 0 := by
    have hz : jointMessages (p := pub) g (blank k) = 0 := by
      funext j
      unfold errorCount at j
      refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;>
        simp [jointMessages,selfKeyMessages,binaryEmbed,blank] <;> rfl
    rw [stamp,hz]
    apply Prod.ext
    · ext i j; simp [maskShift]
    ext j; simp [bodyShift]
  apply congrArg (Extrapolate.score _)
  funext x
  rw [mark,hs,add_zero]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
