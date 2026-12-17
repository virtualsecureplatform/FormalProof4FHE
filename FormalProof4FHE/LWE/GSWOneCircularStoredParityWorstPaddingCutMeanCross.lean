import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFloodSecurity

/-! # Two applications of an acceptance test to the ordinary LWE challenge -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)
local notation "thin" => ProbComp.sampleIID (count l) (narrow l)


open Tangent (gate)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
local notation "doubleBatch" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Input dimension l
local notation "halves" => splitEquiv R n (count l) (count l)


def paired (f g : Batch l → Bool) (X : doubleBatch) :=
  f (halves X).1 && g (halves X).2

theorem compiled {f g : Batch l → Bool} {b : ℕ}
    (hf : Builds raw {f} b) (hg : Builds raw {g} b) :
    Builds (inputs dimension l) {paired f g} (b+b+1) := by
  have hl : Builds (inputs dimension l) (pull (fun X ↦ (halves X).1) raw) 0 := by
    apply Builds.wires
    rintro _ ⟨_,⟨⟨i,j,d⟩,rfl⟩,rfl⟩
    exact ⟨(i,Fin.castAdd (count l) j,d),by cases i <;> rfl⟩
  have hr : Builds (inputs dimension l) (pull (fun X ↦ (halves X).2) raw) 0 := by
    apply Builds.wires
    rintro _ ⟨_,⟨⟨i,j,d⟩,rfl⟩,rfl⟩
    exact ⟨(i,Fin.natAdd (count l) j,d),by cases i <;> rfl⟩
  have ha := hl.series (hf.subst (fun X ↦ (halves X).1))
  have hb := hr.series (hg.subst (fun X ↦ (halves X).2))
  simp only [pull,Set.image_singleton,zero_add] at ha hb
  exact combine ha hb (· && ·)

def testBit (f : Batch l → Bool) := fun X ↦ (pure (f X) : ProbComp Bool)

noncomputable def fixedRate (f : Batch l → Bool) (s : Secret l) :=
  Extrapolate.score (Tangent.Twin.fixed (narrow l) (count l) s) (testBit f)

noncomputable def uniformRate (f : Batch l → Bool) :=
  Extrapolate.score ($ᵗ Batch l) (testBit f)

theorem cross_cost (f g : Batch l → Bool) :
    |(𝔼 s, fixedRate f s * fixedRate g s) - uniformRate f * uniformRate g| =
      cost dimension l (paired f g) := by
  have he : Tangent.Twin.run (both (testBit f) (testBit g)) =
      fun X ↦ (pure (paired f g X) : ProbComp Bool) := by
    funext X
    simp only [Tangent.Twin.run,Function.uncurry,both,gate,testBit,paired]
    cases f (halves X).1 <;> simp
  have hh := cross (narrow l) (testBit f) (testBit g)
  rw [he] at hh
  rw [cost,advantage_eq_boolDistAdvantage]
  exact congrArg (fun x : ℝ ↦ |x|) hh.symm

end Mini.Remix.Roll.Wet.Public

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
