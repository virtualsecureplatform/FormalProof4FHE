import FormalProof4FHE.LWE.GSWOneCircularPairedCompressionMasks

/-! # Changing the secret used with the second mask -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedCompression

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open NativeCoupled (index mirror layout response sample common)
open NativeExtend (medium)
open LeftoverHash (binarySubsetSum)
open NativeBias (uniform_average iid_average)
open NativeLinearHint (signals advantageAt reroll offset)
open Restriction (join Masks)
open Sketch (accept)
open BoundedMoment
open Extrapolate (score)

/-! ## A uniform matrix and all responses of the original paired game -/

section

variable {n d q m : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Mask" => Masks q n m
local notation "Box" => Fin n → Masks q n m
local notation "Wide" => Masks q n ((n+1)*m)
local notation "Long" => Fin ((n+1)*m) → ZMod q
local notation "Reader" => BatchTranscript (ZMod q) n ((n+1)*m) ×
  BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool
local notation "IID" => ProbComp.sampleIID ((n+1)*m)

noncomputable def pay (E : Box) (F : Reader) (B : Mask) (M : Wide) (s t : K) (e f : Long) :=
  accept (observe E F B M (binaryEmbed s ᵥ* (M - correction E) + e)
    (binaryEmbed t ᵥ* other B M + f))

noncomputable def noiseMean [NeZero q] (χ : ProbComp Q) (J : (Long) → (Long) → ℝ) :=
  expectation (IID χ) fun f ↦ expectation (IID χ) fun e ↦ J e f

theorem ordinary_mask (E T : Box) (F : Reader) (A B : Mask) (s t : K) (e f : Long) :
    pay E F B (layout (A,T) + correction E) s t e f =
      accept (F (response T A s e,response (mirror E T) B t f)) := by
  simp only [pay,observe,add_sub_cancel_right,mirror_eq,response]

variable [NeZero q]

theorem ordinary (χ : ProbComp Q) (E : Box) (F : Reader) (s t : K) :
    sample χ E F s t =
      𝔼 B : Mask, 𝔼 M : Wide, noiseMean χ (pay E F B M s t) := by
  simp only [sample,noiseMean,HelperEntropy.exchange]
  refine Finset.expect_congr rfl fun B _ ↦ ?_
  let J := fun M ↦ noiseMean χ (pay E F B M s t)
  have h : (𝔼 M, J M) = 𝔼 M, J (M + correction E) :=
    (Fintype.expect_equiv (Equiv.addRight (correction E)) _ J (fun _ ↦ rfl)).symm
  change _ = 𝔼 M, J M
  rw [h,NativeCoupled.split_avg]
  simp only [J,noiseMean,ordinary_mask]

end

/-! ## Changing the secret with both complete public masks retained -/

section

variable {n d q m : ℕ}
local notation "K" => Bits n
local notation "Key" => Fin n → Fin d → ZMod q
local notation "Project" => Fin n → Bits d
local notation "Box" => Fin n → Masks q n m
local notation "Wide" => Masks q n ((n+1)*m)
local notation "Long" => Fin ((n+1)*m) → ZMod q
local notation "Reader" => BatchTranscript (ZMod q) n ((n+1)*m) ×
  BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool
local notation "Seeds" => Masks q d ((d+1)*m)
local notation "Thin" => Masks q n ((d+1)*m)
local notation "Base" => Masks q d m
local notation "Data" => Masks q n m × Masks q n ((n+1)*m)

def compress (H : Seeds) (a : Base) (X : Key) (Y : Project) (D : Thin) (C : Wide) : Data :=
  let U := Matrix.of X * H + D
  ((pack.symm U).1,embed Y * across a U + C)

/-- Keep Z as both public matrices. Compute the two response vectors
using the matrices in W. The experiment uses W = Z before removing small errors. -/
noncomputable def splice (E : Box) (F : Reader) (Z W : Data) (s t : K) (e f : Long) :=
  accept (observe E F Z.1 Z.2 (binaryEmbed s ᵥ* (W.2 - correction E) + e)
    (binaryEmbed t ᵥ* other W.1 W.2 + f))

theorem same (E : Box) (F : Reader) (Z : Data) (s t : K) :
    splice E F Z Z s t = pay E F Z.1 Z.2 s t := rfl

theorem splice_eq (E : Box) (F : Reader) (Z : Data) (H : Seeds) (a : Base)
    (X : Key) (Y : Project) (s t : K) (e f : Long) :
    splice E F Z (compress H a X Y 0 0) s t e f =
      translated E F s Z.1 Z.2
        ((binaryEmbed s ᵥ* embed Y) ᵥ* across a (Matrix.of X * H) + e)
        (spread Y ((binaryEmbed t ᵥ* Matrix.of X) ᵥ* H) + f) := by
  simp only [splice,compress,add_zero,factor_left,factor_right,translated,sub_add_eq_add_sub]

variable [NeZero q] {L : Type} [Fintype L] (k : ℕ)
local notation "half" => (1 / 2 : ℝ)^k

theorem split_point (E : Box) (F : Reader) (H : Seeds) (a : Base)
    (Y : Project) (D : Thin) (C : Wide) (e f : Long)
    (z : K → L) (hz : Covers E F z)
    (hc : Fintype.card L * (n+1)^d * q^d * 2^(2*k) ≤ 2^n) :
    |(𝔼 s, 𝔼 X, splice E F (compress H a X Y D C) (compress H a X Y 0 0) s s e f) -
      𝔼 s, 𝔼 t, 𝔼 X, splice E F (compress H a X Y D C) (compress H a X Y 0 0) s t e f| ≤
        half + half := by
  simp only [splice_eq]
  exact separation k E F Y (fun X ↦ (compress H a X Y D C).1)
    (fun X ↦ (compress H a X Y D C).2)
    (fun X v ↦ v ᵥ* across a (Matrix.of X * H) + e)
    (fun _ w ↦ spread Y (w ᵥ* H) + f) z hz hc

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedCompression
