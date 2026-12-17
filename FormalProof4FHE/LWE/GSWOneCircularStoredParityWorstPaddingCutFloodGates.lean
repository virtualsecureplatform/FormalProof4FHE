import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFloodAdvice

/-! # Compiling the fixed error translation -/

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
namespace Mini.Remix.Roll.Wet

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


open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

noncomputable def addCost : Polynomial ℕ :=
  let u : Polynomial ℕ := (Polynomial.X+1)^2
  (size+1)*rowPolynomial*u*(u*(4*u+2))

theorem translate (h : Room) (u : Err) {G : Batch l → Bool} {a : ℕ}
    (hg : Builds raw {G} a) : Builds raw {G ∘ shift u} (addCost.eval k+a) := by
  have hx : BatchSize raw (width l) (fun X : Batch l ↦ X) 0 :=
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input
  have hy : BatchSize raw (width l) (shift u) (adder (width l)) := by
    constructor
    · intro i j
      exact (hx.1 i j).budget (Nat.zero_le _)
    intro j
    simpa only [zero_add] using! plus (show modulus l = 2^width l by unfold modulus width; rfl)
      (hx.2 j) (constant (u j))
  have ht := (bundle hy).series (hg.subst (shift u))
  simp only [pull,Set.image_singleton] at ht
  apply ht.budget
  have hm := poly_mono rowPolynomial h.below
  rw [rowPolynomial_eval,rowPolynomial_eval] at hm
  have hd := h.cols
  have hl := h.below
  simp only [addCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval,
    adder,width,scale]
  gcongr

theorem cheap_shift (h : Room) {f : Trial k l} {J : Polynomial ℕ} (u : Err)
    (hf : Cheap k f (J.eval k)) :
    Cheap k (shifted k f u) ((addCost+J).eval k) := by
  rw [Polynomial.eval_add]
  exact ⟨translate k h u hf.1,fun g hg d ↦ translate k h u (hf.2 g hg d)⟩

end Mini.Remix.Roll.Wet

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
