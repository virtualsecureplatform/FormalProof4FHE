import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRetryStep

/-! # Circuits for accepting a recycled answer -/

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
namespace Mini.Remix.Roll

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

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

def Fast (F : TrialRow) (a : ℕ) :=
  ∀ (g : Equation k → T) (_ : g = Prod.snd ∨ ∃ i, g = fun y ↦ y.1 i) (d : Fin ww),
    Builds raw {fun X ↦ (word ww (g (F X))).getLsbD d.val} a

def Cheap (f : Trial k l) (a : ℕ) := Builds raw {f.accept} a ∧ Fast k f.answer a

noncomputable def reuseCost : Polynomial ℕ :=
  let u : Polynomial ℕ := (Polynomial.X+1)^2
  (size+1)*rowPolynomial*u*(rowPolynomial*(0+u*(4*u+2)))

theorem reuse (h : Room) (c : Tape) {G : Batch l → Bool} {a : ℕ}
    (hg : Builds raw {G} a) :
    Builds raw {fun X ↦ G (Recycle.recycle X c)} (reuseCost.eval k + a) := by
  have hx : BatchSize raw (width l) (fun X : Batch l ↦ X) 0 := by
    constructor
    · intro i j
      apply Builds.wires
      rintro _ ⟨a,rfl⟩
      exact ⟨(some i,j,a),rfl⟩
    intro j
    apply Builds.wires
    rintro _ ⟨a,rfl⟩
    exact ⟨(none,j,a),rfl⟩
  have ht := (bundle (recycled (show modulus l = 2^width l by unfold modulus width; rfl) hx c)).series
    (hg.subst (fun X ↦ Recycle.recycle X c))
  simp only [pull,Set.image_singleton,Function.comp_def] at ht
  apply ht.budget
  have hm := poly_mono rowPolynomial h.below
  rw [rowPolynomial_eval,rowPolynomial_eval] at hm
  have hd := h.cols
  have hl := h.below
  simp only [reuseCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_zero,Polynomial.eval_one,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval,
    adder,width,scale]
  gcongr

noncomputable def stepCost (J : Polynomial ℕ) := 3*(reuseCost+J)+3

theorem fast_replace (h : Room) {f : Trial k l} {F : TrialRow} (c : Tape)
    {J : Polynomial ℕ} {a : ℕ} (hf : Cheap k f (J.eval k)) (hF : Fast k F a) :
    Fast k (replace k f F c) ((stepCost J).eval k + a) := by
  intro g hg d
  have u := reuse k h c hf.1
  have v := reuse k h c (hf.2 g hg d)
  have z := combine (combine u v (· && ·)) (combine u (hF g hg d) (fun x y ↦ !x && y)) (· || ·)
  have he (X : Batch l) :
      (word ww (g (replace k f F c X))).getLsbD d.val =
      ((f.accept (Recycle.recycle X c) && (word ww (g (f.answer (Recycle.recycle X c)))).getLsbD d.val) ||
      (!f.accept (Recycle.recycle X c) && (word ww (g (F X))).getLsbD d.val)) := by
    cases hx : f.accept (Recycle.recycle X c) <;> simp [replace,hx]
  simp only [he]
  apply z.budget
  simp only [stepCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat]
  omega

end Mini.Remix.Roll

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
