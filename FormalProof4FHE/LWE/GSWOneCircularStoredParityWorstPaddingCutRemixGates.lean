import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRemixRecovery

/-! # Compiling the subset sums together with the product table -/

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
namespace Mini.Remix

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (publicSamples k)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Wide" => BatchTranscript R n r₀


open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

theorem poly_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial d x => simp only [Polynomial.eval_monomial]; gcongr

noncomputable def mixCost : Polynomial ℕ :=
  let u : Polynomial ℕ := (Polynomial.X+1)^2
  (size+1)*samplesPoly*u*(rowPolynomial*(0+u*(4*u+2)))

theorem mix_gates (h : Room) (C : Tbl) (c : Tape) :
    Builds raw (pull (fun X : Batch l ↦ publicView k h C (Recycle.recycle X c))
      (batch D N r₀ w)) (mixCost.eval k) := by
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
    ((public_gates k h C).subst (fun X ↦ Recycle.recycle X c))
  simp only [pull,Set.image_image,Function.comp_def,add_zero] at ht
  apply ht.budget
  have hm := poly_mono rowPolynomial h.below
  rw [rowPolynomial_eval,rowPolynomial_eval] at hm
  have hd := h.cols
  have hl := h.below
  simp only [mixCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_zero,Polynomial.eval_one,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval,
    samples_eval,adder,width,scale]
  gcongr

theorem feed_size (hk : 1 ≤ k) (h : Room) (C : Tbl) (a : Tape) (F : Batch l → System k)
    (b : ℕ) (hf : computes k F b) :
    Builds raw (pull (feed k h C a F) (shortWires k)) (mixCost.eval k + (b + systemCost.eval k)) := by
  have ht := (bundle (top_size k)).subst (trimRows k l ∘ F)
  have hs := (mix_gates k h C a).parallel (hf.series ht)
  rw [Disclosure.Selective.Counts.high_width k hk] at hs
  simp only [systemCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval]
  simpa only [shortWires,pull,Set.image_union,Set.image_image,Function.comp_def,feed,
    Disclosure.Selective.Counts.high_width k hk] using! hs

theorem recover_size (hk : 1 ≤ k) (h : Room) (C : Tbl) (a : Tape) (F : Batch l → System k)
    (g : ShortSolver k) (b c : ℕ) (hf : computes k F b)
    (hg : ∀ i, Builds (shortWires k) {fun x ↦ g x i} c) :
    efficient l (recover k h C a F g) (mixCost.eval k + (b + systemCost.eval k) + c) := by
  intro i
  simpa only [pull,Set.image_singleton] using!
    (feed_size k hk h C a F b hf).series ((hg (Fin.castLE h.cols i)).subst (feed k h C a F))

end Mini.Remix

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
