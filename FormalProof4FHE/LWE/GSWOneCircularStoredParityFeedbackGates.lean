import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedback

/-! # Boolean circuits for repeated evaluation of the feedback map -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Gates
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (Monomial monomialValue)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)


open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Validation (select)
local notation "W" => width k
local notation "S" => Circuit.wires k

def state (a : Guess k) : Signals (View k) := S ∪ Set.range fun i v ↦ a v i

theorem mask (a : Guess k) (c : Bool) (u : Monomial N) (w : R) (i : Fin N) :
    Has (state k a) W (fun v ↦ column k c u w (a v) i) W := by
  have hh (l : Fin N) (z : R) :
      Has (state k a) W (fun v ↦ if a v l then z else 0) W := by
    have h : Builds (state k a) {fun v ↦ a v l} 0 := .wires
      (Set.singleton_subset_iff.mpr (Or.inr ⟨l,rfl⟩))
    simpa only [zero_add,mul_one] using! select h (constant (w := W) z)
  cases u with
  | zero => exact (constant _).budget (Nat.zero_le _)
  | linear l => exact (constant _).budget (Nat.zero_le _)
  | quadratic l r =>
    cases c
    · by_cases hi : i = r
      · subst i; simpa [column] using hh l (-w)
      simp only [column,Bool.false_eq_true,ite_false,Pi.single_eq_of_ne hi]
      exact (constant _).budget (Nat.zero_le _)
    by_cases hi : i = l
    · subst i; simpa [column] using hh r (-w)
    simp only [column,ite_true,Pi.single_eq_of_ne hi]
    exact (constant _).budget (Nat.zero_le _)

variable (p : Plan k)

def raw (a : Guess k) (v : View k) : Batch k :=
  ((read v).1 + delta k p (a v),(read v).2)

theorem raw_size (a : Guess k) : BatchSize (state k a) W (raw k p a) (W + adder W) := by
  have hi : Builds (state k a) S 0 := .wires Set.subset_union_left
  constructor
  · intro i j
    have hm : Has (state k a) W (fun v ↦ (read v).1 i j) 0 :=
      .series hi ((Homogeneous.Gates.input k).mask i j)
    simpa only [zero_add] using! plus (show modulus k = 2^W by unfold modulus; rfl) hm
      (mask k a (p j) (shape (native k) N (publicSamples k) j)
        (GSWMixedStoredView.weight (native k) N (publicSamples k) j) i)
  intro j
  exact (Builds.series hi ((Homogeneous.Gates.input k).body j)).budget (Nat.zero_le _)

def unitCost (b : ℕ) := (N+1)*M*W*(W+adder W) + N*b

variable {b : ℕ} (f : Guess k) (hf : ∀ i, Builds (Circuit.wires k) {fun v ↦ f v i} b)
include hf

theorem round (a : Guess k) :
    Builds (state k a) (state k (fun v ↦ step k p f v (a v))) (unitCost k b) := by
  let g := fun v ↦ query k p v (a v)
  have he : pull g S = pull (raw k p a) (batch (modulus k) N M W) := by
    unfold Circuit.wires stored pull
    rw [Set.image_image]
    simp only [g,query,Function.comp_def,readView_storeTranscript,raw]
  have h := (bank (fun i v ↦ f v i) hf).subst g
  unfold pull at h
  rw [Fintype.card_fin,← Set.range_comp] at h
  have ht : Builds (state k a) (pull g S) ((N+1)*M*W*(W+adder W)) := by
    rw [he]
    exact bundle (raw_size k p a)
  simpa only [zero_add] using! Builds.parallel
    (Builds.wires (show S ⊆ state k a from Set.subset_union_left)) (Builds.series ht h)

def run (a : Secret k) (t : ℕ) : Guess k := fun v ↦ (step k p f v)^[t] a

theorem repeated (a : Secret k) (t : ℕ) :
    Builds S (state k (run k p f a t)) (t * unitCost k b) := by
  induction t with
  | zero =>
    have hc := bank (fun i (_ : View k) ↦ a i) (fun i ↦ Builds.constant S (a i))
    simpa only [mul_zero,zero_mul,zero_add] using!
      Builds.parallel (Builds.wires (show S ⊆ S from Set.Subset.rfl)) hc
  | succ t ih =>
    rw [Nat.succ_mul]
    have he : run k p f a (t+1) = fun v ↦ step k p f v (run k p f a t v) := by
      funext v
      exact Function.iterate_succ_apply' _ _ _
    rw [he]
    exact .series ih (round k p f hf _)

noncomputable def budget (P T : Polynomial ℕ) :=
  let w := (Polynomial.X + 1)^2
  T*((size+1)*rowPolynomial*w*(w+w*(4*w+2)) + size*P)

omit hf in
theorem eval (P T : Polynomial ℕ) :
    (budget P T).eval k = T.eval k * unitCost k (P.eval k) := by
  simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,size_eq,rowPolynomial_eval]
  rfl

theorem output (a : Secret k) (t : ℕ) (i : Fin N) :
    Builds S {fun v ↦ run k p f a t v i} (t * unitCost k b) := by
  have h : Builds (state k (run k p f a t)) {fun v ↦ run k p f a t v i} 0 :=
    .wires (Set.singleton_subset_iff.mpr (Or.inr ⟨i,rfl⟩))
  simpa only [add_zero] using! Builds.series (repeated k p f hf a t) h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Gates
