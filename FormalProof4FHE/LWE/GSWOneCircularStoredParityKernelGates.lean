import FormalProof4FHE.LWE.GSWOneCircularStoredParityHomogeneous

/-! # A single uniform high-digit relation with no right-hand side -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Homogeneous.Gates
open GSWSelfKey Prediction GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval queryCost)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Digits.Kernel (spike pack)

variable (k : ℕ) {P : Polynomial ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "j₀" => Swap.first k
local notation "read" => unpack (native k) (publicSamples k)
local notation "I" => Option (Fin N)
local notation "T" => ZMod (2^k)
local notation "S" => Circuit.wires k

noncomputable def budget (P : Polynomial ℕ) :=
  let w := (Polynomial.X + 1)^2
  let c := w * (4*w + 2)
  (size+1)*rowPolynomial*w*(w*(2*c)+c) + P

theorem eval (P : Polynomial ℕ) : (budget P).eval k =
    (N+1)*M*W*(scaleCost W + adder W) + P.eval k := by
  simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,size_eq,rowPolynomial_eval]
  rfl

theorem input : BatchSize S W read 0 := by
  constructor
  · intro i j
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact ⟨_,⟨(some i,j,u),rfl⟩,rfl⟩
  · intro j
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact ⟨_,⟨(none,j,u),rfl⟩,rfl⟩

def raw (i : Fin N) (v : View k) : Batch k :=
  ((read v).1 - spike k i ((read v).2 j₀),Function.update (read v).2 j₀ 0)

theorem raw_size (i : Fin N) : BatchSize S W (raw k i) (scaleCost W + adder W) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  constructor
  · intro l j
    have hh : Has S W (fun v ↦ spike k i ((read v).2 j₀) l j) 0 := by
      by_cases hj : j = j₀
      · by_cases hl : l = i
        · simp only [spike,of_apply,hj,hl,ite_true]
          exact (input k).body _
        simp only [spike,of_apply,hj,hl,ite_true,ite_false]
        exact constant _
      simp only [spike,of_apply,hj,ite_false]
      exact constant _
    simp only [raw,sub_eq_add_neg]
    exact (plus hq ((input k).mask l j) (negate hq hh)).budget (by omega)
  · intro j
    by_cases hj : j = j₀
    · simp only [raw,hj,Function.update_self]
      exact (constant _).budget (Nat.zero_le _)
    simp only [raw,Function.update_of_ne hj]
    exact ((input k).body j).budget (Nat.zero_le _)

theorem clear_size (i : Fin N) :
    Builds S (pull (clear k i) S) ((N+1)*M*W*(scaleCost W + adder W)) := by
  have he : pull (clear k i) S = pull (raw k i) (batch (modulus k) N M W) := by
    unfold Circuit.wires stored pull clear raw
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  rw [he]
  exact bundle (raw_size k i)

theorem erase_size (F : Guess k) (a : I) (l : Fin N)
    (hf : Builds S {fun x ↦ F x l} (P.eval k)) :
    Builds S {fun x ↦ erase k F a x l} ((budget P).eval k) := by
  rw [eval]
  cases a with
  | none => exact hf.budget (Nat.le_add_left _ _)
  | some i =>
    have h := hf.subst (clear k i)
    rw [show pull (clear k i) {fun x ↦ F x l} = {(fun x ↦ F x l) ∘ clear k i}
      from Set.image_singleton] at h
    exact Builds.series (clear_size k i) h

theorem fill_size (F : Guess k) (a : I) (b : T) (l : Fin N)
    (hf : Builds S {fun x ↦ F x l} (P.eval k)) :
    Builds S {fun x ↦ fill k F a b x l} ((queryPoly P).eval k) := by
  rw [query_eval]
  cases a with
  | none => exact hf.budget ((Nat.le_add_left _ _).trans (Nat.le_succ _))
  | some i =>
    exact (translate (native k) (publicSamples k)
      (show modulus k = 2^W by unfold modulus; rfl) _ hf
      (spike k i (pack k b),Pi.single j₀ (pack k b))).budget (Nat.le_succ _)

def HardKernel : Prop :=
  ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
    (∀ j l, Builds (Circuit.wires j) {fun x ↦ F j x l} (B.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (Homogeneous.success j (F j)))

theorem transfer {g h : ℕ → ℝ}
    (hh : negligible (fun j ↦ ENNReal.ofReal (h j)))
    (hg : ∀ j, g j ≤ (dimension j + 1 : ℝ) * h j) :
    negligible (fun j ↦ ENNReal.ofReal (g j)) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul hh (size + 1))
  intro j
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp only [Polynomial.eval_add,Polynomial.eval_one,size_eq,Nat.cast_add,Nat.cast_one]
  exact ENNReal.ofReal_le_ofReal (hg j)

theorem to_equation (h : HardKernel) : Equation.Gates.HardEquation := by
  intro B F hf
  choose a b hab using fun j ↦ forward j (F j)
  exact transfer (h (queryPoly B) (fun j ↦ fill j (F j) (a j) (b j))
    (fun j l ↦ fill_size j (F j) _ _ l (hf j l))) hab

theorem from_equation (h : Equation.Gates.HardEquation) : HardKernel := by
  intro B F hf
  choose a ha using fun j ↦ backward j (F j)
  exact transfer (h (budget B) (fun j ↦ erase j (F j) (a j))
    (fun j l ↦ erase_size j (F j) _ l (hf j l))) ha

theorem oneWay_iff : OneWay ↔ HardKernel :=
  Equation.Gates.oneWay_iff.trans ⟨from_equation,to_equation⟩

theorem circular_iff (hl : Hard dimension) : Circular ↔ HardKernel :=
  (circular_iff_oneWay hl).trans oneWay_iff

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Homogeneous.Gates
