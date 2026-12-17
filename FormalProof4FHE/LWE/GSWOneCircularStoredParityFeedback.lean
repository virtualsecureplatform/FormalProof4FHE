import FormalProof4FHE.LWE.GSWOneCircularStoredParityBinaryResidual

/-! # Rewriting whole-key recovery as a fixed point over ordinary binary LWE -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback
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

abbrev Plan := Fin M → Bool

def column (c : Bool) (u : Monomial N) (w : R) (a : Secret k) : Fin N → R :=
  match u with
  | .zero => 0
  | .linear i => Pi.single i (-w)
  | .quadratic i j =>
    if c then Pi.single i (if a j then -w else 0)
    else Pi.single j (if a i then -w else 0)

theorem dot (c : Bool) (u : Monomial N) (w : R) (s : Secret k) :
    binaryEmbed s ⬝ᵥ column k c u w s = -(w * monomialValue u (binaryEmbed s)) := by
  cases u with
  | zero => simp [column,monomialValue]
  | linear i => simp [column,monomialValue,mul_comm]
  | quadratic i j =>
    cases c <;> cases hi : s i <;> cases hj : s j <;>
      simp [column,monomialValue,binaryEmbed,hi,hj]

variable (p : Plan k)

def delta (a : Secret k) : AType := Matrix.of fun i j ↦
  column k (p j) (shape (native k) N (publicSamples k) j)
    (GSWMixedStoredView.weight (native k) N (publicSamples k) j) a i

theorem identity (s : Secret k) : binaryEmbed s ᵥ* delta k p s = -Q s := by
  funext j
  exact dot k _ _ _ s

def query (v : View k) (a : Secret k) :=
  save ((read v).1 + delta k p a,(read v).2)

def step (f : Guess k) (v : View k) (a : Secret k) := f (query k p v a)

theorem coupled (s : Secret k) (A : AType) (e : Body k) :
    query k p (save (A,binaryEmbed s ᵥ* A + e)) s =
      Conditional.draw k s (A + delta k p s,e) := by
  simp only [query,unpack,readView_storeTranscript,Conditional.draw,vecMul_add,identity]
  rw [add_right_comm (_ + _) e,add_assoc _ (-Q s) (Q s),neg_add_cancel,add_zero]

noncomputable def center (f : Guess k) (x : Sample k) : ℝ :=
  if step k p f (save x.2) x.1 = x.1 then 1 else 0

theorem fixed (F : ∀ j, Guess j) :
    wins k (F k) = expectation (source k) (center k p (F k)) := by
  rw [Correction.diagonal]
  simp only [source,Pair.instanceDraw,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext s
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun t : ℝ ↦ t / _) ?_
  symm
  refine Fintype.sum_equiv (Equiv.addRight (delta k p s)) _ _ fun A ↦ ?_
  apply congrArg (expectation _)
  funext e
  simp only [center,step,coupled,Conditional.draw,reward,actual,Prod.mk_add_mk,add_zero,
    Equiv.coe_addRight]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback
