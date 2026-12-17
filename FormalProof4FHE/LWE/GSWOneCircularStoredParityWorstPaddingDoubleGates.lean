import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingDoubleBits

/-! # Compiling a system of product equations into both inputs -/

open OracleComp Matrix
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
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
local notation "ww" => (w+w)
local notation "bitsOf" => Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires

theorem choose_size (d : GSWBinaryRandomization.Monomial N) (readEq : Equation k → T)
    (h : ∀ p : Edge k, Has (systemWires k) ww (fun X ↦ readEq (X p)) 0) :
    Has (systemWires k) ww (fun X ↦ readEq (chooseEq k X d)) 0 := by
  cases d with
  | zero => exact constant (readEq 0)
  | linear i => exact constant (readEq (linearEq k i))
  | quadratic i j =>
    by_cases hij : i < j
    · simp only [chooseEq,dite_eq_left hij]
      exact h _
    by_cases hji : j < i
    · simp only [chooseEq,dite_eq_right hij,dite_eq_left hji]
      exact h _
    simp only [chooseEq,dite_eq_right hij,dite_eq_right hji]
    exact constant (readEq (linearEq k i))

theorem top_size :
    BatchSize (systemWires k) w (topBatch k) (scaleCost ww) := by
  constructor
  · intro i j
    exact upper_gates k (choose_size k (kind j) (fun x ↦ x.1 i)
      (fun p ↦ system_mask k p i)) ((coef) j)
  intro j
  exact upper_gates k (choose_size k (kind j) Prod.snd (system_body k)) ((coef) j)

noncomputable def systemCost : Polynomial ℕ :=
  let d : Polynomial ℕ := 2*(Polynomial.X+1)
  let l := d+d
  (size+1)*rowPolynomial*d*(l*(2*(l*(4*l+2))))

theorem system_size (hk : 1 ≤ k) (p : Picks k) :
    Builds (systemWires k) (pull (fromSystem k p) (shortWires k)) (systemCost.eval k) := by
  simp only [systemCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval]
  have h := (bundle (bottom_size k p)).parallel (bundle (top_size k))
  simp only [mul_zero,zero_add] at h
  have he : (N+1)*M*w*scaleCost ww = (N+1)*M*(2*(k+1))*scaleCost (2*(k+1)+2*(k+1)) := by
    rw [Disclosure.Selective.Counts.high_width k hk]; rfl
  rw [he] at h
  simpa only [shortWires,pull,Set.image_union,Set.image_image,Function.comp_def,fromSystem] using! h

theorem picks_exist (hk : 1 ≤ k) : Nonempty (Picks k) := by
  let n := (k+1)^5
  have hn : N = 2*n := by change 2*n*1 = _; rw [mul_one]
  have hr : r₀ ≤ n*n := by
    unfold publicSamples GSWQuadraticPreimageParameters.growth
    rw [hn]
    unfold n scale
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    ring_nf
    omega
  let pair : Fin n × Fin n → Edge k := fun z ↦
    ⟨(⟨z.1.val,by omega⟩,⟨n+z.2.val,by omega⟩),by change z.1.val < n + z.2.val; omega⟩
  have hp : Function.Injective pair := by
    intro x y h
    have h₁ := congrArg (fun p : Edge k ↦ p.val.1.val) h
    have h₂ := congrArg (fun p : Edge k ↦ p.val.2.val) h
    exact Prod.ext (Fin.ext h₁) (Fin.ext (Nat.add_left_cancel (show n+x.2.val = n+y.2.val from h₂)))
  exact ⟨((Fin.castLEEmb hr).trans finProdFinEquiv.symm.toEmbedding).trans ⟨pair,hp⟩⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
