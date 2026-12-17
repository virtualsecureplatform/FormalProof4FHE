import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingHighRisk

/-! # Boolean gates for lifting a short public batch and short hints -/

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

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

def shortWires : Signals (ShortInput k) :=
  pull Prod.fst (batch D N r₀ w) ∪ pull Prod.snd (batch D N M w)

theorem raise_public_size (a : low) :
    BatchSize (shortWires k) W (fun x : ShortInput k ↦ raisePublic k a x.1) (adder W) := by
  have h : BatchSize (shortWires k) w (fun x : ShortInput k ↦ x.1) 0 := by
    constructor
    · intro i j
      apply Builds.wires
      rintro _ ⟨d,rfl⟩
      exact Or.inl ⟨_,⟨(some i,j,d),rfl⟩,rfl⟩
    intro j
    apply Builds.wires
    rintro _ ⟨d,rfl⟩
    exact Or.inl ⟨_,⟨(none,j,d),rfl⟩,rfl⟩
  constructor
  · intro i j
    have h₁ := (h.mask i j).series (up_gates k _)
    simpa only [zero_add] using! plus (show modulus k = 2^W by unfold modulus; rfl)
      h₁ (constant ((a j i).val : R))
  intro j
  exact ((h.body j).series (up_gates k _)).budget (Nat.zero_le _)

theorem raise_hint_size :
    BatchSize (shortWires k) W (fun x : ShortInput k ↦ raiseBatch k x.2) 0 := by
  have h : BatchSize (shortWires k) w (fun x : ShortInput k ↦ x.2) 0 := by
    constructor
    · intro i j
      apply Builds.wires
      rintro _ ⟨d,rfl⟩
      exact Or.inr ⟨_,⟨(some i,j,d),rfl⟩,rfl⟩
    intro j
    apply Builds.wires
    rintro _ ⟨d,rfl⟩
    exact Or.inr ⟨_,⟨(none,j,d),rfl⟩,rfl⟩
  constructor
  · intro i j
    exact (h.mask i j).series (up_gates k _)
  intro j
  exact (h.body j).series (up_gates k _)

noncomputable def widenCost : Polynomial ℕ :=
  let d : Polynomial ℕ := (Polynomial.X+1)^2
  (size+1)*samplesPoly*d*(d*(4*d+2))

theorem widen_size (a : low) :
    Builds (shortWires k) (pull (widen k a) (publicWires k)) (widenCost.eval k) := by
  simp only [widenCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,samples_eval]
  simpa only [publicWires,pull,Set.image_union,Set.image_image,Function.comp_def,widen,
    mul_zero,add_zero] using! (bundle (raise_public_size k a)).parallel (bundle (raise_hint_size k))

theorem short_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ (J : Polynomial ℕ) (ε : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ Q : Polynomial ℕ, ∃ᶠ i in atTop, ∃ g : ShortSolver i,
        (∀ o, Builds (shortWires i) {fun x ↦ g x o} (J.eval i)) ∧
        shortRisk i g (Q.eval i) ≤ ε i := by
  obtain ⟨J,ε,hε,h⟩ := single_of_failure hl hn
  refine ⟨widenCost+J,ε,hε,fun Q ↦ (h (Q+size)).mono ?_⟩
  rintro i ⟨g,hg,hr⟩
  obtain ⟨a,ha⟩ := shorten_risk i g Q
  refine ⟨shorten i g a,fun o ↦ ?_,ha.trans hr⟩
  rw [Polynomial.eval_add]
  simpa only [pull,Set.image_singleton] using! (widen_size i a).series ((hg o).subst (widen i a))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
