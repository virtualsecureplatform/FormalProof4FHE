import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFragmentRate

/-! # One-sided witnesses for a table output -/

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

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

variable {l : ℕ}

def agreesOnRows (e : Fin m ↪ Edge k) (X Y₁ : System k) :=
  ∀ i s, rowResidue k s (e i) (X (e i)) = rowResidue k s (e i) (Y₁ (e i))

def supportedValue (m : ℕ) (X : System k) (a : CutTable k l) (v : Bool) :=
  ∀ i, a.entry (i,v) X = true →
    ∃ (e : Fin m ↪ Edge k) (Y₁ : System k), agreesOnRows k e X Y₁ ∧ a.wire Y₁ = v

theorem exact_support (hk : 1 ≤ k) (e : Fin m ↪ Edge k) (X : System k)
    (a : CutTable k l) (h : tableExact k X a) (v : Bool) :
    supportedValue k m X a v := by
  intro i he
  obtain ⟨t,_,ht⟩ := h (i,v) he
  refine ⟨e,labelInput k t X,?_,ht⟩
  intro j s
  simp only [rowResidue,residual,labelInput,shiftRows,map_sub]
  split <;> simp [folded_half k hk]

theorem controlling_support (X : System k) (a b : CutTable k l)
    (τ : Secret k → Fin l) (op : Bool → Bool → Bool) (v : Bool)
    (h : ∀ p q, op p q = v →
      (supportedValue k m X a p ∧ ∀ u, op p u = v) ∨
      (supportedValue k m X b q ∧ ∀ u, op u q = v)) :
    supportedValue k m X (combineTable k a b τ op) v := by
  intro i he
  obtain ⟨⟨⟨i₁,p⟩,⟨i₂,q⟩⟩,⟨hp,_⟩,ha,hb⟩ := of_decide_eq_true he
  rcases h p q hp with ⟨hs,hu⟩|⟨hs,hu⟩
  · obtain ⟨e,Y₁,hy,hv⟩ := hs i₁ ha
    exact ⟨e,Y₁,hy,show op (a.wire Y₁) (b.wire Y₁) = v by rw [hv,hu]⟩
  obtain ⟨e,Y₁,hy,hv⟩ := hs i₂ hb
  exact ⟨e,Y₁,hy,show op (a.wire Y₁) (b.wire Y₁) = v by rw [hv,hu]⟩

theorem support_fragment (b : ℕ) (X : System k) (a : CutTable k l)
    (hf : soundTest k a.wire b) (hs : supportedValue k m X a true)
    (ha : possibleCut k a X = true) : fragment k b m X := by
  obtain ⟨i,hi'⟩ := of_decide_eq_true ha
  obtain ⟨e,Y₁,hy,hv⟩ := hs i hi'
  obtain ⟨s,ht⟩ := hf Y₁ hv
  refine ⟨s,e,fun j ↦ ?_⟩
  unfold closeRow
  rw [hy j s]
  exact close_of_consistent k b s Y₁ ht (e j)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
