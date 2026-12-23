import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingDoubleRound

/-! # One noisy equation per unordered pair of distinct bits -/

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

abbrev Edge := {p : Fin N × Fin N // p.1 < p.2}
abbrev Equation := (Fin N → T) × T
abbrev System := Edge k → Equation k

def productBit (s : Secret k) (p : Edge k) : Z :=
  binaryEmbed s p.val.1 * binaryEmbed s p.val.2

def residual (s : Secret k) (v : Z) (x : Equation k) :=
  x.2 - (dotProduct (binaryEmbed s) x.1 + embedDigit k v)

def consistent (s : Secret k) (X : System k) (b : ℕ) :=
  ∀ p, (mag (residual k s (productBit k s p) (X p))).natAbs ≤ b

def linearEq (i : Fin N) : Equation k :=
  (fun j ↦ if i = j then -embedDigit k 1 else 0,0)

def chooseEq (X : System k) : GSWBinaryRandomization.Monomial N → Equation k
  | .zero => 0
  | .linear i => linearEq k i
  | .quadratic i j =>
    if h : i < j then X ⟨(i,j),h⟩ else if h : j < i then X ⟨(j,i),h⟩ else linearEq k i

theorem linear_exact (s : Secret k) (i : Fin N) :
    residual k s (binaryEmbed s i) (linearEq k i) = 0 := by
  simp only [residual,linearEq,dotProduct,mul_ite,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,binaryEmbed]
  split <;> simp

theorem choose_bound (s : Secret k) (X : System k) (b : ℕ) (h : consistent k s X b)
    (d : GSWBinaryRandomization.Monomial N) :
    (mag (residual k s (GSWBinaryRandomization.monomialValue d (binaryEmbed s))
      (chooseEq k X d))).natAbs ≤ b := by
  have hz : (mag (0:T)).natAbs ≤ b := by
    simpa using (centeredRepr_natCast_natAbs_le (q := D*D) 0).trans (Nat.zero_le b)
  cases d with
  | zero => simpa [chooseEq,residual,GSWBinaryRandomization.monomialValue] using hz
  | linear i =>
    rw [chooseEq,GSWBinaryRandomization.monomialValue,linear_exact]
    exact hz
  | quadratic i j =>
    rw [chooseEq,GSWBinaryRandomization.monomialValue]
    split
    · next hij => exact h ⟨(i,j),hij⟩
    split
    · next hji => rw [mul_comm (binaryEmbed s i : Z)]; exact h ⟨(j,i),hji⟩
    have he : i = j := by omega
    subst j
    rw [show (binaryEmbed s i : Z) * binaryEmbed s i = binaryEmbed s i by
      unfold binaryEmbed; split <;> simp,linear_exact]
    exact hz

def topBatch (X : System k) : auxB :=
  (Matrix.of fun i j ↦ upperDigit k ((((coef) j).val:T) * (chooseEq k X (kind j)).1 i),
    fun j ↦ upperDigit k ((((coef) j).val:T) * (chooseEq k X (kind j)).2))

theorem top_valid (s : Secret k) (X : System k) (b : ℕ) (h : consistent k s X b) :
    valid k s (topBatch k X) (b+N+1) := by
  intro j
  exact scaled_round k s _ _ _ ((coef) j) b (choose_bound k s X b h (kind j))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
