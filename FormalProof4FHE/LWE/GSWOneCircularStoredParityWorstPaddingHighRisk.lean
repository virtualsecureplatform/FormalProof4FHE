import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingHighMasks

/-! # Preserving simultaneous recovery under a change of modulus -/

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

abbrev ShortInput := (pub) × (auxB)
abbrev ShortSolver := ShortInput k → Secret k

def succeeds (g : ShortSolver k) (b : ℕ) (A : hi) :=
  ∀ (s : Secret k) (e : Fin r₀ → Z) (H : auxB),
    (∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ b) →
    valid k s H b → g (Recycle.encode (binaryEmbed s) A e,H) = s

noncomputable def shortRisk (g : ShortSolver k) (b : ℕ) :=
  𝔼 A : hi, if succeeds k g b A then (0:ℝ) else 1

def widen (a : low) (x : ShortInput k) : PairInput k :=
  (raisePublic k a x.1,raiseBatch k x.2)

def shorten (g : PublicSolver k) (a : low) : ShortSolver k :=
  fun x ↦ g (widen k a x).1 (widen k a x).2

theorem succeeds_of_handles (g : PublicSolver k) (a : low) (A : hi) (b : ℕ)
    (hg : handles k g ((b+N+1)*B) (joinDigits k (A,a))) :
    succeeds k (shorten k g a) b A := by
  intro s e H he hh
  simp only [shorten,widen,raise_encode]
  apply hg s
  · intro j
    refine (centeredRepr_sub_natAbs_le _ _).trans ?_
    rw [up_norm,mul_comm B]
    exact (Nat.add_le_add (Nat.mul_le_mul_right B (he j)) (offset_bound k a s j)).trans
      (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (Nat.le_succ _))
  intro j
  exact (raise_valid k s H b hh j).trans
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.le_add_right _ _)))

theorem shorten_risk (g : PublicSolver k) (Q : Polynomial ℕ) :
    ∃ a : low, shortRisk k (shorten k g a) (Q.eval k) ≤ publicRisk k g (allowance (Q+size) k) := by
  rw [allowance,Polynomial.eval_add,size_eq]
  obtain ⟨a,ha⟩ := fix_digits k (fun X ↦ if handles k g ((Q.eval k+N+1)*B) X then (0:ℝ) else 1)
  refine ⟨a,le_trans ?_ ha⟩
  apply Finset.expect_le_expect
  intro A _
  by_cases h : handles k g ((Q.eval k+N+1)*B) (joinDigits k (A,a))
  · rw [ite_eq_left h,ite_eq_left (succeeds_of_handles k g a A _ h)]
  rw [ite_eq_right h]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
