import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingDoubleSystem

/-! # Extracting ordinary samples from the same product equations -/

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

abbrev Picks := Fin r₀ ↪ Edge k

def projection (p : Picks k) (X : System k) : hi :=
  fun j i ↦ lower k ((X (p j)).1 i)

def bottomBatch (p : Picks k) (X : System k) : pub :=
  (Recycle.rows (projection k p X),fun j ↦ lower k (X (p j)).2)

def bottomError (p : Picks k) (X : System k) (s : Secret k) : Fin r₀ → Z :=
  fun j ↦ lower k (residual k s (productBit k s (p j)) (X (p j)))

theorem bottom_encode (p : Picks k) (X : System k) (s : Secret k) :
    bottomBatch k p X =
      Recycle.encode (binaryEmbed s) (projection k p X) (bottomError k p X s) := by
  refine Prod.ext rfl ?_
  funext j
  change lower k (X (p j)).2 = dotProduct (binaryEmbed s) (projection k p X j) + bottomError k p X s j
  have he : lower k (dotProduct (binaryEmbed s) (X (p j)).1) =
      dotProduct (binaryEmbed s) (projection k p X j) := by
    simp only [dotProduct,projection,map_sum,map_mul,binaryEmbed]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  rw [bottomError,residual,map_sub,map_add,lower_embed,add_zero,he,add_sub_cancel]

def fromSystem (p : Picks k) (X : System k) : ShortInput k :=
  (bottomBatch k p X,topBatch k X)

def universalAt (g : System k → Secret k) (p : Picks k) (b : ℕ) (A : hi) :=
  ∀ X : System k, projection k p X = A →
    ∀ s : Secret k, consistent k s X b → g X = s

noncomputable def systemRisk (g : System k → Secret k) (p : Picks k) (b : ℕ) :=
  𝔼 A : hi, if universalAt k g p b A then (0:ℝ) else 1

theorem system_bound (g : ShortSolver k) (p : Picks k) (b : ℕ) :
    systemRisk k (g ∘ fromSystem k p) p b ≤ shortRisk k g (b+N+1) := by
  apply Finset.expect_le_expect
  intro A _
  by_cases h : succeeds k g (b+N+1) A
  · have hu : universalAt k (g ∘ fromSystem k p) p b A := by
      rintro X rfl s hx
      rw [Function.comp_apply,fromSystem,bottom_encode k p X s]
      apply h s _ _ _ (top_valid k s X b hx)
      intro j
      exact (lower_norm k _).trans ((hx (p j)).trans (by omega))
    rw [ite_eq_left h,ite_eq_left hu]
  rw [ite_eq_right h]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
