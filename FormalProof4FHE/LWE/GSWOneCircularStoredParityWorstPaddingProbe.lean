import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingLowDisplacement

/-! # Reading a secret bit by translating one public coefficient -/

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

def probeMask (j : Edge k) (i : Fin N) : Coefficients k :=
  fun t l ↦ if t = j ∧ i = l then -embedDigit k 1 else 0

def probe (j : Edge k) (i : Fin N) (X : System k) : System k :=
  fun t ↦ ((X t).1 + probeMask k j i t,(X t).2)

def readBits (F : System k → Bool) (j : Edge k) (X : System k) : Secret k :=
  fun i ↦ !(F (probe k j i X))

theorem probe_preserves (p : Picks k) (C : Coefficients k) (j : Edge k) (i : Fin N) :
    restrictMasks k p (C + probeMask k j i) = restrictMasks k p C := by
  funext t l
  change lower k (C (p t) l + probeMask k j i (p t) l) = lower k (C (p t) l)
  unfold probeMask
  split <;> simp [lower_embed]

theorem probe_form (C : Coefficients k) (j : Edge k) (i : Fin N)
    (s : Secret k) (e : NoiseT) :
    probe k j i (equations k C s e) =
      labelled k (C + probeMask k j i) s e
        (fun t ↦ productBit k s t + if t = j ∧ s i then 1 else 0) := by
  funext t
  refine Prod.ext rfl ?_
  have hd : dotProduct (binaryEmbed s) (probeMask k j i t) =
      -embedDigit k (if t = j ∧ s i then 1 else 0) := by
    by_cases h : t = j
    · cases hs : s i <;> simp [probeMask,dotProduct,h,mul_ite,binaryEmbed,hs]
    simp [dotProduct,probeMask,h]
  simp only [probe,equations,labelled,Pi.add_apply,dotProduct_add,hd,map_add]
  abel

theorem read_correct (hk : 1 ≤ k) (F : System k → Bool) (p : Picks k)
    (C : Coefficients k) (b : ℕ) (h : recognizes k F p b (restrictMasks k p C))
    (s : Secret k) (e : NoiseT) (he : ∀ j, (mag (e j)).natAbs ≤ b) (j : Edge k) :
    readBits k F j (equations k C s e) = s := by
  funext i
  have hn : (1:Z) ≠ 0 := by
    have hd : 1 < D := by
      rw [Disclosure.Selective.Counts.radix_size k hk]
      exact Nat.one_lt_two_pow (by unfold scale; omega)
    intro hz
    have ht := congrArg ZMod.val hz
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hd,ZMod.val_zero] at ht
    contradiction
  rw [readBits,probe_form]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,h _ (probe_preserves k p C j i) s e he]
  cases hs : s i
  · simp
  · simp only [iff_true]
    intro heq
    have := congrFun heq j
    simp [hn] at this

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
