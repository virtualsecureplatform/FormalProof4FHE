import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutLine

/-! # Isolating one value of a linear hint in the signed acceptance gap -/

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

open Correction.Affine.Rigidity.Public (swap)

structure LinearHint (d : ℕ) where
  vector : VectorT
  offset : T := 0
  value : Secret k → Fin (d+1)
  dot : ∀ s, dotProduct (binaryEmbed s) vector = ((value s).val : T) - offset
  small : d < 2^(2*scale k-1)

variable {d : ℕ}

theorem line_isolate (hk : 3 ≤ k) (a : LinearHint k d) (g : Fin (d+1))
    (v : Edge k → Bool) (s : Secret k) (e : NoiseT) (F : System k → ℝ) :
    (𝔼 C, if g = a.value s then F (cutSystem k C s e v) - F (plainCut k C s e) else 0) =
      expectation ($ᵗ (NoiseT)) (fun y ↦
        (𝔼 C, F (addRows k (lineRows k a.vector ((g.val:T) - a.offset) y v) (plainCut k C s e))) -
        (𝔼 C, F (addRows k (lineRows k a.vector ((g.val:T) - a.offset) y (fun _ ↦ false)) (plainCut k C s e)))) := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    Finset.expect_sub_distrib]
  by_cases hg : g = a.value s
  · simp only [line_fixed,a.dot,hg,sub_self,zero_mul,add_zero,ite_true,
      Finset.expect_const Finset.univ_nonempty,Finset.expect_sub_distrib]
    rfl
  have hd : (g.val:T) - a.offset - dotProduct (binaryEmbed s) a.vector ∣ halfDigit k := by
    rw [a.dot,sub_sub_sub_cancel_right,half_power k (by omega)]
    apply Overlap.wrong _ (r := 2*scale k + 2*scale k) _ a.small _ _ hg
    rw [pow_add,Disclosure.Selective.Counts.radix_size k (by omega)]
  rw [line_cancel k _ _ _ _ _ _ hd,sub_self]
  simp [hg]

noncomputable def hintSlice (hk : 3 ≤ k) (r : Slots k) (a : LinearHint k d)
    (g : Fin (d+1)) (v : Edge k → Bool) (F : System k → Bool) :=
  rowMean k hk r (fun s e C ↦ if g = a.value s then
    outputValue k F (cutSystem k C s e v) - outputValue k F (plainCut k C s e) else 0)

theorem hint_average (hk : 3 ≤ k) (r : Slots k) (a : LinearHint k d)
    (g : Fin (d+1)) (v : Edge k → Bool) (F : System k → Bool) :
    hintSlice k hk r a g v F =
      expectation ($ᵗ (NoiseT)) (fun y ↦
        nativeMean k hk r (F ∘ addRows k (lineRows k a.vector ((g.val:T) - a.offset) y v)) -
        nativeMean k hk r (F ∘ addRows k (lineRows k a.vector ((g.val:T) - a.offset) y (fun _ ↦ false)))) := by
  simp only [hintSlice,native_rows,rowMean,line_isolate k hk]
  conv_lhs =>
    arg 2
    ext s
    rw [swap]
  rw [swap]
  simp only [SquaredBias.expectation_sub]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
