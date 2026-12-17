import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutParity

/-! # An edge prediction game on ordinary binary LWE rows -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage (keep)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

def pinMask (j : Edge k) : Secret k := fun i ↦ decide (i = j.val.1 ∨ i = j.val.2)

def pinValue (j : Edge k) (p : Bool × Bool) : Secret k :=
  fun i ↦ if i = j.val.1 then p.1 else p.2

theorem pin_face (j : Edge k) (p : Bool × Bool) (s : Secret k) :
    face k (pinMask k j) (pinValue k j p) s ↔ p = (s j.val.1, s j.val.2) := by
  have hn := ne_of_gt j.property
  constructor
  · intro h
    apply Prod.ext
    · simpa [Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.keep,pinMask,pinValue] using (congrFun h j.val.1).symm
    simpa [Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.keep,pinMask,pinValue,hn] using (congrFun h j.val.2).symm
  rintro rfl
  funext i
  by_cases ha : i = j.val.1
  · simp [Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.keep,pinValue,ha]
  by_cases hb : i = j.val.2
  · simp [Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.keep,pinValue,hb,hn]
  simp [Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.keep,pinMask,ha,hb]

def baseline (a : ℝ) (d : Bool) := if d then a else 1-a

theorem edge_baseline (j : Edge k) (a : ℝ) :
    (𝔼 s, baseline a (cutBits k s j)) = 1/2 := by
  let φ : Secret k → Secret k := fun s i ↦ if i = j.val.1 then !s i else s i
  have hφ : Function.Involutive φ := by
    intro s
    funext i
    unfold φ
    split <;> simp_all
  let f' := fun s ↦ baseline a (cutBits k s j)
  have he : (𝔼 s, f' s) = 𝔼 s, f' (φ s) :=
    (Fintype.expect_equiv hφ.toPerm _ f' (fun _ ↦ rfl)).symm
  have hx (s : Secret k) : f' s + f' (φ s) = 1 := by
    simp only [f',baseline,cutBits,φ,ite_true,ite_eq_right (ne_of_gt j.property)]
    by_cases ha : s j.val.1 <;> by_cases hb : s j.val.2 <;> simp [ha,hb]
  have hh : (𝔼 s, f' s) + (𝔼 s, f' (φ s)) = 1 := by
    rw [← Finset.expect_add_distrib]
    simp only [hx,Finset.expect_const Finset.univ_nonempty]
  change (𝔼 s, f' s) = _
  linarith

def edgeSign (p : Bool × Bool) : ℝ := if xor p.1 p.2 then 1 else -1

theorem pin_score (j : Edge k) (s : Secret k) (G : System k → Bool) (X : System k) :
    (if G X = cutBits k s j then (1:ℝ) else 0) - baseline (uniformMean k G) (cutBits k s j) =
    ∑ p : Bool × Bool, edgeSign p * (if face k (pinMask k j) (pinValue k j p) s then
      outputValue k G X - uniformMean k G else 0) := by
  simp only [pin_face,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change _ = (if cutBits k s j then (1:ℝ) else -1) * _
  cases hg : G X <;> cases cutBits k s j <;> simp [outputValue,hg,baseline]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
