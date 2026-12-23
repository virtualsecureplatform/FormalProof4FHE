import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingEigenChanges

/-! # Adaptive completion queries and the all-negative transcript -/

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

abbrev QueryPlan := List Bool → Builder k

def deniedPath (A : QueryPlan k) (m : ℕ) : Fin m → Builder k :=
  fun i ↦ A (List.replicate i.val false)

noncomputable def transcript (A : QueryPlan k) (X : Batch k) (accept : System k → Prop) :
    ℕ → List Bool
  | 0 => []
  | t+1 =>
    let h := transcript A X accept t
    decide (accept (A h X)) :: h

theorem denied_transcript (A : QueryPlan k) (X : Batch k) (accept : System k → Prop)
    (h : ∀ i, ¬accept (deniedPath k A m i X)) :
    transcript k A X accept m = List.replicate m false := by
  induction m with
  | zero => rfl
  | succ t ih =>
    have hh := ih (fun i ↦ h (Fin.castSucc i))
    have hd : ¬accept (A (List.replicate t false) X) := h (Fin.last t)
    simp only [transcript,hh,decide_eq_false hd,List.replicate_succ]

def parityOracle (hk : 3 ≤ k) (r : Slots k) (x : Secret k × Batch k) (Y₀ : System k) :=
  matchesParity k (by omega) (asProposal k hk r (fun _ ↦ Y₀)) x

def publicOracle (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool) (X : Batch k)
    (Y₀ : System k) := agreesLow k (unlabelled k hk r X) Y₀ ∧ F Y₀ = true

theorem public_implies_parity (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool) (p : Picks k)
    (s : Secret k) (A : Pad k) (e : Body k) (he : ∀ j, (mag (e j)).natAbs ≤ narrowPrecision k)
    (hg : recognizes k F p (narrowPrecision k) (restrictMasks k p (selected k hk r A)))
    (Y₀ : System k) (h : publicOracle k hk r F (A,binaryEmbed s ᵥ* A + e) Y₀) :
    parityOracle k hk r (s,A,binaryEmbed s ᵥ* A + e) Y₀ := by
  let X := unlabelled k hk r (A,binaryEmbed s ᵥ* A + e)
  let c := changes k X Y₀
  have ht : F (completeHigh k X c.1 c.2) = true :=
    (congrArg F (changes_exact k X Y₀ h.1)).symm.trans h.2
  have hu : X = labelled k (selected k hk r A) s (fun j ↦ trim k hk (e (r j))) 0 :=
    unlabelled_form k hk r s A e
  rw [hu] at ht
  have hv := (graph_test k F p _ _ hg s (fun j ↦ trim k hk (e (r j)))
    (fun j ↦ (trim_norm k hk _).trans (he _)) c.1 c.2).mp ht
  change parityMatch k _ s c.1 c.2
  rw [hv]
  exact fun _ ↦ rfl

local notation "draw" => Pair.instanceDraw N M (narrow k)

noncomputable def transcriptRate (A : QueryPlan k) (m : ℕ)
    (O : Secret k × Batch k → System k → Prop) :=
  expectation draw (fun x ↦ if transcript k A x.2 (O x) m = List.replicate m false
    then (0:ℝ) else 1)

theorem oracle_bound (hk : 3 ≤ k) (r : Slots k) (A : QueryPlan k) (m : ℕ) :
    transcriptRate k A m (parityOracle k hk r) ≤
      listRate k (by omega) (fun j ↦ asProposal k hk r (deniedPath k A m j)) := by
  apply Span.mono_E
  intro x
  by_cases h : ∀ i, ¬parityOracle k hk r x (deniedPath k A m i x.2)
  · rw [ite_eq_left (denied_transcript k A x.2 _ h)]
    split <;> norm_num
  push Not at h
  change ∃ j, matchesParity k (by omega) (asProposal k hk r (deniedPath k A m j)) x at h
  rw [ite_eq_left h]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
