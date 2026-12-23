import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanFresh

/-! # Security of the span event for arbitrary polynomial decoders -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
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

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block
variable {r : ℕ}
local notation "D" => r
local notation "H" => Prediction.Bits (D)
local notation "L" => Prediction.Bits (N-D)
local notation "Z" => batch (modulus k) D M W
local notation "T" => BatchTranscript R D M
local notation "J" => Masks (modulus k) (N-D) M
variable (e : Fin r ⊕ Fin (dimension k - r) ≃ Fin (dimension k))
variable (O : Prediction.Bits (dimension k - r) → View k → Bool)

variable (p : Plan k) (f : Guess k)
local notation "Obs" => PublicTest r k
variable (d : ℕ)
local notation "I" => Subtype (fun i ↦ i ∈ probes r d)

open Filter

noncomputable def clipped : Obs :=
  if Fintype.card I ≤ N then detector k e p f d else fun _ _ ↦ false

theorem clipped_build (P : Polynomial ℕ) (hf : ∀ i, Builds S {fun v ↦ f v i} (P.eval k))
    (b : L) : Builds S {clipped k e p f d b} ((probeCost P).eval k) := by
  unfold clipped
  split
  · exact detector_gates k e p f d P hf ‹_› b
  exact (Builds.constant _ _).budget (Nat.zero_le _)

def room (n t m : ℕ) := (n+1)^t + m ≤ dimension m - n

theorem enough (h : room r d k) : Fintype.card I + k ≤ N-D := by
  rw [Fintype.card_coe]
  exact (Nat.add_le_add_right (probes_card r d) _).trans h

variable {dim deg : ℕ → ℕ} (hl : Hard dim) (hsize : ∀ᶠ i in atTop, room (dim i) (deg i) i)
  (E : ∀ i, Order (dim i) i) (plan : ∀ i, Plan i)
  (P : Polynomial ℕ) (F : ∀ i, Guess i)
  (hf : ∀ i j, Builds (StoredParity.Circuit.wires i) {fun v ↦ F i v j} (P.eval i))

include hl hsize hf in
theorem span_secure :
    negligible (fun i ↦ ENNReal.ofReal (rate i (E i) (plan i) (F i) (deg i))) := by
  have h := exposed_secure hl (probeCost P) E
    (fun i ↦ clipped i (E i) (plan i) (F i) (deg i))
    (fun i ↦ clipped_build i _ _ _ _ P (hf i))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [hsize] with i hi
  have hc := enough i (deg i) hi
  apply ENNReal.ofReal_le_ofReal
  rw [rate_eq,clipped,ite_eq_left (by omega)]
  apply le_trans _ (add_le_add le_rfl (ideal_small i (E i) (plan i) (F i) (deg i) hc))
  exact sub_le_iff_le_add.mp (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
