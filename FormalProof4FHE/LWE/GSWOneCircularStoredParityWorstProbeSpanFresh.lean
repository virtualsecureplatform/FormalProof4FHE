import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanCount

/-! # The probe event on the genuine fresh key -/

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

open Restriction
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

open Correction.Affine.Digits.Feedback (delta)

def row (x : Sample k) (z : H) :=
  let b := disclose k e x.1
  known k e (disclose k e (Basin.update k p f x (join e Bool (z,b))))

noncomputable def captured (x : Sample k) :=
  member (fun i : I ↦ row k e p f x i.val) (known k e (disclose k e x.1))

noncomputable def rate :=
  expectation (source k) fun x ↦ if captured k e p f d x then (1:ℝ) else 0

theorem rate_eq : rate k e p f d = observed k e (detector k e p f d) := by
  simp only [rate,observed,source,Pair.instanceDraw,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext s
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun z : ℝ ↦ z / _) ?_
  symm
  refine Fintype.sum_equiv (Equiv.addRight (delta k p s)) _ _ fun A ↦ ?_
  apply congrArg (expectation _)
  funext b
  simp only [detector,captured,row,response,Equiv.coe_addRight,Basin.translated]
  rfl

def simple (x : Sample k) : Prop :=
  ∀ j, Degree.Low d (fun z ↦ row k e p f x z j)

def successful (x : Sample k) : Prop := Basin.update k p f x x.1 = x.1

theorem accept_of_encoded {J' : Type} [Fintype J'] {n : ℕ}
    (A : J' → Prediction.Bits n) (y : Prediction.Bits n) (h : ∃ c, encode A c = y) :
    member A y = true := by
  simp only [member,decide_eq_true_eq]
  exact h

theorem captures (x : Sample k) (hs : successful k p f x) (hl : simple k e p f d x) :
    captured k e p f d x = true := by
  unfold captured
  apply accept_of_encoded
  have h := encoded (d := d) (row k e p f x) hl (((join e Bool).symm x.1).1)
  have he : row k e p f x (((join e Bool).symm x.1).1) = known k e (disclose k e x.1) := by
    unfold row disclose
    simp only [Prod.mk.eta,Equiv.apply_symm_apply,show Basin.update k p f x x.1 = x.1 from hs]
  rwa [he] at h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
