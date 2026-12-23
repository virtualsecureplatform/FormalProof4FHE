import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanRare

/-! # Approximate response models on a family of layouts -/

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

local notation "target" x:arg => known k e (disclose k e (Prod.fst x))
open Filter

def model (a s : ℕ) (x : Sample k) :=
  ∃ (G : H → Secret k) (d : ℕ) (A : Fin s → Secret k),
    2^d ≤ a ∧ (∀ j, Degree.Low d (fun z ↦ G z j)) ∧ generated G A ∧
    (∀ u, form u (target x) = true → ∃ z, form u (G z) = true) ∧
    ((a * slots k r : ℕ):ℝ) * Degree.mass (disagreement (row k e p f x) G) ≤ 1/4

theorem model_covered (a s : ℕ) (hs : s+(r+1)^2+2 ≤ slots k r) (x : Sample k)
    (he : model k e p f a s x) : covered k e p f a x := by
  obtain ⟨G,d,A,hd,hl,hg,hy,ht⟩ := he
  refine ⟨G,?_,ht⟩
  constructor
  · have hb := pattern_bound G A hg (target x)
    refine (Nat.mul_le_mul_left 4 hb).trans ?_
    rw [show 4 = (2:ℕ)^2 by decide,← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have := probes_card r 2
    omega
  intro q hq
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨z,hz⟩ := hy u (Finset.mem_filter.mp hu).2
  refine (Degree.support d _ (parity_low G u d hl) z hz).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (mass_bounds _).1

variable {ι : Type} [Fintype ι] (layouts : ι → Order r k) (plans : ι → Plan k)

noncomputable def modelRate (a s : ℕ) := expectation (source k) fun x ↦
  if ∃ j, model k (layouts j) (plans j) f a s x then (1:ℝ) else 0

theorem model_bound (a s b : ℕ) (hs : s+(r+1)^2+2 ≤ slots k r) (hb : Fintype.card ι ≤ b) :
    modelRate k f layouts plans a s ≤ frequent k f layouts plans a b := by
  apply Span.mono_E
  intro x
  split
  next h =>
    obtain ⟨j,hj⟩ := h
    have ht : 1 ≤ (b:ℝ) * fraction k f layouts plans a x :=
      le_of_not_gt fun hx ↦ rare_excludes k f layouts plans a b x hx hb j
        (model_covered k _ _ _ a s hs x hj)
    rw [ite_eq_left ht]
  split <;> norm_num

variable {ιs : ℕ → Type} [∀ i, Fintype (ιs i)] [∀ i, Nonempty (ιs i)]
  (E : ∀ i, ιs i → Order (quadraticDim i) i) (U : ∀ i, ιs i → Plan i)

theorem model_secure (hl : Hard quadraticDim) (P A T₀ : Polynomial ℕ)
    (hb : ∀ᶠ i in atTop, Fintype.card (ιs i) ≤ T₀.eval i)
    (F : ∀ i, Guess i)
    (hf : ∀ i j, Builds (StoredParity.Circuit.wires i) {fun v ↦ F i v j} (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (modelRate i (F i) (E i) (U i) (A.eval i) (dimension i / 4))) := by
  refine negligible_of_eventuallyLE ?_ (frequent_secure E U hl exterior_room P A T₀ F hf)
  filter_upwards [quarter_room,hb] with i hi hj
  exact ENNReal.ofReal_le_ofReal (model_bound i _ _ _ _ _ _ hi hj)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
