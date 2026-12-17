import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanAuxLaw

/-! # Security for efficiently supplied generators -/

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

variable {s : ℕ} (g : Fin s → Guess k)

theorem aux_hit (x : Sample k) (hx : successful k p f x)
    (hg : generated (row k e p f x) (auxCols k e p g x)) :
    member (columns k (auxCols k e p g x) (row k e p f x)) (target x) = true := by
  let z := ((join e Bool).symm x.1).1
  have hz : row k e p f x z = target x := by
    unfold row disclose
    simp only [z,Prod.mk.eta,Equiv.apply_symm_apply,show Basin.update k p f x x.1 = x.1 from hx]
  rw [← hz]
  exact columns_hit k _ _ hg z

noncomputable def limited : Obs :=
  if length r s ≤ N then auxTest k e p f g else fun _ _ ↦ false

theorem limited_build (P : Polynomial ℕ) (hf : ∀ i, Builds S {fun v ↦ f v i} (P.eval k))
    (hg : ∀ i j, Builds S {fun v ↦ g i v j} (P.eval k)) (b : L) :
    Builds S {limited k e p f g b} ((testPoly (Gates.budget P 1)).eval k) := by
  unfold limited
  split
  · exact aux_build k e p f g P hf hg ‹_› b
  exact (Builds.constant _ _).budget (Nat.zero_le _)

theorem aux_room : ∀ᶠ i in atTop,
    length (quadraticDim i) (dimension i / 4) + i ≤ dimension i - quadraticDim i := by
  filter_upwards [quarter_room] with i hi
  have := probes_card (quadraticDim i) 2
  unfold slots at hi
  unfold length
  omega

abbrev Helpers (i : ℕ) := Fin (dimension i / 4) → Guess i

theorem aux_secure (hl : Hard quadraticDim) (E : ∀ i, Order (quadraticDim i) i)
    (plan : ∀ i, Plan i) (P : Polynomial ℕ) (F : ∀ i, Guess i) (G : ∀ i, Helpers i)
    (hf : ∀ i j, Builds (StoredParity.Circuit.wires i) {fun v ↦ F i v j} (P.eval i))
    (hg : ∀ i l j, Builds (StoredParity.Circuit.wires i) {fun v ↦ G i l v j} (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (auxRate i (E i) (plan i) (F i) (G i))) := by
  have h := exposed_secure hl (testPoly (Gates.budget P 1)) E
    (fun i ↦ limited i (E i) (plan i) (F i) (G i))
    (fun i ↦ limited_build i _ _ _ _ P (hf i) (hg i))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [aux_room] with i hi
  apply ENNReal.ofReal_le_ofReal
  rw [aux_eq,limited,ite_eq_left (by omega)]
  apply le_trans _ (add_le_add le_rfl (aux_small i (E i) (plan i) (F i) (G i) hi))
  exact sub_le_iff_le_add.mp (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
