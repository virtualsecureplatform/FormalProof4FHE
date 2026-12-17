import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanVariation

/-! # Dense third differences with a short spanning list -/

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

def economical (a s : ℕ) (x : Sample k) :=
  (∃ d : ℕ, 2^d ≤ a ∧ simple k e p f d x) ∧
  ∃ A : Fin s → Secret k, generated (row k e p f x) A

theorem economical_covered (a s : ℕ) (hs : s+(r+1)^2+2 ≤ slots k r) (x : Sample k)
    (hx : successful k p f x) (he : economical k e p f a s x) : covered k e p f a x := by
  obtain ⟨⟨d,hd,hl⟩,A,hg⟩ := he
  let z := ((join e Bool).symm x.1).1
  have hz : row k e p f x z = target x := by
    unfold row disclose
    simp only [z,Prod.mk.eta,Equiv.apply_symm_apply,show Basin.update k p f x x.1 = x.1 from hx]
  apply stable_of_visible
  constructor
  · have ht := pattern_bound _ A hg (target x)
    refine (Nat.mul_le_mul_left 4 ht).trans ?_
    rw [show 4 = (2:ℕ)^2 by decide,← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have := probes_card r 2
    omega
  intro q hq
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hq
  have h1 : form u (row k e p f x z) = true := by
    rw [hz]
    exact (Finset.mem_filter.mp hu).2
  refine (Degree.support d _ (parity_low (row k e p f x) u d hl) z h1).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (mass_bounds _).1

theorem quarter_room : ∀ᶠ i in atTop,
    dimension i / 4 + (quadraticDim i+1)^2 + 2 ≤ slots i (quadraticDim i) := by
  filter_upwards [eventually_ge_atTop 12] with i hi
  have hu : quadraticDim i ^2 ≤ scale i ^5 := Nat.sqrt_le' _
  have hl : i+1 ≤ quadraticDim i := by
    rw [quadraticDim,Nat.le_sqrt,← pow_two]
    exact Nat.pow_le_pow_right (by omega : 0 < i+1) (by decide : 2 ≤ 5)
  unfold slots
  rw [dim_eq]
  apply Nat.le_sub_of_add_le
  apply Nat.le_sub_of_add_le
  have hh := Nat.div_mul_le_self (2*scale i^5) 4
  nlinarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
