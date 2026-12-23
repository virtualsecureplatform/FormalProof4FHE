import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingSyndromeGap

/-! # A list of modular preimages using only the observed public matrix and body -/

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

def admissible (b : ℕ) (x : ErrorInput k) := ∀ p, (mag (x.2 p)).natAbs ≤ b

noncomputable def domain (b : ℕ) := Finset.univ.filter (admissible k b)

noncomputable def options (b : ℕ) (A : MatA) (U : MatE) (z : NoiseT) :=
  (domain k b).filter (fun x ↦ syndrome k A U x = z)

theorem options_bound (b : ℕ) (hc : ∀ X : System k, (solutions k X b).card < cap k)
    (A : MatA) (U : MatE) (hu : IsUnit U) (z : NoiseT) :
    (options k b A U z).card < cap k := by
  refine lt_of_le_of_lt (Finset.card_le_card ?_)
    (compressed_bound k b hc (basis k A U) (domain k b)
      (fun x hx ↦ (Finset.mem_filter.mp hx).2) (U⁻¹ *ᵥ z))
  intro x hx
  obtain ⟨he,rfl⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨he,(syndrome_eq k A U hu x).symm⟩

abbrev Inverter := (MatA) → (MatE) → (NoiseT) → ErrorInput k

noncomputable def selectOption (b : ℕ) (j : Fin (cap k)) : Inverter k :=
  fun A U z ↦
    let L := options k b A U z
    if hj : j.val < L.card then
      ((Finset.equivFinOfCardEq (show L.card = L.card from rfl)).symm ⟨j.val,hj⟩).val
    else (fun _ ↦ false,0)

theorem covers_input (b : ℕ) (hc : ∀ X : System k, (solutions k X b).card < cap k)
    (A : MatA) (U : MatE) (hu : IsUnit U) (x : ErrorInput k) (hx : admissible k b x) :
    ∃ j, selectOption k b j A U (syndrome k A U x) = x := by
  let L := options k b A U (syndrome k A U x)
  have hx' : x ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
  let e := Finset.equivFinOfCardEq (show L.card = L.card from rfl)
  let j := e ⟨x,hx'⟩
  refine ⟨⟨j.val,j.isLt.trans (options_bound k b hc A U hu _)⟩,?_⟩
  simp only [selectOption]
  rw [dite_eq_left j.isLt]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx'⟩)

def exactHit (G : Inverter k) (A : MatA) (U : MatE) (x : ErrorInput k) : ℝ :=
  if G A U (syndrome k A U x) = x then 1 else 0

theorem sum_hits (b : ℕ) (hc : ∀ X : System k, (solutions k X b).card < cap k)
    (A : MatA) (U : MatE) (x : ErrorInput k) (hx : admissible k b x) :
    unitTest k U ≤ ∑ j, exactHit k (selectOption k b j) A U x := by
  have hp (j) : 0 ≤ exactHit k (selectOption k b j) A U x := by
    unfold exactHit
    split <;> norm_num
  unfold unitTest
  split
  · next hu =>
      obtain ⟨j,hj⟩ := covers_input k b hc A U hu x hx
      refine le_trans ?_ (Finset.single_le_sum (s := Finset.univ)
        (fun i _ ↦ hp i) (Finset.mem_univ j))
      simp only [exactHit,ite_eq_left hj,le_refl]
  exact Finset.sum_nonneg (fun j _ ↦ hp j)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
