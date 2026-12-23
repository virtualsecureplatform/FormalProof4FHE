import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingFiberCount

/-! # An image-size obstruction for the first compression in normal form -/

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

abbrev ErrorInput := Secret k × (NoiseT)

def compressed (C : Coefficients k) (x : ErrorInput k) : NoiseT :=
  fun p ↦ dotProduct (binaryEmbed x.1) (C p) + shiftedError k x.1 x.2 p

def asSystem (C : Coefficients k) (z : NoiseT) : System k := fun p ↦ (C p,z p)

theorem compressed_solution (C : Coefficients k) (x : ErrorInput k) (b : ℕ)
    (hx : ∀ p, (mag (x.2 p)).natAbs ≤ b) :
    x.1 ∈ solutions k (asSystem k C (compressed k C x)) b := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  intro p
  simpa only [asSystem,compressed,residual,shiftedError,← add_assoc,add_sub_cancel_left] using hx p

theorem compressed_injective (C : Coefficients k) (x y : ErrorInput k)
    (hz : compressed k C x = compressed k C y) (hs : x.1 = y.1) : x = y := by
  refine Prod.ext hs ?_
  funext p
  have h := congrFun hz p
  simp only [compressed,shiftedError,hs,add_right_inj] at h
  exact h

theorem compressed_bound (b : ℕ) (hc : ∀ X : System k, (solutions k X b).card < cap k)
    (C : Coefficients k) (F : Finset (ErrorInput k))
    (hf : ∀ x ∈ F, ∀ p, (mag (x.2 p)).natAbs ≤ b) (z : NoiseT) :
    (F.filter (fun x ↦ compressed k C x = z)).card < cap k := by
  refine lt_of_le_of_lt (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) (hc (asSystem k C z))
  · intro x hx
    obtain ⟨hu,rfl⟩ := Finset.mem_filter.mp hx
    exact compressed_solution k C x b (hf x hu)
  intro x hx y hy he
  exact compressed_injective k C x y
    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he

theorem image_lower {Y₁ : Type} [DecidableEq Y₁] (b : ℕ)
    (hc : ∀ X : System k, (solutions k X b).card < cap k)
    (C : Coefficients k) (F : Finset (ErrorInput k))
    (hf : ∀ x ∈ F, ∀ p, (mag (x.2 p)).natAbs ≤ b)
    (f : ErrorInput k → Y₁) (π : Y₁ → (NoiseT))
    (hπ : ∀ x ∈ F, π (f x) = compressed k C x) :
    F.card ≤ (F.image f).card * (cap k - 1) := by
  have hm : Set.MapsTo f (↑F) (↑(F.image f)) := fun x hx ↦ Finset.mem_image_of_mem _ hx
  rw [Finset.card_eq_sum_card_fiberwise hm,← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro y _
  refine le_trans (Finset.card_le_card ?_)
    (Nat.le_sub_one_of_lt (compressed_bound k b hc C F hf (π y)))
  intro x hx
  obtain ⟨hu,rfl⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hu,(hπ x hu).symm⟩

theorem no_compression (Q : Polynomial ℕ) :
    ∀ᶠ i in atTop, ∀ (C : Coefficients i) (F : Finset (ErrorInput i)),
      (∀ x ∈ F, ∀ p, (mag (x.2 p)).natAbs ≤ Q.eval i) →
      F.card ≤ (F.image (compressed i C)).card * (cap i - 1) := by
  filter_upwards [fiber_eventually Q] with i h
  exact fun C F hf ↦ image_lower i _ h C F hf (compressed i C) id (fun _ _ ↦ rfl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
