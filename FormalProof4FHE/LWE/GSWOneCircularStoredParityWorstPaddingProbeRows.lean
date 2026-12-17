import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingProbeGates

/-! # Uniform masks and the exact product shift on selected native rows -/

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

abbrev Slots := Edge k ↪ Fin M

theorem slots_exist : Nonempty (Slots k) := by
  have he : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin]
  have ht : 0 < (native k).levels := by change 0 < (k+1)^2; positivity
  exact he.trans ((Nat.mul_le_mul_left N ((Nat.le_succ _).trans
    (Nat.le_mul_of_pos_right _ ht))).trans (Nat.le_add_left _ _))

def selected (hk : 3 ≤ k) (slot : Slots k) : Pad k →+ Coefficients k where
  toFun A j i := trim k hk (A i (slot j))
  map_zero' := by funext j i; exact map_zero (trim k hk)
  map_add' C E := by funext j i; exact map_add (trim k hk) _ _

theorem selected_onto (hk : 3 ≤ k) (slot : Slots k) : Function.Surjective (selected k hk slot) := by
  intro A
  let F := fun j i ↦ ((A j i).val : R)
  refine ⟨Matrix.of fun i j ↦ Function.extend slot F 0 j i,?_⟩
  funext j i
  change trim k hk (Function.extend slot F 0 (slot j) i) = _
  rw [slot.injective.extend_apply]
  simp only [F,map_natCast,ZMod.natCast_zmod_val]

theorem selected_uniform (hk : 3 ≤ k) (slot : Slots k) (F : Coefficients k → ℝ) :
    (𝔼 C : Pad k, F (selected k hk slot C)) = 𝔼 A, F A := by
  let r := selected k hk slot
  have h (A : Coefficients k) : (𝔼 C, F (r C)) = 𝔼 C, F (r C + A) := by
    obtain ⟨E,rfl⟩ := selected_onto k hk slot A
    symm
    apply Fintype.expect_equiv (Equiv.addRight E)
    intro C
    exact congrArg F (map_add r C E).symm
  calc
    _ = 𝔼 A : Coefficients k, 𝔼 C, F (r C + A) := by
      simp_rw [← h]
      rw [Finset.expect_const Finset.univ_nonempty]
    _ = _ := by
      rw [Finset.expect_comm]
      have ht (C : Pad k) : (𝔼 A, F (r C + A)) = 𝔼 A, F A :=
        Fintype.expect_equiv (Equiv.addLeft (r C)) _ _ (fun _ ↦ rfl)
      simp_rw [ht]
      rw [Finset.expect_const Finset.univ_nonempty]


theorem translated_form (hk : 3 ≤ k) (slot : Slots k) (s : Secret k) (A : Pad k) (e : Body k) :
    translated k hk slot (A,binaryEmbed s ᵥ* A + e) (trueShift k s) =
    equations k (selected k hk slot A) s (fun j ↦ trim k hk (e (slot j))) := by
  funext t
  refine Prod.ext ?_ ?_
  · simp only [translated,Prod.fst_add,trueShift,add_zero]
    rfl
  simp only [translated,Prod.snd_add,trueShift,sample_phase,equations]
  rw [add_right_comm]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
