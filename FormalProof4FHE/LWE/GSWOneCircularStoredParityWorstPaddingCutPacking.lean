import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRowGrid

/-! # Packing selected folded rows -/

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

def aligns (b : ℕ) (s : Secret k) (e : Fin m ↪ Edge k) (X : System k) :=
  ∀ i, closeRow k b s (e i) (X (e i))

def pushGrid (b d : ℕ) (e : Fin m ↪ Edge k) (X : System k) (z : Fin m → Fin d) :
    System k := fun j ↦ ((X j).1, (X j).2 +
      ∑ i, if e i = j then rowGrid k b d (z i) else 0)

theorem aligned_count (b d : ℕ) (hd : (4*b+2)*d ≤ D)
    (s : Secret k) (e : Fin m ↪ Edge k) :
    Fintype.card {X // aligns k b s e X} * d^m ≤ Fintype.card (System k) := by
  let g : {X // aligns k b s e X} × (Fin m → Fin d) → System k :=
    fun p ↦ pushGrid k b d e p.1.val p.2
  have hg : Function.Injective g := by
    rintro ⟨⟨X,hx⟩,z⟩ ⟨⟨Y₁,hy⟩,z'⟩ h
    change pushGrid k b d e X z = pushGrid k b d e Y₁ z' at h
    have hz : z = z' := by
      funext i
      apply row_grid_unique k b d hd _ _ s (e i) _ _ (hx i) (hy i)
      simpa [pushGrid,e.injective.eq_iff] using congrFun h (e i)
    subst z'
    have he : X = Y₁ := by
      funext j
      simpa [pushGrid,← Prod.ext_iff] using congrFun h j
    subst Y₁
    rfl
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective g hg

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
