import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanExceptions

/-! # Restricting the third differences to a hidden block -/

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

variable (e : Fin r ⊕ Fin (dimension k - r) ≃ Fin (dimension k))
variable (O : Prediction.Bits (dimension k - r) → View k → Bool)

variable (p : Plan k) (f : Guess k)
local notation "Obs" => PublicTest r k

local notation "target" x:arg => known k e (disclose k e (Prod.fst x))


variable {s : ℕ} (g : Fin s → Guess k)

def basis (x : Sample k) := fun i ↦ Basin.update k p (g i) x x.1

def invariant (x : Sample k) := ∀ i a, Basin.update k p (g i) x a = basis k p g x i

theorem restrict_generated (J : Finset (Fin N)) (hi : ∀ i, e (.inl i) ∈ J)
    (ho : ∀ j, e (.inr j) ∉ J) (x : Sample k) (hg : invariant k p g x)
    (ha : avoids (Basin.update k p f x) (basis k p g x) J) :
    generated (row k e p f x) (auxCols k e p g x) := by
  intro i j l z
  let U : Finset (Fin N) := {e (.inl i),e (.inl j),e (.inl l)}
  have hu : U ⊆ J := by simp [U,Finset.insert_subset_iff,hi]
  obtain ⟨c,hc⟩ := outside_span _ _ J ha _ _ _ (join e Bool (z,disclose k e x.1)) hu
  refine ⟨c,?_⟩
  funext o
  obtain ⟨w,rfl⟩ := e.surjective o
  cases w with
  | inl w =>
    have he : (fun i ↦ auxCols k e p g x i (e (.inl w))) = origin s := by
      funext i
      simp [auxCols,row,known,join,origin]
    change form c (fun i ↦ auxCols k e p g x i (e (.inl w))) = _
    rw [he,form_zero]
    simp [variation,difference,plus,row,known,join]
  | inr w =>
    have he (y : Secret k) : known k e (disclose k e y) (e (.inr w)) = y (e (.inr w)) := by
      simp [known,disclose,join]
    have hh := hc (e (.inr w)) (fun h ↦ ho w (hu h))
    unfold invariant at hg
    simp only [encode,auxCols,row,he,hg,variation,difference,plus,insert_flip]
    exact hh

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
