import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutTableJoin

/-! # Retaining shared coordinates suffices for exact local joins -/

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

variable {l : ℕ}

def dependsAt {α : Type} (A : Set (Fin (dimension k))) (f' : Secret k → α) :=
  ∀ s t, (∀ i ∈ A, s i = t i) → f' s = f' t

def recordsBits (A : Set (Fin (dimension k))) (τ : Secret k → Fin l) :=
  ∀ s t, τ s = τ t → ∀ i ∈ A, s i = t i

theorem shared_coordinates (X : System k) (a b : CutTable k l) (τ : Secret k → Fin l)
    (op : Bool → Bool → Bool) (A B₁ C : Set (Fin N))
    (ha : dependsAt k A (fun s ↦ a.wire (labelInput k s X)))
    (hb : dependsAt k B₁ (fun s ↦ b.wire (labelInput k s X)))
    (hc : dependsAt k C τ)
    (hx : recordsBits k (A ∩ (B₁ ∪ C)) a.tag)
    (hy : recordsBits k (B₁ ∩ (A ∪ C)) b.tag) : joinsAt k X a b τ op := by
  intro r s t hs ht
  let v : Secret k := fun i ↦ if i ∈ A then s i else if i ∈ B₁ then t i else r i
  refine ⟨v,hc v r ?_,congrArg₂ op (ha v s ?_) (hb v t ?_)⟩
  · intro i hi'
    unfold v
    split
    · exact hx s r hs i ⟨‹_›,Or.inr hi'⟩
    split
    · exact hy t r ht i ⟨‹_›,Or.inr hi'⟩
    rfl
  · intro i hi'
    exact ite_eq_left hi'
  intro i hi'
  unfold v
  rw [ite_eq_left hi']
  split
  · rename_i hn
    exact (hx s r hs i ⟨hn,Or.inl hi'⟩).trans (hy t r ht i ⟨hi',Or.inl hn⟩).symm
  rfl

theorem tag_exists (A : Finset (Fin N)) (h : 2^A.card ≤ l) :
    ∃ τ : Secret k → Fin l, dependsAt k (A : Set (Fin N)) τ ∧
      recordsBits k (A : Set (Fin N)) τ := by
  have ht : Fintype.card (↥A → Bool) ≤ Fintype.card (Fin l) := by simpa using h
  obtain ⟨f'⟩ := Function.Embedding.nonempty_of_card_le ht
  refine ⟨fun s ↦ f' (fun i ↦ s i),?_,?_⟩
  · intro s t hs
    exact congrArg f' (funext (fun i ↦ hs i i.property))
  intro s t hs i hi'
  exact congrFun (f'.injective hs) ⟨i,hi'⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
