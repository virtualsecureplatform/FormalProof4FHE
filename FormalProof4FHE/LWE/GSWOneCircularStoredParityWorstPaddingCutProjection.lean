import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFamily

/-! # Matching projections of the two binary error laws -/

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

abbrev CutIndex := Fin N ⊕ Edge k

def cutWord (s : Secret k) : CutIndex k → Bool :=
  Sum.elim s (cutBits k s)

def cutCoset (j : Edge k) (s : Secret k) : CutIndex k → Bool :=
  Sum.elim s (toggle k j (cutBits k s))

def switchVertices (u : Secret k) : Equiv.Perm (Secret k) where
  toFun s i := xor (s i) (u i)
  invFun s i := xor (s i) (u i)
  left_inv s := by funext i; dsimp only; cases s i <;> cases u i <;> rfl
  right_inv s := by funext i; dsimp only; cases s i <;> cases u i <;> rfl

theorem cut_linear (s u : Secret k) (a : CutIndex k) :
    cutWord k (switchVertices k u s) a = xor (cutWord k s a) (cutWord k u a) := by
  cases a with
  | inl => rfl
  | inr l =>
    simp only [cutWord,Sum.elim_inr,cutBits,switchVertices,Equiv.coe_fn_mk]
    cases s l.val.1 <;> cases s l.val.2 <;> cases u l.val.1 <;> cases u l.val.2 <;> rfl

theorem coset_bit (j : Edge k) (s : Secret k) (a : CutIndex k) :
    cutCoset k j s a = xor (cutWord k s a) (decide (a = Sum.inr j)) := by
  cases a with
  | inl => simp [cutCoset,cutWord]
  | inr l =>
    by_cases h : l = j
    · subst l; simp [cutCoset,cutWord,toggle]
    simp [cutCoset,cutWord,toggle,h]

theorem cut_projection {I : Type} (j : Edge k) (r : I → CutIndex k) (u : Secret k)
    (hu : ∀ i, cutWord k u (r i) = decide (r i = Sum.inr j))
    (F : (I → Bool) → ℝ) :
    (𝔼 s, F (cutWord k s ∘ r)) = 𝔼 s, F (cutCoset k j s ∘ r) := by
  symm
  apply Fintype.expect_equiv (switchVertices k u)
  intro s
  apply congrArg F
  funext i
  simp only [Function.comp_apply,coset_bit,cut_linear,hu]

theorem spare_endpoint (j : Edge k) (a : CutIndex k) (ha : a ≠ Sum.inr j) :
    ∃ u : Secret k, cutWord k u (Sum.inr j) = true ∧ cutWord k u a = false := by
  let e := fun i l : Fin N ↦ decide (l = i)
  have h₁ : cutWord k (e j.val.1) (Sum.inr j) = true := by
    simp [cutWord,cutBits,e,(ne_of_lt j.property).symm]
  have h₂ : cutWord k (e j.val.2) (Sum.inr j) = true := by
    simp [cutWord,cutBits,e,ne_of_lt j.property]
  cases a with
  | inl i =>
    by_cases hi' : i = j.val.1
    · exact ⟨_,h₂,by simp [cutWord,e,hi',ne_of_lt j.property]⟩
    exact ⟨_,h₁,by simp [cutWord,e,hi']⟩
  | inr l =>
    have ht : (l.val.1 ≠ j.val.1 ∧ l.val.2 ≠ j.val.1) ∨
        (l.val.1 ≠ j.val.2 ∧ l.val.2 ≠ j.val.2) := by
      by_contra hn
      apply ha
      congr 1
      have h := j.property
      have hl := l.property
      exact Subtype.ext (Prod.ext (by omega) (by omega))
    rcases ht with h|h
    · exact ⟨_,h₁,by simp [cutWord,cutBits,e,h.1,h.2]⟩
    exact ⟨_,h₂,by simp [cutWord,cutBits,e,h.1,h.2]⟩

theorem cut_pair (j : Edge k) (a b : CutIndex k) (F : Bool → Bool → ℝ) :
    (𝔼 s, F (cutWord k s a) (cutWord k s b)) =
      𝔼 s, F (cutCoset k j s a) (cutCoset k j s b) := by
  have hex : ∃ u : Secret k, cutWord k u a = decide (a = Sum.inr j) ∧
      cutWord k u b = decide (b = Sum.inr j) := by
    by_cases ha : a = Sum.inr j
    · subst a
      by_cases hb : b = Sum.inr j
      · subst b
        obtain ⟨u,h,_⟩ := spare_endpoint k j (Sum.inl j.val.1) (by simp)
        exact ⟨u,by simp [h],by simp [h]⟩
      obtain ⟨u,h,g⟩ := spare_endpoint k j b hb
      exact ⟨u,by simp [h],by simp [g,hb]⟩
    by_cases hb : b = Sum.inr j
    · subst b
      obtain ⟨u,h,g⟩ := spare_endpoint k j a ha
      exact ⟨u,by simp [g,ha],by simp [h]⟩
    have hz (l : CutIndex k) : cutWord k (fun _ ↦ false) l = false := by
      cases l <;> rfl
    exact ⟨fun _ ↦ false,by simp [hz,ha],by simp [hz,hb]⟩
  obtain ⟨u,h,g⟩ := hex
  exact cut_projection k j (fun i : Bool ↦ if i then a else b) u
    (by intro i; cases i; exact g; exact h) (fun v ↦ F (v true) (v false))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
