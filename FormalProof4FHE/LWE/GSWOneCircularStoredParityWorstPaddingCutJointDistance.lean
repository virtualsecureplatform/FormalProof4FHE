import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointSplit

/-! # A bound on atypical Hamming distance between two circuit outputs -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


noncomputable def atypicalAgainst (hk : 3 ≤ k) (r : Slots k) (S : Finset (Fin N))
    (u : Secret k → System k → Secret k) (g : System k → Secret k) :=
  rowMean k hk r (fun s e A ↦ flag (atypical k S.card
    (hitCount k S (u s (equations k A s e)) (g (omitInternal k S A s e)))))

theorem four_against (hk : 3 ≤ k) (r : Slots k) (S P W : Finset (Fin N))
    (he : P ∪ W = S) (hd : Disjoint P W) (hp : 0 < P.card) (hw : 0 < W.card)
    (u : Secret k → System k → Secret k) (g : System k → Secret k) :
    atypicalAgainst k hk r S u g ≤
      (rareAgainst k hk r S P u g false + rareAgainst k hk r S P u g true) +
      (rareAgainst k hk r S W u g false + rareAgainst k hk r S W u g true) := by
  subst S
  simp only [atypicalAgainst,rareAgainst,rowMean,← expectation_add,← Finset.expect_add_distrib,
    Bool.xor_false,Bool.xor_true]
  apply Span.mono_E
  intro s
  apply Span.mono_E
  intro e
  apply Finset.expect_le_expect
  intro A _
  exact split_atypical k P W hd hp hw _ _

theorem atypical_against_bound (hk : 3 ≤ k) (r : Slots k) (S : Finset (Fin N))
    (u : Secret k → System k → Secret k) (g : System k → Secret k) (hd : 0 < d) (hs : 2*d ≤ S.card)
    (loss ε : ℝ) (h₄ : 0 ≤ loss) (he : ∀ U P : Finset (Fin N), U.card = d → U ⊆ S → ∀ c t,
      loss +
        |jointRead k hk r U S (hitTest k P g c t) u - jointIndependent k U (hitTest k P g c t)| ≤ ε) :
    loss + atypicalAgainst k hk r S u g ≤
      4*(ε + Real.exp (-(k+1:ℝ))) := by
  obtain ⟨P,hp,hc⟩ := Finset.exists_subset_card_eq (show d ≤ S.card by omega)
  let W := S \ P
  have hw : d ≤ W.card := by rw [Finset.card_sdiff_of_subset hp]; omega
  obtain ⟨U,hu,ht⟩ := Finset.exists_subset_card_eq hw
  have hh : Disjoint P W := Finset.disjoint_sdiff
  have hw' : W ⊆ S := Finset.sdiff_subset
  have h₁ (c : Bool) := rare_against_bound k hk r U S P u g c (hh.mono_right hu)
    (by omega) loss ε (he U P ht (hu.trans hw') c)
  have h₂ (c : Bool) := rare_against_bound k hk r P S W u g c hh.symm
    (by omega) loss ε (he P W hc hp c)
  have h₃ := four_against k hk r S P W (Finset.union_sdiff_of_subset hp) hh
    (by omega) (by omega) u g
  linarith only [h₁ false,h₁ true,h₂ false,h₂ true,h₃,h₄]

noncomputable def atypicalRate (hk : 3 ≤ k) (r : Slots k) (S : Finset (Fin N))
    (f g : System k → Secret k) :=
  atypicalAgainst k hk r S (fun _ ↦ f) g

theorem four_tails (hk : 3 ≤ k) (r : Slots k) (S P W : Finset (Fin N))
    (he : P ∪ W = S) (hd : Disjoint P W) (hp : 0 < P.card) (hw : 0 < W.card)
    (f g : System k → Secret k) :
    atypicalRate k hk r S f g ≤
      (rareRead k hk r S P f g false + rareRead k hk r S P f g true) +
      (rareRead k hk r S W f g false + rareRead k hk r S W f g true) := by
  exact four_against k hk r S P W he hd hp hw (fun _ ↦ f) g

theorem atypical_bound (hk : 3 ≤ k) (r : Slots k) (S : Finset (Fin N))
    (f g : System k → Secret k) (hd : 0 < d) (hs : 2*d ≤ S.card)
    (ε : ℝ) (he : ∀ U P : Finset (Fin N), U.card = d → U ⊆ S → ∀ c t,
      equationRisk k f (narrowPrecision k) +
        jointDeviation k hk r U S f (hitTest k P g c t) ≤ ε) :
    equationRisk k f (narrowPrecision k) + atypicalRate k hk r S f g ≤
      4*(ε + Real.exp (-(k+1:ℝ))) := by
  refine atypical_against_bound k hk r S (fun _ ↦ f) g hd hs _ ε ?_ he
  apply Finset.expect_nonneg
  intro A _
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
