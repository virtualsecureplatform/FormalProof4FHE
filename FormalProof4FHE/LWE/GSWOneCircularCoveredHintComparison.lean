import FormalProof4FHE.LWE.GSWOneCircularAnchoredHintSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeBlockPrice

/-! # Uniform price of exterior-dependent tests on alternating observations -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CoveredHint
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open PrecisionGates (twoWidths twoWidths_fits)
open AlternatingHint (hint answer)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open GSWQuadraticPreimage (splitEquiv)

open AnchoredHint (attachOne deltaAtKey layout nativeRange free lifted)
open NativeBlock (Apart Consistent)
open Mini.Remix (index_negligible)

/-! ## Choosing the observer after the exterior bits -/

section

variable {n : ℕ} {V : Type}
local notation "Keys" => Bits n
variable (U : Bits n → Finset (Fin n))

/-- Among the keys agreeing on the exterior, a short list of keys suffices
to represent all the possible values. The list can vary with the exterior. -/
def Few (F : Keys → V) (r : ℕ) : Prop :=
  ∀ s, ∃ A : Finset (Bits n), A.card ≤ r ∧ ∀ t, Apart (U s) s t →
    ∃ u ∈ A, F t = F u

theorem compose {Z : Type} {r : ℕ} {F : Keys → V} (h : Few U F r) (G : V → Z) :
    Few U (G ∘ F) r := by
  intro s
  obtain ⟨A,ha,hh⟩ := h s
  refine ⟨A,ha,fun t ht ↦ ?_⟩
  obtain ⟨u,hu,he⟩ := hh t ht
  exact ⟨u,hu,congrArg G he⟩

theorem stable {F : Keys → V} (h : ∀ s t, Apart (U s) s t → F t = F s) :
    Few U F 1 := by
  intro s
  exact ⟨{s},by simp,fun t ht ↦ ⟨s,Finset.mem_singleton_self s,h s t ht⟩⟩

end

section

variable (k : ℕ)
local notation "idx" => atRoot k
local notation "Ks" => Bits (dimension (atRoot k))
local notation "Obs" => HelperEntropy.Observation (atRoot k)
local notation "Base" => HelperEntropy.signals (atRoot k)
local notation "T" => AnchoredHint.Test (atRoot k) (d := dimension (atRoot k))
local notation "W" => AnchoredHint.signs (atRoot k) (d := dimension (atRoot k))
local notation "Active" => NativeBlock.Price (atRoot k) (narrow (atRoot k))
  (twoWidths (atRoot k))
local notation "bill" P:arg => Polynomial.eval (atRoot k) (AnchoredHint.gatePoly P)
local notation "cells" => Bits (dimension (atRoot k)) → Finset (Fin (dimension (atRoot k)))

theorem price {L : Type} {r j : ℕ} {δ : ℝ} (hp : Active r j δ)
    (U : cells) (hu : Consistent U) (ht : ∀ s, twoWidths idx ≤ (U s).card)
    (F : Ks → L) (hf : Few U F j) (K : L → Obs → ProbComp Bool)
    (hk : ∀ s, Mixture Base (K (F s)) r) :
    (𝔼 s, NativeBlock.loss idx (narrow idx) (K (F s)) s) ≤ δ := by
  let G := fun s ↦ K (F s)
  rw [NativeBlock.cell_mean U hu]
  refine Finset.expect_le Finset.univ_nonempty fun s _ ↦
    NativeBlock.priced_cell idx (narrow idx) hp G hk (U s) s (ht s) ?_
  obtain ⟨L,hL,h⟩ := hf s
  refine ⟨L.image (fun t ↦ NativeBlock.row idx (G t)),
    Finset.card_image_le.trans hL,fun t h' ↦ ?_⟩
  obtain ⟨u,hu',he⟩ := h t h'
  exact Finset.mem_image.mpr ⟨u,hu',by simp only [G,he]⟩

theorem cover {j : ℕ} {δ : ℝ} (P : Polynomial ℕ)
    (hp : Active (bill P) j δ) (U : cells) (hu : Consistent U)
    (ht : ∀ s, twoWidths idx ≤ (U s).card) (F : Ks → T)
    (hf : Few U F j) (hd : ∀ s, Mixture W (F s) (P.eval k)) (b : ℕ) :
    (𝔼 s, |deltaAtKey idx b s (F s)|) ≤ δ + δ := by
  let f : Ks → Set.range F := fun s ↦ ⟨F s,s,rfl⟩
  have hm (l : Set.range F) : Mixture W l.val (P.eval k) := by
    obtain ⟨s,hs⟩ := l.property
    rw [← hs]
    exact hd s
  have hs : Few U f j := by
    intro s
    obtain ⟨A,ha,h⟩ := hf s
    refine ⟨A,ha,fun t ht' ↦ ?_⟩
    obtain ⟨u,hu',he⟩ := h t ht'
    exact ⟨u,hu',Subtype.ext he⟩
  apply AnchoredHint.finite idx f Subtype.val (AnchoredHint.room _ _ le_rfl) hm
  intro K hk
  apply price k hp U hu ht f hs K
  intro s
  obtain ⟨I,hI,p,g,hg,ht',hf',he⟩ := hk (f s)
  exact ⟨I,hI,p,g,hg,ht',fun x ↦ (hf' x).budget (AnchoredHint.gate_count k P le_rfl),he⟩

end

/-! ## Conditional security on a partition into subcubes -/

section

variable (k : ℕ)
local notation "idx" => atRoot k
local notation "d" => free nativeRange k
local notation "b" => width (atRoot k) - 2 * scale k
local notation "Test" => NativeTriangle.Table (layout nativeRange) k ×
  NativeTriangle.Table (layout nativeRange) k → ProbComp Bool
local notation "Wire" => SplitSeed.signals (layout nativeRange) k
local notation "fixed" s:arg tag:arg t:arg =>
  AlternatingHint.fixed (layout nativeRange) k (lifted nativeRange k s) tag t
local notation "cells" => Bits (free nativeRange k) → Finset (Fin (free nativeRange k))
local notation "all" => Bits (free nativeRange k) → NativeTriangle.Table (layout nativeRange) k ×
  NativeTriangle.Table (layout nativeRange) k → ProbComp Bool

def Covered (n r j : ℕ) (ε : ℝ) :=
  ∀ (U : Bits n → Finset (Fin n)), Consistent U →
    (∀ s, twoWidths idx ≤ (U s).card) →
    ∀ (F : Bits n → AnchoredHint.Test idx («d» := n)),
      Few U F j → (∀ s, Mixture (AnchoredHint.signs idx («d» := n)) (F s) r) →
      (𝔼 s, |deltaAtKey idx b s (F s)|) ≤ ε

def Supports (r j : ℕ) (ε : ℝ) :=
  ∀ (U : cells), Consistent U →
    (∀ s, twoWidths idx ≤ (U s).card) →
    ∀ (F : all), Few U F j → (∀ s, Mixture Wire (F s) r) →
      (𝔼 s, |score (fixed s false true) (F s) - score (fixed s false false) (F s)|) ≤ ε

theorem reads {r j : ℕ} {ε : ℝ} (hc : Covered k d r j ε) : Supports k r j ε := by
  intro U hu ht F hf hd
  simp_rw [AnchoredHint.identify]
  exact hc U hu ht F hf hd

theorem security (hl : Hard twoWidths) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, Supports i (P.eval i) (J.eval i) (ε i) := by
  obtain ⟨δ,he,h⟩ := NativeBlock.pricing twoWidths hl (AnchoredHint.gatePoly P)
    (NativeTable.rescale J)
  have hv := index_negligible he
  refine ⟨fun i ↦ δ (atRoot i) + δ (atRoot i),negligible_ofReal_add hv hv,?_⟩
  filter_upwards [AnchoredHint.shorter] with i hi
  apply reads
  rw [AnchoredHint.match_size nativeRange i hi]
  intro U hu ht F hf hd
  apply cover i P (h _) U hu ht F _ hd
  intro s
  obtain ⟨A,ha,hh⟩ := hf s
  exact ⟨A,ha.trans (NativeTable.rescale_bound i J),hh⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.CoveredHint
