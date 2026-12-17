import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRemixBudget

/-! # Transferring joint success to ordinary binary LWE search -/

open OracleComp Matrix Filter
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
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (publicSamples k)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Wide" => BatchTranscript R n r₀

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

theorem scarce (hl : Hard dimension) (hn : ¬Circular) :
    ∃ P : Polynomial ℕ, ∀ K : Polynomial ℕ,
      ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
        ∃ᶠ i in atTop, ∀ (h : LayoutFit i (atRoot i) (publicSamples i)) (F : Batch (atRoot i) → System i),
          computes i F (K.eval i) → success i h F (exponentialRadius P i) ≤ δ i := by
  obtain ⟨J,P,ε,hε,hg⟩ := solver_of_failure hl hn
  refine ⟨P,fun K ↦ ?_⟩
  obtain ⟨δ,hδ,hs⟩ := smaller_search hl (mixCost+(K+systemCost)+J)
  refine ⟨_,negligible_ofReal_add hδ (negligible_ofReal_add hε slack_small),?_⟩
  apply (hg.and_eventually ((eventually_ge_atTop 1).and (noise_budget P))).mono
  rintro i ⟨⟨g,hb,hr⟩,hk,hz⟩ h F hf
  obtain ⟨C,c,hc⟩ := success_bound i h g (exponentialRadius P i) _ le_rfl
    (hz.trans (by omega : exponentialRadius P i ≤ exponentialRadius P i + dimension i + 1))
  refine (hc F).trans (add_le_add (hs i _ ?_) (add_le_add hr le_rfl))
  simp only [Polynomial.eval_add]
  exact recover_size i hk h C c F g _ _ hf hb

theorem circular_of_table (hl : Hard dimension)
    (ht : ∀ P : Polynomial ℕ, ∃ K L : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ h : LayoutFit i (atRoot i) (publicSamples i), ∃ F : Batch (atRoot i) → System i,
        computes i F (K.eval i) ∧
        1 ≤ ((L.eval i : ℕ):ℝ) * success i h F (exponentialRadius P i)) :
    Circular := by
  by_contra hn
  obtain ⟨P,hP⟩ := scarce hl hn
  obtain ⟨K,L,hK⟩ := ht P
  obtain ⟨δ,hδ,hd⟩ := hP K
  obtain ⟨i,hi,hf,hb,he⟩ := (hd.and_eventually
    (fit_root.and (hK.and (eventually_small (scaled L hδ))))).exists
  obtain ⟨F,hg,hu⟩ := hb hf
  exact he.not_ge (hu.trans (mul_le_mul_of_nonneg_left (hi hf F hg) (Nat.cast_nonneg _)))

end Mini.Remix

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
