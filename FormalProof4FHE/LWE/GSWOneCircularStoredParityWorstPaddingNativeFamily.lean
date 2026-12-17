import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingNativeGates

/-! # A sufficient adaptive approximation problem on ordinary binary LWE -/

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

def efficient (g : Batch k → Secret k) (b : ℕ) :=
  ∀ o, Builds raw {fun x ↦ g x o} b

theorem best_ordinary (b : ℕ) :
    ∃ g : Batch k → Secret k, efficient k g b ∧
      ∀ f, efficient k f b → ordinary k f ≤ ordinary k g := by
  let U := Finset.univ.filter (fun g ↦ efficient k g b)
  have hn : U.Nonempty := by
    refine ⟨fun _ _ ↦ false,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun o ↦ ?_⟩⟩
    exact (Builds.constant _ _).budget (Nat.zero_le _)
  obtain ⟨g,hg,hm⟩ := Finset.exists_max_image U (ordinary k) hn
  exact ⟨g,(Finset.mem_filter.mp hg).2,fun f hf ↦ hm f (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hf⟩)⟩

theorem rare_builders (hl : Hard dimension) (hn : ¬Circular) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ Q : Polynomial ℕ, ∃ᶠ i in atTop,
        ∀ F : Builder i, built i F (P.eval i) → hitRate i F (Q.eval i) ≤ δ i := by
  obtain ⟨J,ε,hε,h⟩ := short_of_failure hl hn
  let L := P+systemCost+J
  choose G hg hm using fun i ↦ best_ordinary i (L.eval i)
  refine ⟨fun i ↦ ordinary i (G i) + ε i,
    negligible_ofReal_add (ordinary_secure hl L G hg) hε,fun Q ↦ ?_⟩
  apply ((h (demand Q)).and_eventually (eventually_ge_atTop 1)).mono
  rintro i ⟨⟨g,hs,hr⟩,hi'⟩ F hf
  refine (hit_bound i g F (Q.eval i) ((demand Q).eval i) ?_ ?_).trans
    (add_le_add (hm i _ ?_) hr)
  · rw [demand_eval]; omega
  · rw [demand_eval]; omega
  simp only [L,Polynomial.eval_add]
  exact search_size i hi' F g _ _ hf hs

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

theorem circular_of_builder (hl : Hard dimension) (P Q L : Polynomial ℕ)
    (h : ∀ᶠ i in atTop, ∃ F : Builder i, built i F (P.eval i) ∧
      1 ≤ (↑(L.eval i) : ℝ) * hitRate i F (Q.eval i)) : Circular := by
  by_contra hn
  obtain ⟨δ,hδ,hr⟩ := rare_builders hl hn P
  have ht := eventually_small (scaled L hδ)
  obtain ⟨i,hs,⟨F,hf,hb⟩,he⟩ := ((hr Q).and_eventually (h.and ht)).exists
  exact he.not_ge (hb.trans (mul_le_mul_of_nonneg_left (hs F hf) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
