import FormalProof4FHE.LWE.GSWOneCircularShortIndexError

/-! # A constant fraction of the upper word under the original assumption -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ShortIndex
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HighWord (hi)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem secure (hl : regular) (P T : Polynomial ℕ) (F : SquarePad.Readers)
    (hf : SquarePad.Efficient P F)
    (hg : ∀ᶠ i in atTop, PrefixLists.Short i (first i) (aux (start i)) (T.eval i) (F i)) :
    SquarePad.Near F := by
  obtain ⟨δ,_,hd,hc⟩ := OuterLWE.uniform_cost FreeSet.index aux hl
    (budget (PrefixLists.budget P))
  have ht := scaled T (preserve hd)
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add ProductBaseline.small small) ht)
  filter_upwards [large,OneSquare.large,hg] with i hi he hg
  obtain ⟨hr,hh⟩ := hg
  have hw := (widths i hi).2
  exact ENNReal.ofReal_le_ofReal
    (WiderRow.finite i (start i) (by omega) (samples i hi) (smaller i) he hr P (F i) (hf i)
      hh (δ := δ (start i)) (fun f h ↦ hc _ _ (h.budget (gate i hi _))))

theorem labeled (hl : regular) (P T : Polynomial ℕ) (F : SquarePad.Readers)
    (hf : SquarePad.Efficient P F)
    (hg : ∀ᶠ i in atTop,
      ∃ hr : first i ≤ aux i, PrefixLists.Extra i hr (T.eval i) (F i)) : SquarePad.Near F := by
  refine secure hl P T F hf ?_
  filter_upwards [large,hg] with i hi he
  obtain ⟨_,he⟩ := he
  exact ⟨add i hi,PrefixLists.covers i (add i hi) _ he⟩

theorem compiled (hl : regular) (P T : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hg : ∀ᶠ i in atTop, ∃ hr : first i ≤ aux i,
      PrefixLists.Extra i hr (T.eval i) (SquarePad.read i (F i))) :
    DigitSlice.Secure noise F :=
  (SquarePad.compiled hl P F hf).mpr
    (labeled hl _ T _ (PrefixPrivacy.size P F hf) hg)

end

end FormalProof4FHE.LWE.GSWOneCircular.ShortIndex
