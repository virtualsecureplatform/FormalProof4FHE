import FormalProof4FHE.LWE.GSWOneCircularTableShiftProjection

/-! # Affine changes selected from independent symbols -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.TableShift

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open Extrapolate (score)
open BoundedMoment
open StoredParity.Circuit (Circular)
open TFHE.NoiseBounds GSWQuadraticPreimageGSW
open NativeBias (uniform_average iid_average)
open HelperEntropy (padding modulus_split high)
open Recycle (encode rows)
open NativeTriangle (realCost correction reader raiseBatch compiled_bound)
open PrecisionGates (twoWidths twoWidths_fits)

open NativeTriangle (down low low_apply move)
open NativeShift (shifted shifted_gates)
open BareTriangle (sample output project projected observer)

open BlockChoice (countAt cells hint)
open ChoiceTable (blocks key)
open NativeTriangle (DimFamily)

theorem block_valid (l k c : ℕ) (hl : 1 ≤ l) (ht : l ≤ 4) (h1 : 4096 ≤ k)
    (h2 : 128 ≤ FreshSphere.order k) (hm : atRoot k ≤ k) (hc : c ≤ 2^hint k) :
    Valid (blocks l) k (ChoiceTable.Input l k) c (key l k) := by
  let E := NativeTriangle.split (blocks l) k
  let inside := ChoiceTable.inside E
  have hb := (ChoiceTable.size_bound k l hl ht (by omega) hm).symm.le
  let f : Fin (countAt k l) × Fin (cells k l) ↪ Fin ((blocks l).len k) := BlockChoice.place hb
  refine ⟨countAt k l,fun x ↦ (BlockChoice.support f x).map inside,?_,?_,
    (Finset.map_injective inside).comp (BlockChoice.injective f),?_⟩
  · intro x
    rw [ChoiceTable.key_eq hb]
    exact ChoiceTable.padded E (BlockChoice.support f x)
  · intro x
    rw [Finset.card_map,BlockChoice.size]
  rw [BlockChoice.volume]
  exact BlockChoice.enough k _ _ h1 h2 (BlockChoice.groups k l hl).2
    (BlockChoice.volume_bound k l hl) hc

def amplify (m : DimFamily) (k : ℕ) (Z : NativeTriangle.Table m k) :=
  ((2 : ZMod (modulus (atRoot k)))^(PairRaise.base k)) • Z

theorem block (l : ℕ) (hl : 1 ≤ l) (ht : l ≤ 4) (h : Hard twoWidths)
    (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (J : Type) [Fintype J] (label : ChoiceTable.Input l i → J)
        (D : J → ViewObserver i) (Z : J → NativeTriangle.Table (blocks l) i),
        Fintype.card J ≤ 2^hint i →
        (∀ r, Mixture (StoredParity.Circuit.wires i) (D r) (P.eval i)) →
        (𝔼 x, deviation (blocks l) i (D (label x)) (key l i x)
          (phase (key l i x) (amplify (blocks l) i (Z (label x))))) ≤ ε i := by
  obtain ⟨ε,he,hε⟩ := security (blocks l) h P
  refine ⟨ε,he,?_⟩
  filter_upwards [hε,BlockChoice.ready,smaller] with i hi hr hm
  intro J _ lab D Z hc hD
  have : NeZero (cells i l) := ⟨by unfold cells; positivity⟩
  exact hi _ _ _ lab D (fun r ↦ amplify (blocks l) i (Z r))
    (block_valid l i _ hl ht hr.1 hr.2 hm hc) hD
    (fun r ↦ scaled (blocks l) i (Z r) hm)

end FormalProof4FHE.LWE.GSWOneCircular.TableShift
