import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleSpectrum

/-! # A degree condition on the original two-guess observer -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid
open Prediction Interaction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {m n d : ℕ} (fit : d * (m*m) ≤ n)

def degree (w : Bits n) := (Finset.univ.filter fun i ↦ w i = true).card

theorem unique_strip (side : Bool) (i j : Fin m) (t : Fin n)
    (hi : t ∈ strip fit side {i}) (hj : t ∈ strip fit side {j}) : i = j := by
  simp only [strip, Finset.singleton_biUnion, Finset.mem_biUnion,
    Finset.mem_map] at hi hj
  obtain ⟨u,_,a,_,ha⟩ := hi
  obtain ⟨v,_,b,_,hb⟩ := hj
  have he := ha.trans hb.symm
  cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true,cell] at he <;>
    have hp := finProdFinEquiv.injective (congrArg Prod.snd
      (finProdFinEquiv.injective (Fin.castLE_injective fit he)))
  · exact congrArg Prod.snd hp
  · exact congrArg Prod.fst hp

theorem degree_bound (side : Bool) (w : Bits n) :
    (touched fit side w).card ≤ degree w := by
  let S := touched fit side w
  have hx (i : S) : ∃ t ∈ strip fit side {i.val}, w t = true :=
    (Finset.mem_filter.mp i.property).2
  choose f hf hw using hx
  have he : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    exact unique_strip fit side _ _ _ (hf i) (hij.symm ▸ hf j)
  have hs : Finset.univ.map (Function.Embedding.mk f he) ⊆
      Finset.univ.filter (fun t ↦ w t = true) := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw i⟩
  simpa [degree,S] using Finset.card_le_card hs

variable (D : ∀ k, ViewObserver k)

theorem circular_of_degree
    (hc : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (trial D) k)))
    (h : ∀ᶠ k in Filter.atTop, ∀ w : Bits (dimension k) × Bits (dimension k),
      Nat.sqrt (scale k) ≤ degree w.1 → Nat.sqrt (scale k) ≤ degree w.2 →
      amplitude (native k) (publicSamples k) (fresh k) (D k) w = 0) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  apply (circular_iff_walsh D hc).mpr
  refine negligible_of_eventuallyLE ?_ hc
  filter_upwards [h] with k hk
  have hz : tailSum (fits_cells k) (native k) (publicSamples k) (fresh k) (D k)
      (Nat.sqrt (scale k)) = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp hw).2
    rw [hk w (hl.trans (degree_bound _ _ _)) (hr.trans (degree_bound _ _ _)),zero_mul,zero_mul]
  rw [hz,abs_zero,ENNReal.ofReal_zero]
  exact bot_le

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid
