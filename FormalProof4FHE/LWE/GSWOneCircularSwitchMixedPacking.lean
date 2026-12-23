import FormalProof4FHE.LWE.GSWOneCircularSwitchMixedOrder

/-! # Disjoint quadratic column groups away from the tested coordinates -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing
open Restriction Prediction Interaction Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters

variable {n d l : ℕ}

/-- Allocate disjoint hidden blocks avoiding a prescribed set of coordinates. -/
theorem allocate (S : Groups n) (h : l*d + S.card ≤ n) :
    ∃ E : Fin l → Fin d ⊕ Fin (n-d) ≃ Fin n,
      (∀ a j, E a (.inl j) ∉ S) ∧ ∀ a b, a ≠ b → apart (E a) (E b) := by
  obtain ⟨f⟩ : Nonempty ((Fin l × Fin d) ↪ ↥(Sᶜ : Groups n)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Finset.card_compl,
      Fintype.card_fin]
    omega
  let u (a : Fin l) : Fin d ↪ Fin n :=
    ⟨fun i ↦ (f (a,i)).val,fun _ _ hij ↦ (Prod.mk.inj (f.injective (Subtype.ext hij))).2⟩
  let B := fun a ↦ Finset.univ.map (u a)
  have hc (a) : d ≤ (B a).card := by simp [B]
  let E := fun a ↦ Interaction.layout (hc a)
  have hin (a j) : E a (.inl j) ∈ B a :=
    inside_sub (hc a) (((Interaction.inside (hc a)).orderIsoOfFin (inside_card (hc a))) j).property
  refine ⟨E,?_,?_⟩
  · intro a j
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp (hin a j)
    rw [← hi]
    exact Finset.mem_compl.mp (f (a,i)).property
  intro a b hab i j hij
  obtain ⟨v,_,hv⟩ := Finset.mem_map.mp (hin a i)
  obtain ⟨w,_,hw⟩ := Finset.mem_map.mp (hin b j)
  exact hab (Prod.mk.inj (f.injective (show f (a,v) = f (b,w) from
    Subtype.ext (hv.trans (hij.trans hw.symm))))).1

variable {k : ℕ} {r : ℕ → ℕ}

open scoped Classical in
noncomputable def active (e : LayoutAt r k) : Columns k :=
  Finset.univ.filter fun c ↦ ¬ ordinary (native k) (publicSamples k) e c

theorem cover (e : LayoutAt r k) : qualifies r k (active e) := by
  refine ⟨e,fun c hc ↦ ?_⟩
  simpa [active] using hc

theorem separate (e f : LayoutAt r k) (h : apart e f) :
    Disjoint (active e) (active f) := by
  classical
  refine Finset.disjoint_left.mpr fun c he hf ↦ ?_
  have hn := (Finset.mem_filter.mp hf).2
  obtain ⟨s,hs⟩ := not_forall.mp hn
  exact (Finset.mem_filter.mp he).2 (Separate.outside _ _ e f h c s hs)

structure Blocks (r : ℕ → ℕ) (k t : ℕ) (S : Groups (dimension k)) where
  layout : Fin (t^2) → LayoutAt r k
  avoids : ∀ a j, layout a (.inl j) ∉ S
  separated : ∀ a b, a ≠ b → apart (layout a) (layout b)

theorem available (S : Groups (dimension k)) (hs : S.card < cubic k)
    (i : Fin (dimension k)) : Nonempty (Blocks cubic k (k+1) (insert i S)) := by
  have hn : dimension k = 2 * (k+1)^5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension,scale]
  have hsmall : (insert i S).card ≤ cubic k := (Finset.card_insert_le _ _).trans hs
  have hh : (k+1)^2 * cubic k + (insert i S).card ≤ dimension k := by
    unfold cubic at *
    rw [← pow_add]
    have hp : (k+1)^3 ≤ (k+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
    change (k+1)^5 + (insert i S).card ≤ dimension k
    omega
  obtain ⟨E,ha,hb⟩ := allocate (insert i S) hh
  exact ⟨⟨E,ha,hb⟩⟩

variable {t : ℕ} {S : Groups (dimension k)} (B : Blocks r k t S)

noncomputable def plan (B : Blocks r k t S) : Scheme r k t :=
  Scheme.blocks (fun a ↦ active (B.layout a)) (fun _ ↦ cover _) le_rfl

theorem disjoint (a b : Fin (plan B).count) (h : a ≠ b) :
    Disjoint ((plan B).sets a) ((plan B).sets b) :=
  separate _ _ (B.separated a b h)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing
