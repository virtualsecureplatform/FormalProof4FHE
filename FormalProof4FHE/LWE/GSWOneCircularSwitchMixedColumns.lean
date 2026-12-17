import FormalProof4FHE.LWE.GSWOneCircularSwitchMixedPacking
import FormalProof4FHE.LWE.GSWOneCircularSidesOrders

/-! # Surviving coefficients indexed by individual retained GSW columns -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing
open Restriction Prediction Interaction Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters


variable {l m t h : ℕ} (U : Fin l → Groups m)

def hits (C : Groups m) : Groups l :=
  Finset.univ.filter fun a ↦ ¬ Disjoint C (U a)

theorem distinct (hd : ∀ a b, a ≠ b → Disjoint (U a) (U b)) (C : Groups m) :
    (hits U C).card ≤ C.card := by
  have hw (a : Fin l) (ha : a ∈ hits U C) : ∃ c ∈ C, c ∈ U a :=
    Finset.not_disjoint_iff.mp (Finset.mem_filter.mp ha).2
  choose f hf hg using hw
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn (fun a : ↥(hits U C) ↦ f a.val a.property)
    (fun a _ ↦ hf _ _) ?_
  intro a _ b _ he
  apply Subtype.ext
  by_contra hn
  have h1 := hg a.val a.property
  have h2 := hg b.val b.property
  dsimp only at he
  rw [he] at h1
  exact Finset.disjoint_left.mp (hd _ _ hn) h1 h2

theorem avoid (C : Groups m) (J : Groups l) :
    monomialAt C (J.biUnion U)ᶜ = Sides.avoid (hits U C) J := by
  have he : C ⊆ (J.biUnion U)ᶜ ↔ hits U C ⊆ Jᶜ := by
    constructor
    · intro h a ha
      obtain ⟨c,hc,hca⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp ha).2
      exact Finset.mem_compl.mpr fun hj ↦
        Finset.mem_compl.mp (h hc) (Finset.mem_biUnion.mpr ⟨a,hj,hca⟩)
    intro h c hc
    apply Finset.mem_compl.mpr
    intro hj
    obtain ⟨a,ha,hca⟩ := Finset.mem_biUnion.mp hj
    exact Finset.mem_compl.mp (h (Finset.mem_filter.mpr
      ⟨Finset.mem_univ a,Finset.not_disjoint_iff.mpr ⟨c,hc,hca⟩⟩)) ha
  simp only [Sides.avoid,monomialAt,he]

noncomputable def surviving (h t : ℕ) (F : Groups m → ℝ) :=
  (-1:ℝ)^t * ∑ C ∈ Finset.univ.filter (fun C : Groups m ↦ t ≤ (hits U C).card),
    Interaction.coeff F C * Sides.multiplier h t (hits U C)

theorem expansion (F : Groups m → ℝ) (hr : h*t^2 ≤ l) :
    upperPart h t (fun J ↦ F (J.biUnion U)ᶜ) = surviving U h t F := by
  have he (J : Groups l) : F (J.biUnion U)ᶜ =
      ∑ C, Interaction.coeff F C * Sides.avoid (hits U C) J := by
    rw [Interaction.expand F]
    simp_rw [avoid]
  have hm (j : ℕ) : Interaction.mean (fun J ↦ F (J.biUnion U)ᶜ) j =
      ∑ C, Interaction.coeff F C * Interaction.mean (Sides.avoid (hits U C)) j := by
    simp_rw [he]
    exact Sides.mean_weighted _ (fun C ↦ Sides.avoid (hits U C)) j
  rw [upperPart,← Interaction.cancel _ t h hr,surviving]
  congr 1
  change Sides.line t (fun i ↦ Interaction.mean (fun J ↦ F (J.biUnion U)ᶜ)
    (Extrapolate.node h t i)) = _
  simp_rw [hm]
  rw [Sides.line_weighted t (Interaction.coeff F)
    (fun C i ↦ Interaction.mean (Sides.avoid (hits U C)) (Extrapolate.node h t i))]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro C hc hn
  have hh : (hits U C).card < t := lt_of_not_ge fun hh ↦ hn (Finset.mem_filter.mpr ⟨hc,hh⟩)
  rw [Sides.multiplier_zero h t hr _ hh,mul_zero]

variable {r : ℕ → ℕ} {P : Polynomial ℕ} {k : ℕ} (A : ∀ k, ViewObserver k)

/-- Retain the signal exactly on C. All other columns remain ordinary LWE. -/
noncomputable def retained (k : ℕ) (C : Columns k) :=
  𝔼 u, withoutBlock (native k) (publicSamples k) (fresh k) (A k) Cᶜ u u

theorem full (k : ℕ) :
    advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k) =
      |retained A k Finset.univ| := by
  have hz (v : Bits (dimension k)) : erase (native k) (publicSamples k) v ∅ = 0 := by
    funext j; simp [erase]
  rw [genuine_gap]
  simp [retained,withoutBlock,offset,hz]

theorem estimate {ε : ℝ}
    (hc : ∀ e : LayoutAt r k,
      Controlled (native k) (publicSamples k) e (fresh k) (A k) ε)
    (L : Scheme r k t) :
    |retained A k Finset.univ - surviving L.sets L.threshold t (retained A k)| ≤
      (2*t:ℝ)*ε := by
  let G := fun J : Groups L.count ↦ retained A k (J.biUnion L.sets)ᶜ
  have hh (J : Groups L.count) (hj : L.threshold ≤ J.card) :
      (𝔼 _ : Unit, |G J|) ≤ ε := by
    obtain ⟨e,he⟩ := L.full J hj
    have hx (u : Bits (dimension k)) : Parity.combine u Parity.emptyBits = u := by
      funext i; simp [Parity.combine,Parity.emptyBits]
    simp only [G,retained,compl_compl,Fintype.expect_const]
    refine (Finset.abs_expect_le _ _).trans ?_
    simpa only [hx] using arbitrary _ _ e _ _ (hc e) _ he Parity.emptyBits
  have hu := upper_l1 (fun _ : Unit ↦ G) L.room _ hh
  have hz : G ∅ = retained A k Finset.univ := by simp [G]
  rw [← expansion L.sets _ L.room]
  simpa only [Fintype.expect_const,hz] using hu

theorem universal (hl : Hard r) (hd : Small A P) (T : Polynomial ℕ) :
    ∃ b : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (b k)) ∧
      ∀ k (L : Scheme r k (T.eval k)),
        |retained A k Finset.univ -
          surviving L.sets L.threshold (T.eval k) (retained A k)| ≤ b k := by
  obtain ⟨b,hb,h⟩ := uniform_menu P 1 hl
  refine ⟨fun k ↦ 2 * ((T.eval k : ℕ) : ℝ) * b k,?_,?_⟩
  · refine negligible_of_le ?_ (negligible_polynomial_mul hb (2 * T))
    intro k
    rw [Polynomial.eval_mul,Polynomial.eval_ofNat,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_mul,Nat.cast_ofNat]
  intro k L
  refine estimate A ?_ L
  intro e a u
  exact h k _ (hd k) e (fun _ ↦ a) (fun _ ↦ u) (fun _ ↦ ⟨0,by simp⟩)

variable {S : Groups (dimension k)}

theorem many (B : Blocks r k t S) (C : Columns k)
    (hc : t ≤ (hits (plan B).sets C).card) : t ≤ C.card :=
  hc.trans (distinct _ (disjoint B) C)

theorem choice (k : ℕ) : Nonempty (Blocks cubic k (k+1) ∅) := by
  have hn : dimension k = 2 * (k+1)^5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension,scale]
  have hh : (k+1)^2 * cubic k + (∅ : Groups (dimension k)).card ≤ dimension k := by
    rw [cubic,← pow_add,Finset.card_empty,Nat.add_zero,hn,show 2+3=5 by decide]
    omega
  obtain ⟨E,ha,hb⟩ := allocate ∅ hh
  exact ⟨⟨E,ha,hb⟩⟩

noncomputable def residual (B : Blocks cubic k (k+1) S) :=
  |surviving (plan B).sets 1 (k+1) (retained A k)|

theorem circular_iff (hl : Hard cubic) (hd : Small A P)
    (B : ∀ k, Blocks cubic k (k+1) ∅) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (residual A (B k))) := by
  obtain ⟨b,hb,h⟩ := universal A hl hd (Polynomial.X + 1)
  have he (k : ℕ) :
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k) -
        residual A (B k)| ≤ b k := by
    rw [full,residual]
    have hk := h k
    rw [show Polynomial.eval k (Polynomial.X + 1 : Polynomial ℕ) = k+1 by simp] at hk
    exact (abs_abs_sub_abs_le _ _).trans (hk (plan (B k)))
  constructor <;> intro hh <;> refine negligible_of_le ?_ (negligible_ofReal_add hh hb) <;>
    intro k <;> apply ENNReal.ofReal_le_ofReal <;>
    linarith [(abs_le.mp (he k)).1,(abs_le.mp (he k)).2]

noncomputable def retainedChange (k : ℕ) (S : Groups (dimension k)) (i : Fin (dimension k))
    (C : Columns k) :=
  change (withoutBlock (native k) (publicSamples k) (fresh k) (A k) Cᶜ) S i

theorem mixed (B : Blocks r k t S) (R : Groups (dimension k)) (i : Fin (dimension k)) :
    tail A (plan B) R i =
      surviving (plan B).sets 1 t (retainedChange A k R i) := by
  have hh : 1*t^2 ≤ (plan B).count := (plan B).room
  rw [← expansion (plan B).sets _ hh]
  simp only [tail,retainedChange,compl_compl]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing
