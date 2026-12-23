import FormalProof4FHE.LWE.GSWOneCircularSwitchMixedErase

/-! # High-order column interactions in every remaining mixed change -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase
open Restriction Prediction Interaction Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters

variable {r : ℕ → ℕ} {P : Polynomial ℕ} (A : ∀ k, ViewObserver k)

/-- Any threshold number of erasures must cover a hidden block. The block
may depend on which groups were erased. -/
structure Scheme (r : ℕ → ℕ) (k t : ℕ) where
  count : ℕ
  threshold : ℕ
  sets : Fin count → Columns k
  room : threshold * t^2 ≤ count
  full : ∀ J : Groups count, threshold ≤ J.card → qualifies r k (J.biUnion sets)

variable {k t : ℕ}

/-- A list of arbitrary column sets, each covering its own block. -/
def Scheme.blocks {l : ℕ} (U : Fin l → Columns k) (hu : ∀ j, qualifies r k (U j))
    (ht : t^2 ≤ l) : Scheme r k t where
  count := l
  threshold := 1
  sets := U
  room := by simpa using ht
  full J hj := by
    obtain ⟨j,hj'⟩ := Finset.card_pos.mp hj
    obtain ⟨e,he⟩ := hu j
    exact ⟨e,fun c hc ↦ he c fun h ↦ hc (Finset.mem_biUnion.mpr ⟨j,hj',h⟩)⟩

/-- The individual groups need not cover a block. Every column in a
fixed cover must occur in all but strictly fewer than h groups. -/
def Scheme.redundant {l h : ℕ} (U : Fin l → Columns k) (B : Columns k)
    (hb : qualifies r k B)
    (hu : ∀ c ∈ B, (Finset.univ.filter (fun j ↦ c ∉ U j)).card < h)
    (ht : h*t^2 ≤ l) : Scheme r k t where
  count := l
  threshold := h
  sets := U
  room := ht
  full J hj := by
    obtain ⟨e,he⟩ := hb
    refine ⟨e,fun c hc ↦ he c fun hcb ↦ ?_⟩
    have hs : J ⊆ Finset.univ.filter (fun j ↦ c ∉ U j) := by
      intro j hj'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h' ↦
        hc (Finset.mem_biUnion.mpr ⟨j,hj',h'⟩)⟩
    exact (hu c hcb).not_ge (hj.trans (Finset.card_le_card hs))

noncomputable def effect (L : Scheme r k t) (S : Groups (dimension k))
    (i : Fin (dimension k)) (J : Groups L.count) :=
  change (withoutBlock (native k) (publicSamples k) (fresh k) (A k)
    (J.biUnion L.sets)) S i

noncomputable def tail (L : Scheme r k t) (S : Groups (dimension k))
    (i : Fin (dimension k)) := upperPart L.threshold t (effect A L S i)

theorem empty (L : Scheme r k t) (S : Groups (dimension k)) (i : Fin (dimension k)) :
    effect A L S i ∅ = change (accept A k) S i := by
  have he : withoutBlock (native k) (publicSamples k) (fresh k) (A k) ∅ = joint A k := by
    funext u v
    have hz : erase (native k) (publicSamples k) v ∅ = 0 := by
      funext j; simp [erase]
    simp only [withoutBlock,offset,hz,zero_sub,joint,gap,fresh]
  simp [effect,he,raw]

theorem all_orders (hl : Hard r) (hd : Small A P) (T : Polynomial ℕ) :
    ∃ b : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (b k)) ∧
      ∀ k (L : Scheme r k (T.eval k)) S i,
        |change (accept A k) S i - tail A L S i| ≤ 4 * b k := by
  obtain ⟨b,hb,h⟩ := uniform A hl hd
  refine ⟨fun k ↦ 2 * ((T.eval k : ℕ) : ℝ) * b k,?_,?_⟩
  · refine negligible_of_le ?_ (negligible_polynomial_mul hb (2 * T))
    intro k
    rw [Polynomial.eval_mul,Polynomial.eval_ofNat,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_mul,Nat.cast_ofNat]
  intro k L S i
  have he (J : Groups L.count) (hj : L.threshold ≤ J.card) :
      (𝔼 _ : Unit, |effect A L S i J|) ≤ 4*b k := by
    simpa only [restored,sub_sub_cancel,effect,Fintype.expect_const] using
      h k _ (L.full J hj) S i
  have hu := upper_l1 (fun _ : Unit ↦ effect A L S i) L.room _ he
  simp only [Fintype.expect_const,empty] at hu
  exact hu.trans_eq (by ring)

theorem secure_of_tail (hl : Hard r) (hd : Small A P) (hr : ∀ k, r k ≤ dimension k)
    (T : Polynomial ℕ) {a : ℕ → ℝ} (ha : negligible (fun k ↦ ENNReal.ofReal (a k)))
    (hc : ∀ᶠ k in Filter.atTop, ∀ S : Groups (dimension k), S.card < r k →
      (∃ i ∉ S, ∃ L : Scheme r k (T.eval k), tail A L S i ≤ 4 * a k) ∧
      (∃ j ∉ S, ∃ L : Scheme r k (T.eval k), -(4 * a k) ≤ tail A L S j)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k))) := by
  obtain ⟨b,hb,h⟩ := all_orders A hl hd T
  refine Mixed.secure A hl hd hr (negligible_ofReal_add ha hb) ?_
  filter_upwards [hc] with k hk
  intro S hs
  obtain ⟨⟨i,hi,U,hi'⟩,⟨j,hj,V,hj'⟩⟩ := hk S hs
  refine ⟨⟨i,hi,?_⟩,⟨j,hj,?_⟩⟩
  · linarith [(abs_le.mp (h k U S i)).2]
  linarith [(abs_le.mp (h k V S j)).1]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase
