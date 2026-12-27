import FormalProof4FHE.LWE.GSWOneCircularMarkedCellsSecurity

/-! # Extracting and counting simultaneous changes in a fixed graph -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.MarkMatching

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
open FreshSphere (order)
open SparseClique (few)
open TableShift (deviation amplify)

open MarkedCells (capacity picked covers hit Pairs Good err Stars)
open BlockChoice (Draw secret)

/-! ## Uncovered changes give many disjoint selected pairs -/

section

variable {d : ℕ}

def endpoints (c : Triangle.Index d) : Finset (Fin d) := {(Half.pair c).1,(Half.pair c).2}

def vertices (G : Pairs d) := G.biUnion endpoints

theorem splitting (c : Triangle.Index d) (G : Pairs d) (h : ¬ hit (vertices G) c) :
    c ∉ G ∧ (vertices (insert c G)).card = (vertices G).card + 2 := by
  have ha : (Half.pair c).1 ∉ vertices G := fun ha ↦ h (.inl ha)
  have hb : (Half.pair c).2 ∉ vertices G := fun hb ↦ h (.inr hb)
  have hn : (Half.pair c).1 ≠ (Half.pair c).2 := ne_of_lt (ChoiceTable.pair_lt c)
  constructor
  · exact fun hc ↦ ha (Finset.mem_biUnion.mpr ⟨c,hc,by simp [endpoints]⟩)
  have he : vertices (insert c G) =
      insert (Half.pair c).1 (insert (Half.pair c).2 (vertices G)) := by
    simp [vertices,Finset.biUnion_insert,endpoints]
  rw [he,Finset.card_insert_of_notMem (by simp [ha,hn]),Finset.card_insert_of_notMem hb]

theorem picked_insert (s : Bits d) (c : Triangle.Index d) (G : Pairs d)
    (h : picked s (vertices G)) (ha : s (Half.pair c).1 = true) (hb : s (Half.pair c).2 = true) :
    picked s (vertices (insert c G)) := by
  intro i hi
  rw [vertices,Finset.biUnion_insert] at hi
  rcases Finset.mem_union.mp hi with hi|hi
  · simp only [endpoints,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact ha
    exact hb
  exact h i hi

theorem greedy (s : Bits d) (G : Pairs d) (m : ℕ)
    (h : ∀ V : Finset (Fin d), V.card < 2*m → picked s V → ¬ covers s V G) :
    ∃ E ∈ G.powersetCard m, (vertices E).card = 2*m ∧ picked s (vertices E) := by
  induction m with
  | zero => exact ⟨∅,by simp,by simp [vertices],by simp [picked,vertices]⟩
  | succ m ih =>
    obtain ⟨E,hE,hc,hp⟩ := ih (fun V hv ↦ h V (by omega))
    obtain ⟨hs,hm⟩ := Finset.mem_powersetCard.mp hE
    have hh := h (vertices E) (by omega) hp
    unfold covers at hh
    push Not at hh
    obtain ⟨c,hc',h1,h2,hn⟩ := hh
    obtain ⟨hu,hk⟩ := splitting c E hn
    exact ⟨insert c E,Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hc' hs,by rw [Finset.card_insert_of_notMem hu,hm]⟩,
      by omega,picked_insert _ _ _ hp h1 h2⟩

end

/-! ## Counting simultaneous marks without independence assumptions on edges -/

section

variable {r d b : ℕ} [NeZero b] (e : Fin r × Fin b ↪ Fin d)

noncomputable def choices (V : Finset (Fin d)) :=
  Finset.univ.filter fun x : Draw r b ↦ picked (secret e x) V

omit [NeZero b] in
theorem choices_bound (V : Finset (Fin d)) :
    (choices e V).card * b^V.card ≤ Fintype.card (Draw r b) := by
  by_cases h : (choices e V).Nonempty
  · obtain ⟨x,hx⟩ := h
    let T := Finset.univ.filter fun i ↦ e (i,x i) ∈ V
    have he : T.image (fun i ↦ e (i,x i)) = V := by
      ext j
      rw [Finset.mem_image]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact (Finset.mem_filter.mp hi).2
      intro hj
      have hu := (Finset.mem_filter.mp hx).2 j hj
      simp only [secret,SparseFlip.indicator,decide_eq_true_eq,BlockChoice.support,
        Finset.mem_image] at hu
      obtain ⟨i,_,rfl⟩ := hu
      exact ⟨i,by simp [T,hj],rfl⟩
    have hc : V.card = T.card := by
      rw [← he,Finset.card_image_of_injective]
      exact fun i j hh ↦ congrArg Prod.fst (e.injective hh)
    have ha (y : ↥(choices e V)) (i : Fin r) (hi : i ∈ T) : y.val i = x i := by
      have hs := (Finset.mem_filter.mp y.property).2 _ (Finset.mem_filter.mp hi).2
      rwa [BlockChoice.inside,decide_eq_true_eq] at hs
    let f := fun (y : ↥(choices e V)) (i : ↥(Tᶜ)) ↦ y.val i.val
    have hf : Function.Injective f := by
      intro y z hh
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ T
      · rw [ha _ i hi,ha _ i hi]
      exact congrFun hh ⟨i,Finset.mem_compl.mpr hi⟩
    have hv := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hv
    rw [hc,BlockChoice.volume]
    exact (Nat.mul_le_mul_right _ hv).trans_eq (by
      rw [← pow_add,Finset.card_compl,Fintype.card_fin,Nat.sub_add_cancel
        (by simpa only [Fintype.card_fin] using Finset.card_le_univ T)])
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,zero_mul]
  exact Nat.zero_le _

def difficult (G : Pairs d) (t : ℕ) (x : Draw r b) :=
  ∀ V : Finset (Fin d), V.card < 2*t → picked (secret e x) V → ¬ covers (secret e x) V G

omit [NeZero b] in
theorem count (G : Pairs d) (t : ℕ) :
    (Finset.univ.filter (difficult e G t)).card * b^(2*t) ≤
      G.card.choose t * Fintype.card (Draw r b) := by
  let M := (G.powersetCard t).filter fun E ↦ (vertices E).card = 2*t
  have hm : M.card ≤ G.card.choose t :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_powersetCard _ _)
  have hs : Finset.univ.filter (difficult e G t) ⊆ M.biUnion (fun E ↦ choices e (vertices E)) := by
    intro x hx
    obtain ⟨E,he,hc,hp⟩ := greedy _ _ _ (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨E,Finset.mem_filter.mpr ⟨he,hc⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  refine (Nat.mul_le_mul_right _ ((Finset.card_le_card hs).trans Finset.card_biUnion_le)).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (g := fun _ ↦ Fintype.card (Draw r b)) ?_).trans ?_
  · intro E hE
    rw [← (Finset.mem_filter.mp hE).2]
    exact choices_bound e _
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hm

end

end FormalProof4FHE.LWE.GSWOneCircular.MarkMatching
