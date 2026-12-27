import FormalProof4FHE.LWE.GSWOneCircularAdaptiveCellsMoment

/-! # Cutting rectangular fibers into smaller products -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BoxReports
open Prediction NativeMoment

/-! ## Splitting a nontrivial finite set into pairs and triples -/

section
variable {α : Type}

def SmallParts (S : Finset α) (B : α → Finset α) :=
  ∀ x ∈ S, x ∈ B x ∧ B x ⊆ S ∧ 2 ≤ (B x).card ∧ (B x).card ≤ 3 ∧
    ∀ y ∈ B x, B y = B x

theorem split_set (S : Finset α) (h : 2 ≤ S.card) : ∃ B, SmallParts S B := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ht : S.card ≤ 3
    · exact ⟨fun _ ↦ S,fun x hx ↦ ⟨hx,le_rfl,h,ht,fun _ _ ↦ rfl⟩⟩
    obtain ⟨P,hp,hc⟩ := Finset.exists_subset_card_eq h
    have hn : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨B,hb⟩ := ih _ (Finset.sdiff_ssubset hp hn)
      (by rw [Finset.card_sdiff_of_subset hp]; omega)
    refine ⟨fun x ↦ if x ∈ P then P else B x,?_⟩
    intro x hx
    dsimp only
    by_cases hxp : x ∈ P
    · rw [ite_eq_left hxp]
      exact ⟨hxp,hp,hc.ge,by omega,fun _ hy ↦ ite_eq_left hy⟩
    obtain ⟨hm,hs,hl,hu,he⟩ := hb x (Finset.mem_sdiff.mpr ⟨hx,hxp⟩)
    rw [ite_eq_right hxp]
    refine ⟨hm,hs.trans Finset.sdiff_subset,hl,hu,fun y hy ↦ ?_⟩
    rw [ite_eq_right (Finset.mem_sdiff.mp (hs hy)).2,he y hy]

noncomputable def bucket (S : Finset α) (x : α) : Finset α :=
  if h : 2 ≤ S.card then (split_set S h).choose x else {x}

theorem bucket_spec (S : Finset α) (h : 2 ≤ S.card) :
    SmallParts S (bucket S) := by
  have he : bucket S = (split_set S h).choose := by
    funext x
    exact dite_eq_left h
  rw [he]
  exact (split_set S h).choose_spec

theorem encode_bucket {S : Finset α} {x : α} (hx : x ∈ S) (h : 2 ≤ S.card) :
    ∃ a b, bucket S x = {x,a,b} := by
  obtain ⟨hm,_,hl,hu,_⟩ := bucket_spec S h x hx
  have he := Finset.card_erase_of_mem hm
  rcases (show ((bucket S x).erase x).card = 1 ∨
      ((bucket S x).erase x).card = 2 by omega) with h₁|h₂
  · obtain ⟨y,hy⟩ := Finset.card_eq_one.mp h₁
    exact ⟨y,y,by rw [← Finset.insert_erase hm,hy,Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]⟩
  obtain ⟨y,z,_,hy⟩ := Finset.card_eq_two.mp h₂
  exact ⟨y,z,by rw [← Finset.insert_erase hm,hy]⟩

end

/-! ## Subsets of a product of small alphabets -/

section

variable {n u w : ℕ}
local notation "X" => Bits n
local notation "Words" => Fin n → Fin (2^w)
local notation "Code" => Bits n ↪ (Fin n → Fin (2^w))
local notation "Grid" => Fin n → Finset (Fin (2^w))

noncomputable def space (E : Code) (B : Grid) : Finset X :=
  Finset.univ.filter fun x ↦ ∀ i, E x i ∈ B i

theorem space_iff (E : Code) (B : Grid) (x : X) :
    x ∈ space E B ↔ ∀ i, E x i ∈ B i := by simp [space]

def Full (E : Code) (B : Grid) :=
  ∀ z : Words, (∀ i, z i ∈ B i) → ∃ x, E x = z

theorem volume {E : Code} {B : Grid} (h : Full E B) :
    (space E B).card = ∏ i, (B i).card := by
  have he : (space E B).image E = Fintype.piFinset B := by
    ext z
    rw [Finset.mem_image,Fintype.mem_piFinset]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (space_iff _ _ _).mp hx
    intro hz
    obtain ⟨x,rfl⟩ := h z hz
    exact ⟨x,(space_iff _ _ _).mpr hz,rfl⟩
  rw [← Finset.card_image_of_injective _ E.injective,he,Fintype.card_piFinset]

noncomputable def active (B : Grid) := Finset.univ.filter fun i ↦ 2 ≤ (B i).card

theorem fewer {E : Code} {B : Grid} (h : Full E B) (hs : (active B).card < u) :
    (space E B).card ≤ 2^(w*u) := by
  rw [volume h]
  calc
    _ ≤ ∏ i, (if i ∈ active B then 2^w else 1 : ℕ) := by
      refine Finset.prod_le_prod fun i _ ↦ ?_
      split
      · simpa only [Fintype.card_fin] using Finset.card_le_univ (B i)
      have hi : ¬2 ≤ (B i).card := fun ht ↦ ‹i ∉ active B› (Finset.mem_filter.mpr ⟨Finset.mem_univ i,ht⟩)
      omega
    _ ≤ _ := by
      rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const,
        ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs.le)

theorem choose_free (B : Grid) (ha : u ≤ (active B).card) :
    ∃ S : Free n u, S.val ⊆ active B := by
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq ha
  exact ⟨⟨s,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩⟩,hs⟩

noncomputable def thin (B : Grid) (S : Free n u) (z : Words) : Grid :=
  fun i ↦ if i ∈ S.val then bucket (B i) (z i) else {z i}

theorem thin_inside {E : Code} {B : Grid} {S : Free n u} {x : X}
    (hs : S.val ⊆ active B) (hx : x ∈ space E B) :
    ∀ i, E x i ∈ thin B S (E x) i ∧ thin B S (E x) i ⊆ B i := by
  intro i
  have hi := (space_iff _ _ _).mp hx i
  unfold thin
  split
  · have h := bucket_spec _ (Finset.mem_filter.mp (hs ‹_›)).2 _ hi
    exact ⟨h.1,h.2.1⟩
  exact ⟨Finset.mem_singleton_self _,Finset.singleton_subset_iff.mpr hi⟩

theorem thin_volume {E : Code} {B : Grid} {S : Free n u} {x : X}
    (h : Full E B) (hs : S.val ⊆ active B) (hx : x ∈ space E B) :
    2^u ≤ (space E (thin B S (E x))).card := by
  have hf : Full E (thin B S (E x)) :=
    fun z hz ↦ h z (fun i ↦ (thin_inside hs hx i).2 (hz i))
  rw [volume hf]
  calc
    2^u = ∏ i : Fin n, (if i ∈ S.val then 2 else 1 : ℕ) := by
      rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const,
        size_free]
    _ ≤ _ := by
      refine Finset.prod_le_prod fun i _ ↦ ?_
      unfold thin
      by_cases hi : i ∈ S.val
      · rw [ite_eq_left hi,ite_eq_left hi]
        exact (bucket_spec _ (Finset.mem_filter.mp (hs hi)).2 _
          ((space_iff _ _ _).mp hx i)).2.2.1
      simp [hi]

theorem thin_replay {E : Code} {B : Grid} {S : Free n u} {x y : X}
    (hs : S.val ⊆ active B) (hx : x ∈ space E B)
    (hy : y ∈ space E (thin B S (E x))) :
    y ∈ space E B ∧ thin B S (E y) = thin B S (E x) := by
  have hm := (space_iff _ _ _).mp hy
  refine ⟨(space_iff _ _ _).mpr (fun i ↦ (thin_inside hs hx i).2 (hm i)),?_⟩
  funext i
  have hd := hm i
  unfold thin at hd ⊢
  by_cases hi : i ∈ S.val
  · rw [ite_eq_left hi] at hd
    rw [ite_eq_left hi,ite_eq_left hi]
    exact (bucket_spec _ (Finset.mem_filter.mp (hs hi)).2 _
      ((space_iff _ _ _).mp hx i)).2.2.2.2 _ hd
  rw [ite_eq_right hi,Finset.mem_singleton] at hd
  simp [hi,hd]

end

end FormalProof4FHE.LWE.GSWOneCircular.BoxReports
