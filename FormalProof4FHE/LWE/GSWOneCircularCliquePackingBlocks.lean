import FormalProof4FHE.LWE.GSWOneCircularStoredReflectionSecurity

/-! # Uniform families with no repeated pair -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CliquePacking
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open PairPacking (Packing)

/-! ## Many choices for one block conditioned on all other blocks -/

section
variable {n t b : ℕ} {J : Type}
local notation "Pt" => Fin n
local notation "Block" => Finset (Fin n)
local notation "Family" => J → Finset (Fin n)
local notation "Edge" => Triangle.Index n

def edges (A : Block) : Finset Edge :=
  Finset.univ.filter fun u ↦ (Half.pair u).1 ∈ A ∧ (Half.pair u).2 ∈ A

theorem edges_card (A : Block) : (edges A).card ≤ A.card ^ 2 := by
  rw [sq,← Finset.card_product]
  refine Finset.card_le_card_of_injOn Half.pair
    (fun u hu ↦ Finset.mem_product.mpr (Finset.mem_filter.mp hu).2) ?_
  intro u _ v _ he
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers u
  obtain ⟨a,c,g,rfl⟩ := Triangle.covers v
  rw [Half.pair_rank,Half.pair_rank] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rfl

def On (t : ℕ) (S : Finset J) (H : Family) :=
  (∀ i ∈ S, (H i).card = t) ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ x y : Pt, x ≠ y →
      x ∈ H i → y ∈ H i → x ∈ H j → y ∈ H j → i = j

def space (n t u : ℕ) := 8*t*(2*(u*t^2)+n) ≤ n*n

def banned (S : Finset J) (H : Family) := S.biUnion (fun i ↦ edges (H i))

theorem sparse {S : Finset J} {H : Family} (h : On t S H) (hs : space n t S.card) :
    FreeSet.Sparse (banned S H) t := by
  have he : (banned S H).card ≤ S.card * t^2 := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ S, t^2 := Finset.sum_le_sum fun i hi ↦
        (edges_card (H i)).trans (by rw [h.1 i hi])
      _ = _ := by rw [Finset.sum_const,smul_eq_mul]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _)) hs

theorem free {S : Finset J} {H : Family} {A : Block}
    (ha : A ∈ FreeSet.sets (banned S H) t t)
    (j : J) (hj : j ∈ S) (x y : Pt) (hne : x ≠ y)
    (hx : x ∈ A) (hy : y ∈ A) (hu : x ∈ H j) (hv : y ∈ H j) : False := by
  have hh (p q : Pt) (he : p < q) (hp : p ∈ H j) (hq : q ∈ H j) :
      p ∈ A → q ∉ A := by
    have hm : Triangle.rank p q he ∈ banned S H := by
      apply Finset.mem_biUnion.mpr
      exact ⟨j,hj,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by rw [Half.pair_rank]; exact ⟨hp,hq⟩⟩⟩
    simpa only [Half.pair_rank] using (FreeSet.mem_sets _ |>.mp ha).2.2 _ hm
  rcases lt_or_gt_of_ne hne with h|h
  · exact hh x y h hu hv hx hy
  exact hh y x h hv hu hy hx

variable [DecidableEq J]

theorem extend {S : Finset J} {H : Family} (h : On t S H) {i : J} (hi : i ∉ S)
    {A : Block} (ha : A ∈ FreeSet.sets (banned S H) t t) :
    On t (insert i S) (Function.update H i A) := by
  have hu (j : J) (hj : j ∈ S) : Function.update H i A j = H j :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  constructor
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [Function.update_self]
      exact ((FreeSet.mem_sets _).mp ha).2.1
    rw [hu j hj,h.1 j hj]
  intro j hj l hl x y hne
  rcases Finset.mem_insert.mp hj with h₁|hj <;> rcases Finset.mem_insert.mp hl with h₂|hl
  · exact fun _ _ _ _ ↦ h₁.trans h₂.symm
  · rw [h₁,Function.update_self,hu l hl]
    exact fun hx hy hu hv ↦ (free ha l hl x y hne hx hy hu hv).elim
  · rw [h₂,Function.update_self,hu j hj]
    exact fun hu hv hx hy ↦ (free ha j hj x y hne hx hy hu hv).elim
  rw [hu j hj,hu l hl]
  exact h.2 j hj l hl x y hne

variable [Fintype J]

omit [DecidableEq J] in
theorem restrict {S : Finset J} (hs : space n t (Fintype.card J)) :
    space n t S.card :=
  (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ S.card_le_univ)) _)).trans hs

theorem fill (hs : space n t (Fintype.card J)) (hb : b*(4*t) ≤ n) (hp : 0 < b)
    (S : Finset J) : ∃ H : Family, On t S H := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ ∅,by simp [On]⟩
  | @insert i S hi ih =>
    obtain ⟨H,hH⟩ := ih
    have ha := FreeSet.number _ (sparse hH (restrict hs)) hb le_rfl
    obtain ⟨A,hA⟩ := Finset.card_pos.mp (lt_of_lt_of_le (pow_pos hp _) ha)
    exact ⟨_,extend hH hi hA⟩

omit [DecidableEq J] in
theorem complete {H : Family} : On t Finset.univ H ↔ Packing H t := by
  simp [On,Packing]

noncomputable def pack (n t : ℕ) (J : Type) [Fintype J] : Finset (J → Finset (Fin n)) :=
  Finset.univ.filter fun H ↦ Packing H t

omit [DecidableEq J] in
theorem mem {H : Family} : H ∈ pack n t J ↔ Packing H t := by
  simp [pack]

theorem nonempty (hs : space n t (Fintype.card J)) (hb : b*(4*t) ≤ n) (hp : 0 < b) :
    (pack n t J).Nonempty := by
  obtain ⟨H,hH⟩ := fill hs hb hp Finset.univ
  exact ⟨_,mem.mpr (complete.mp hH)⟩

noncomputable def options (t : ℕ) (H : Family) (i : J) : Finset Block :=
  Finset.univ.filter (fun A ↦ Packing (Function.update H i A) t)

theorem options_card (hs : space n t (Fintype.card J)) (hb : b*(4*t) ≤ n)
    {H : Family} (h : Packing H t) (i : J) :
    b^t ≤ (options t H i).card := by
  let S := Finset.univ.erase i
  have hi : i ∉ S := Finset.notMem_erase _ _
  have he : On t S H := ⟨fun j _ ↦ h.1 j,fun j _ l _ ↦ h.2 j l⟩
  refine (FreeSet.number _ (sparse he (restrict hs)) hb le_rfl).trans
    (Finset.card_le_card fun A ha ↦ ?_)
  have hu : insert i S = Finset.univ := Finset.insert_erase (Finset.mem_univ i)
  have ht := extend he hi ha
  rw [hu,complete] at ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩

end

/-! ## Averaging over a single block of a uniform packing -/

section
variable {n t b : ℕ} {J : Type}
local notation "Family" => J → Finset (Fin n)

variable [Fintype J] [DecidableEq J]
local notation "T" => pack n t J

def hide (i : J) (H : Family) := Function.update H i ∅

omit [Fintype J] in
theorem fill_of_hide {H G : Family} {i : J} (he : hide i H = hide i G) :
    Function.update H i (G i) = G := by
  calc
    _ = Function.update (hide i H) i (G i) := (Function.update_idem _ _ _).symm
    _ = G := by rw [he,hide,Function.update_idem,Function.update_eq_self]

theorem fiber (i : J) (H : Family) (F : (Family) → ℝ) :
    (∑ G ∈ T with hide i G = hide i H, F G) =
      ∑ A ∈ options t H i, F (Function.update H i A) := by
  symm
  refine Finset.sum_bij (fun A _ ↦ Function.update H i A) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro A hA
    exact Finset.mem_filter.mpr ⟨mem.mpr (Finset.mem_filter.mp hA).2,Function.update_idem _ _ _⟩
  · intro A _ B _ he
    simpa only [Function.update_self] using congrFun he i
  intro G hG
  obtain ⟨hg,he⟩ := Finset.mem_filter.mp hG
  have hu := fill_of_hide he.symm
  refine ⟨G i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hu⟩
  rw [hu]
  exact mem.mp hg

theorem conditional (hn : (T).Nonempty) (i : J) (F : (Family) → ℝ) {δ : ℝ}
    (hf : ∀ H : Family, Packing H t →
      (𝔼 A ∈ options t H i, F (Function.update H i A)) ≤ δ) :
    (𝔼 H ∈ T, F H) ≤ δ := by
  rw [← sub_nonpos,← Finset.expect_const hn δ,← Finset.expect_sub_distrib,
    Finset.expect_eq_sum_div_card]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  rw [← Finset.sum_fiberwise_of_maps_to (g := hide i) (t := (T).image (hide i))
    (fun G hG ↦ Finset.mem_image_of_mem _ hG)]
  refine Finset.sum_nonpos fun G hG ↦ ?_
  obtain ⟨H,hH,rfl⟩ := Finset.mem_image.mp hG
  rw [fiber]
  have hu : (options t H i).Nonempty := by
    refine ⟨H i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [Function.update_eq_self]
    exact mem.mp hH
  have ht := sub_nonpos.mpr (hf H (mem.mp hH))
  rw [← Finset.expect_const hu δ,← Finset.expect_sub_distrib,Finset.expect_eq_sum_div_card,
    div_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr hu),zero_mul] at ht
  exact ht

end

end FormalProof4FHE.LWE.GSWOneCircular.CliquePacking
