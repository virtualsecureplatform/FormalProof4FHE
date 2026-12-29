import FormalProof4FHE.LWE.GSWOneCircularPairDirectionsSecurity

/-! # Counting usable supports after excluding a given set of ordered pairs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairSupply
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit hiding combine
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)
open DisjointHits (Fits)
open PairDirections (edges used labels Direction)
open PairPacking (Meets)
open PairMarkers (ticket)

/-! ## Counting sets that avoid specified ordered pairs -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "m" => amount k
local notation "Rows" => Finset (Fin (dimension k))
local notation "sets" => PositiveSet.sets k
local notation "pairs" => Fin (dimension k) × Fin (dimension k)
local notation "Links" => Finset (Fin (dimension k) × Fin (dimension k))
local notation "allp" => dimension k * (dimension k - 1)

noncomputable def hit (p : pairs) := (sets).filter fun A ↦ Meets A p

theorem total [Nonempty sets] (p : pairs) :
    (allp) * (hit k p).card ≤ m^2 * (sets).card := by
  by_cases h : p.1 = p.2
  · simp [hit,Meets,h]
  have hf := PairMarkers.frequency k (p := p) h
  let t : Rows → ℝ := fun A ↦ if Meets A p then 1 else 0
  have hs : (𝔼 A, ticket k A p) = (𝔼 A ∈ sets, t A) := (ActiveSet.subtype_mean _ t).symm
  have hn : (0:ℝ) < (sets).card := Nat.cast_pos.mpr
    (by simpa only [Fintype.card_coe] using (Fintype.card_pos (α := ↥sets)))
  rw [hs,Finset.expect_eq_sum_div_card,← mul_div_assoc,div_eq_iff hn.ne'] at hf
  simp only [t,Finset.sum_boole] at hf
  have he : (allp) * (hit k p).card = m * (m-1) * (sets).card := by
    unfold hit
    exact_mod_cast hf
  rw [he,sq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

noncomputable def bad (E : Links) := E.biUnion (hit k)

theorem count [Nonempty sets] (E : Links) :
    (allp) * (bad k E).card ≤ E.card * (m^2 * (sets).card) := by
  refine (Nat.mul_le_mul_left _ Finset.card_biUnion_le).trans ?_
  rw [Finset.mul_sum]
  simpa only [Finset.sum_const,smul_eq_mul] using
    (Finset.sum_le_sum (s := E) fun p _ ↦ total k p)

theorem avoid [Nonempty sets] (hn : 2 ≤ N) {E : Links} (he : 2 * E.card * m^2 ≤ (allp)) :
    (sets).card ≤ 2 * (sets \ bad k E).card := by
  have hp : 0 < (allp) := Nat.mul_pos (by omega) (by omega)
  have hc : 2*(bad k E).card ≤ (sets).card := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      _ = 2*((allp)*(bad k E).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (count k E)
      _ = 2*E.card*m^2*(sets).card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ he
  have hd := Finset.le_card_sdiff (bad k E) (sets)
  omega

theorem clear {A : Rows} {E : Links} (ha : A ∈ sets \ bad k E) {p : pairs}
    (hp : p ∈ edges k A) : p ∉ E := by
  rintro he
  refine (Finset.mem_sdiff.mp ha).2 (Finset.mem_biUnion.mpr ⟨p,he,?_⟩)
  exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1,
    (PairDirections.mem k).mp hp⟩

end

/-! ## Excluding pairs without a direction outside the previously used coordinates -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "K" => (k+1)
local notation "L" => PrecisionBudget.span k
local notation "m" => amount k
local notation "Rows" => Finset (Fin (dimension k))
local notation "sets" => PositiveSet.sets k
local notation "I" => Fin (dimension k)
local notation "pairs" => Fin (dimension k) × Fin (dimension k)
local notation "Coord" => Fin (dimension k) × Fin (dimension k) → Fin (dimension k)
local notation "Links" => Finset (Fin (dimension k) × Fin (dimension k))
local notation "allp" => dimension k * (dimension k - 1)

def Enough (D : offer) (E : Equiv.Perm (Ks)) :=
  ∀ U : Rows, U.card ≤ K^2*L →
    ∃ B : Links, 2*B.card*m^2 ≤ (allp) ∧
      ∀ p : pairs, p.1 ≠ p.2 → p ∉ B → ∃ j ∉ U, Direction k D E p j

theorem select {D : offer} {E : Equiv.Perm (Ks)} {U : Rows} {B : Links}
    (hn : 2 ≤ N)
    (h : ∀ p : pairs, p.1 ≠ p.2 → p ∉ B → ∃ j ∉ U, Direction k D E p j) :
    ∃ a : Coord, ∀ p : pairs, p.1 ≠ p.2 → p ∉ B → a p ∉ U ∧ Direction k D E p (a p) := by
  have ht (p : pairs) : ∃ j : I, p.1 ≠ p.2 → p ∉ B → j ∉ U ∧ Direction k D E p j := by
    by_cases hp : p.1 ≠ p.2 ∧ p ∉ B
    · obtain ⟨j,hj⟩ := h p hp.1 hp.2
      exact ⟨j,fun _ _ ↦ hj⟩
    exact ⟨⟨0,by omega⟩,fun he hb ↦ (hp ⟨he,hb⟩).elim⟩
  exact Classical.skolem.mp ht

theorem fits {D : offer} {E : Equiv.Perm (Ks)} (hn : 2 ≤ N)
    (hk : FreeSet.Ready k) (hs : 4*m ≤ L) (hm : 0 < m) (hl : m^2 ≤ L)
    (h : Enough k D E) : Fits k D E 0 := by
  let _ : Nonempty sets := IntervalOrder.nonempty k (PositiveSet.plenty k hk)
  intro U hu
  obtain ⟨B,hb,hg⟩ := h U hu
  obtain ⟨a,ha⟩ := select k hn hg
  have hx := avoid k hn hb
  have ht : (sets \ bad k B).Nonempty := by
    have hv : 0 < (sets).card := by simpa only [Fintype.card_coe] using (Fintype.card_pos (α := ↥sets))
    exact Finset.card_pos.mp (by omega)
  refine ⟨_,_,fun _ _ _ ↦ true,ht,PairDirections.half_size k hk hs hm _
    Finset.sdiff_subset hx,fun A hA ↦ ?_⟩
  have hh (p : pairs) (hp : p ∈ edges k A) :=
    ha p (Finset.mem_filter.mp hp).2 (clear k hA hp)
  refine ⟨used k (labels k a) A,?_,?_,?_⟩
  · refine Finset.disjoint_left.mpr fun i hi ↦ ?_
    obtain ⟨p,hp,he⟩ := Finset.mem_biUnion.mp hi
    rw [show i = a p from Finset.mem_singleton.mp he]
    exact (hh p hp).1
  · refine (PairDirections.few k a A).trans ?_
    rw [(Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hA).1).2]
    exact hl
  intro s hh'
  have hc (p : pairs) (hp : p ∈ edges k A) :=
    PairDirections.control k (a := a) (p := p) (hh p hp).2
  rw [PairDirections.equal k hc s hh',add_zero]

end

end FormalProof4FHE.LWE.GSWOneCircular.PairSupply
