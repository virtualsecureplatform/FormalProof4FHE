import FormalProof4FHE.LWE.GSWOneCircularPairSupplyLoad

/-! # Choosing a different mask endpoint in each ordered pair -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairSupply
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit hiding combine
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)
open GroupGraph (cell)
open PairDirections (Direction)

/-! ## A separate mask endpoint for each ordered pair -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "K" => (k+1)
local notation "m" => amount k
local notation "I" => Fin (dimension k)
local notation "pairs" => Fin (dimension k) × Fin (dimension k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Coord" => Fin (dimension k) × Fin (dimension k) → Fin (dimension k)
local notation "Links" => Finset (Fin (dimension k) × Fin (dimension k))

theorem one_side (j : I) (a : Coord) (ha : ∀ p, a p = p.1 ∨ a p = p.2) :
    (Finset.univ.filter fun p : pairs ↦ a p = j).card ≤ 2*N := by
  let H : Links := Finset.univ.image fun i : I ↦ (j,i)
  let V' : Links := Finset.univ.image fun i : I ↦ (i,j)
  have hc (f : I → pairs) : (Finset.univ.image f).card ≤ N := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      (Finset.card_image_le (s := Finset.univ) (f := f))
  rw [two_mul]
  refine le_trans ?_ ((Finset.card_union_le H V').trans (Nat.add_le_add (hc _) (hc _)))
  apply Finset.card_le_card
  rintro ⟨u,v⟩ h
  have hh := (Finset.mem_filter.mp h).2
  rcases ha (u,v) with hu|hv
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨v,Finset.mem_univ _,Prod.ext (hh.symm.trans hu) rfl⟩)
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨u,Finset.mem_univ _,Prod.ext rfl (hh.symm.trans hv)⟩)

theorem load (hk : 1 ≤ k) : 2*N ≤ K^7 := by
  have hh : 4 ≤ K^2 := by nlinarith
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  calc
    _ = 4*K^5 := by ring
    _ ≤ K^2*K^5 := Nat.mul_le_mul_right _ hh
    _ = _ := by ring

def Endpoints (D : offer) :=
  ∃ B : Links, B.card*m^2 ≤ K^10 ∧
    ∀ p : pairs, p.1 ≠ p.2 → p ∉ B →
      ∃ j, (j = p.1 ∨ j = p.2) ∧ Function.Periodic (PairDirections.accept k D)
        (PairDirections.line k (Pi.single j 1) 0 (cell k p.1 p.2))

def Bounded (D : offer) := ∃ E a B, Capacity k D E a B

theorem endpoint (hk : 1 ≤ k) {D : offer} (h : Endpoints k D) : Bounded k D := by
  obtain ⟨B,hb,hd⟩ := h
  have hh (p : pairs) : ∃ j, (j = p.1 ∨ j = p.2) ∧
      (p.1 ≠ p.2 → p ∉ B → Direction k D (Equiv.refl _) p j) := by
    by_cases hp : p.1 ≠ p.2 ∧ p ∉ B
    · obtain ⟨j,hj,he⟩ := hd p hp.1 hp.2
      exact ⟨j,hj,fun _ _ ↦ PairDirections.mask k D p j he⟩
    exact ⟨p.1,Or.inl rfl,fun h₁ h₂ ↦ (hp ⟨h₁,h₂⟩).elim⟩
  choose a ha hd' using hh
  exact ⟨_,a,B,hb,fun j ↦ (one_side k j a ha).trans (load k hk),hd'⟩

end

/-! ## Security for arbitrary polynomial degrees with one period per ordered pair -/

section

theorem secure (hl : OuterLWE.Secure FreeSet.index aux)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ E, Enough i (F i) E) : DigitSlice.Secure noise F := by
  refine DisjointHits.exact_fit hl P F hf ?_
  filter_upwards [h,FreeSet.ready,FreeSet.sparsity 4,
    FreeSet.growing.eventually (eventually_ge_atTop 1),PairDirections.squares] with i hi hk hs hr hu
  obtain ⟨E,he⟩ := hi
  have hn : 2 ≤ dimension i := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hm : 0 < amount i := by
    unfold FreeSet.amount
    have hp : 0 < FreeSet.rounds i := hr
    positivity
  exact ⟨E,fits i hn hk hs hm hu he⟩

theorem bounded (hl : OuterLWE.Secure FreeSet.index aux)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, Bounded i (F i)) : DigitSlice.Secure noise F := by
  refine secure hl P F hf ?_
  filter_upwards [h,eventually_ge_atTop 1,room,PairDirections.squares] with i hi hk hu hm
  obtain ⟨E,a,B,hh⟩ := hi
  exact ⟨E,enough i hk hu hm hh⟩

theorem endpoints (hl : OuterLWE.Secure FreeSet.index aux)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, Endpoints i (F i)) : DigitSlice.Secure noise F := by
  refine bounded hl P F hf ?_
  filter_upwards [h,eventually_ge_atTop 1] with i hi hk
  exact endpoint i hk hi

theorem family (hl : OuterLWE.Secure FreeSet.index aux) :
    Operational.Reusable noise ∧
      ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
        (∀ᶠ i in atTop, Endpoints i (F i)) → DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,endpoints hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PairSupply
