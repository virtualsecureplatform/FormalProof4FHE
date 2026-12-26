import FormalProof4FHE.LWE.GSWOneCircularAffineSupportCounts

/-! # A cardinality bound via restriction to one bit at a time -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.AffineSupport
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open NativeXor (Fits val)
open NativeShort (price ratio)

/-! ## Conditioning equal totals on a bit preserves the totals -/

section

variable {n q m W B : ℕ}
local notation "Key" => Bits n
local notation "Bag" => Finset (Bits n)

def matchOn (U : Bag) (s : Key) (I : Finset (Fin n)) :=
  U.filter fun x ↦ ∀ i ∈ I, x i = s i

theorem both (U : Bag) (i : Fin n) :
    (U.filter (fun x ↦ x i = false)).card + (ones U i).card = U.card := by
  simpa only [Bool.not_eq_false,ones] using
    (Finset.card_filter_add_card_filter_not (s := U) (fun x ↦ x i = false))

theorem Same.either {U V : Bag} (hs : Same U V) (i : Fin n)
    (ho : Same (ones U i) (ones V i)) (b : Bool) :
    Same (U.filter (fun x ↦ x i = b)) (V.filter (fun x ↦ x i = b)) := by
  cases b with
  | true => exact ho
  | false =>
    refine ⟨by have := both U i; have := both V i; have := ho.1; have := hs.1; omega,?_⟩
    intro j
    have hh (L : Bag) (a : Bool) :
        ones (L.filter (fun x ↦ x i = a)) j = (ones L j).filter (fun x ↦ x i = a) :=
      Finset.filter_comm _ _ _
    have he := ho.2 j
    unfold ones at he
    rw [Finset.filter_comm _ _ U,Finset.filter_comm _ _ V] at he
    rw [hh,hh]
    have hu := both (ones U j) i
    have hv := both (ones V j) i
    have ha := hs.2 j
    unfold ones at *
    omega

theorem Same.matched {S U V : Bag} (hs : Same U V) (hu : U ⊆ S) (hv : V ⊆ S)
    (ht : S.card ≤ m) (h : Separate q W B m) (hm : Models q W B S)
    (s : Key) (I : Finset (Fin n)) :
    Same (matchOn U s I) (matchOn V s I) := by
  induction I using Finset.induction_on with
  | empty => simpa [matchOn] using hs
  | @insert i I _ ih =>
    have h₁ (L : Bag) : matchOn L s (insert i I) =
        (matchOn L s I).filter (fun x ↦ x i = s i) := by
      ext x
      simp only [matchOn,Finset.mem_filter,Finset.forall_mem_insert]
      tauto
    rw [h₁,h₁]
    exact ih.either i (ih.split ((Finset.filter_subset _ _).trans hu)
      ((Finset.filter_subset _ _).trans hv) ht h hm i) _

theorem Same.equal {S U V : Bag} (hs : Same U V) (hu : U ⊆ S) (hv : V ⊆ S)
    (ht : S.card ≤ m) (h : Separate q W B m) (hm : Models q W B S) : U = V := by
  have he (L : Bag) (s : Key) : s ∈ L ↔ 0 < (matchOn L s Finset.univ).card := by
    rw [Finset.card_pos]
    refine ⟨fun ha ↦ ⟨s,Finset.mem_filter.mpr ⟨ha,fun _ _ ↦ rfl⟩⟩,?_⟩
    rintro ⟨t,hts⟩
    obtain ⟨ht',he'⟩ := Finset.mem_filter.mp hts
    have hts' : t = s := funext (fun i ↦ he' i (Finset.mem_univ _))
    exact hts' ▸ ht'
  ext s
  rw [he U,he V,(hs.matched hu hv ht h hm s Finset.univ).1]

end

/-! ## Counting the subsets in a common approximate model -/

section

variable {n q m W B : ℕ}
local notation "Bag" => Finset (Bits n)

/-- Each subset has a different list of n+1 counts. -/
theorem signature {S : Bag} (hs : S.card ≤ m)
    (h : Separate q W B m) (hm : Models q W B S) : 2^S.card ≤ (m+1)^(n+1) := by
  let f : ↥S.powerset → Fin (m+1) × (Fin n → Fin (m+1)) := fun U ↦
    have hu : U.val.card ≤ m := (Finset.card_le_card (Finset.mem_powerset.mp U.property)).trans hs
    (⟨U.val.card, Nat.lt_succ_of_le hu⟩, fun i ↦
      ⟨(ones U.val i).card, Nat.lt_succ_of_le ((Finset.card_le_card (subset _ _)).trans hu)⟩)
  have hinj : Function.Injective f := by
    intro U V hUV
    have he : Same U.val V.val := ⟨congrArg (fun p ↦ p.1.val) hUV,
      fun i ↦ congrArg (fun p ↦ (p.2 i).val) hUV⟩
    exact Subtype.ext (he.equal (Finset.mem_powerset.mp U.property)
      (Finset.mem_powerset.mp V.property) hs h hm)
  simpa only [Fintype.card_coe,Finset.card_powerset,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,pow_succ'] using Fintype.card_le_of_injective f hinj

def limit (n : ℕ) := (n+1)*(2*Nat.log 2 (n+1)+4)

theorem limit_pos (n : ℕ) : 0 < limit n := by unfold limit; positivity

theorem limit_le (n : ℕ) : limit n ≤ 4*(n+1)^2 := by
  have hl : Nat.log 2 (n+1) < n+1 := Nat.log_lt_self _ (by omega)
  unfold limit
  nlinarith

theorem fewer (n : ℕ) : (limit n+1)^(n+1) < 2^limit n := by
  have hh : n+1 < 2^(Nat.log 2 (n+1)+1) := Nat.lt_pow_succ_log_self (by decide) _
  have ht : limit n + 1 < 2^(2*Nat.log 2 (n+1)+4) := by
    rw [show 2*Nat.log 2 (n+1)+4 = (Nat.log 2 (n+1)+1)*2+2 by omega,
      pow_add,pow_mul]
    nlinarith [limit_le n]
  rw [show 2^limit n = (2^(2*Nat.log 2 (n+1)+4))^(n+1) by
    rw [← pow_mul,mul_comm _ (n+1),limit]]
  exact Nat.pow_lt_pow_left ht (by omega)

theorem support {S : Bag} (h : Separate q W B (limit n)) (hm : Models q W B S) :
    S.card < limit n := by
  by_contra! hs
  obtain ⟨U,hu,he⟩ := Finset.exists_subset_card_eq hs
  have ht := signature he.le h (hm.mono hu)
  rw [he] at ht
  exact (not_le_of_gt (fewer n)) ht

end

end FormalProof4FHE.LWE.GSWOneCircular.AffineSupport
