import FormalProof4FHE.LWE.GSWOneCircularVertexQuerySecurity

/-! # Exact completion lists for a missing XOR between groups -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BridgeParity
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
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FirstParity (given)

open PairSyndrome (cut endpoints)

open VertexGroups (record group known)

/-! ## Orienting the two endpoints of the missing parity -/

section

variable {u : ℕ} (i j : Fin u)

abbrev Chosen := {z : Bits u // z i = false ∧ z j = true}

def fill (z : Bits u) (a b : Bool) := Function.update (Function.update z i a) j b

def split (h : i ≠ j) : Bits u ≃ Bool × Bool × Chosen i j where
  toFun z := (z i,z j,⟨fill i j z false true,by simp [fill,h]⟩)
  invFun t := fill i j t.2.2.val t.1 t.2.1
  left_inv z := by
    funext t
    by_cases hi : t = i
    · simp [fill,hi,h]
    by_cases hj : t = j <;> simp [fill,hj,hi]
  right_inv t := by
    obtain ⟨a,b,z,hz⟩ := t
    refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))
    · simp [fill,h]
    · simp [fill]
    funext r
    by_cases hi : r = i
    · simp [fill,hi,h,hz.1]
    by_cases hj : r = j <;> simp [fill,hj,hi,hz.2]

theorem size (h : i ≠ j) : Fintype.card (Chosen i j) = 2^(u-2) := by
  have ht : 2 ≤ u := by have := i.isLt; have := j.isLt; have := Fin.val_ne_of_ne h; omega
  have hc := Fintype.card_congr (split i j h)
  simp only [Fintype.card_prod,Fintype.card_bool,Bits,Fintype.card_fun,Fintype.card_fin] at hc
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2^2)
  rw [show (2:ℕ)^2 * Fintype.card (Chosen i j) = 2^u by rw [hc]; ring,
    ← pow_add,Nat.add_sub_of_le ht]

noncomputable def indexer (h : i ≠ j) : Fin (2^(u-2)) ≃ Chosen i j :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,size i j h])

end

/-! ## The relative record and all parities inside its groups -/

section
variable (k : ℕ)
local notation "I" => Fin (aux k)
local notation "Ks" => Bits (aux k)

variable {u v : ℕ} (e : Fin u ⊕ Fin v ≃ Fin (aux k)) (p : Fin v → Fin u) (i j : Fin u)
local notation "links" => (fun a ↦ some (p a))
local notation "sides" h:arg => VertexGroups.record k e (fun a ↦ some (p a)) h
local notation "place" z:arg => e (Sum.inl z)

def mark (h : Ks) := h (place i) ^^ h (place j)

def pins (h : Ks) : Bits u := fun r ↦ h (place r)

theorem same_cut {a b : Ks} (hc : cut k a = cut k b) (r t : I) :
    (a r ^^ a t) = (b r ^^ b t) := by
  rcases lt_trichotomy r t with h|rfl|h
  · simpa only [cut,Half.pair_rank] using congrFun hc (Triangle.rank r t h)
  · simp
  rw [Bool.xor_comm (a r),Bool.xor_comm (b r)]
  simpa only [cut,Half.pair_rank] using congrFun hc (Triangle.rank t r h)

theorem relative (h : Ks) (r : Fin v) :
    (sides h) r = (h (e (Sum.inr r)) ^^ h (place (p r))) := by
  simp [VertexGroups.record,Restriction.join,VertexGroups.mask,VertexGroups.copy]

theorem code {a b : Ks} (hc : cut k a = cut k b) : sides a = sides b := by
  funext r
  rw [relative,relative]
  exact same_cut k hc _ _

theorem reference (y : Bits v) (z : Bits u) (r : Fin u) :
    group k e links y z (place r) = z r := by simp [group,Restriction.join]

theorem restore (h : Ks) : group k e links (sides h) (pins k e h) = h := by
  funext t
  obtain ⟨r,rfl⟩ := e.surjective t
  cases r with
  | inl r => rw [reference]; rfl
  | inr r =>
    simp [group,Restriction.join,VertexGroups.mask,VertexGroups.copy,relative,pins]

theorem images (a b : Ks) : sides a = sides b ∧ pins k e a = pins k e b ↔ a = b := by
  constructor
  · rintro ⟨h₁,h₂⟩
    calc
      a = group k e links (sides a) (pins k e a) := (restore k e p a).symm
      _ = group k e links (sides b) (pins k e b) := by rw [h₁,h₂]
      _ = b := restore k e p b
  rintro rfl
  exact ⟨rfl,rfl⟩

end

/-! ## Every pair string with positive bridge parity at the given record -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "qF" => (fun _ : Fin (aux k) ↦ false)
local notation "ListAt" l:arg => Fin l → Bits (Nat.choose (aux k) 2)
local notation "Menu" l:arg => Bits (aux k) → Fin l → Bits (Nat.choose (aux k) 2)

variable {u v : ℕ} (e : Fin u ⊕ Fin v ≃ Fin (aux k)) (p : Fin v → Fin u) (i j : Fin u)
local notation "links" => (fun a ↦ some (p a))
local notation "sides" h:arg => VertexGroups.record k e (fun a ↦ some (p a)) h
local notation "place" z:arg => e (Sum.inl z)

noncomputable def menu (hij : i ≠ j) (h : Ks) : ListAt (2^(u-2)) :=
  fun a ↦ cut k (group k e links (sides h) (indexer i j hij a).val)

theorem lists (hij : i ≠ j) :
    VertexQuery.Lists k (mark k e i j) (menu k e p i j hij) := by
  intro h
  constructor
  · rintro ⟨a,ha⟩
    unfold menu at ha
    have he := same_cut k ha (place i) (place j)
    rw [reference,reference,(indexer i j hij a).property.1,(indexer i j hij a).property.2] at he
    exact he.symm
  intro hm
  let z := (AnchorHint.encode k (place i) h).val
  have hc : cut k z = cut k h := AnchorHint.unchanged _ _ _
  have hr : sides z = sides h := code k e p hc
  have ht : pins k e z i = false ∧ pins k e z j = true := by
    refine ⟨(AnchorHint.encode k (place i) h).property,?_⟩
    change (h (place j) ^^ h (place i)) = true
    rw [Bool.xor_comm]
    exact hm
  obtain ⟨a,ha⟩ := (indexer i j hij).surjective ⟨pins k e z,ht⟩
  exact ⟨a,by simp only [menu,ha,← hr,restore,hc]⟩

theorem exact_record (hij : i ≠ j) (h z : Ks) :
    menu k e p i j hij h = menu k e p i j hij z ↔ sides h = sides z := by
  constructor
  · intro hm
    let a : Fin (2^(u-2)) := ⟨0,by positivity⟩
    have ht := congrFun hm a
    unfold menu at ht
    simpa only [known] using code k e p ht
  intro hh
  unfold menu
  rw [hh]

theorem candidates (hij : i ≠ j) (h : Ks) : Function.Injective (menu k e p i j hij h) := by
  intro a b hab
  apply (indexer i j hij).injective
  apply Subtype.ext
  funext r
  have he := same_cut k hab (place i) (place r)
  rwa [reference,reference,reference,reference,(indexer i j hij a).property.1,
    (indexer i j hij b).property.1,Bool.false_xor,Bool.false_xor] at he

theorem minimal (hij : i ≠ j) {l : ℕ} {A : Menu l}
    (hd : VertexQuery.Depends k e links A) (hl : VertexQuery.Lists k (mark k e i j) A) :
    2^(u-2) ≤ l := by
  let h : Ks := qF
  have hh (a : Fin (2^(u-2))) : ∃ r, A h r = menu k e p i j hij h a := by
    let z := group k e links (sides h) (indexer i j hij a).val
    have hm : mark k e i j z = true := by
      rw [mark]
      unfold z
      rw [reference,reference,(indexer i j hij a).property.1,(indexer i j hij a).property.2]
      rfl
    have hs := (hl z).mpr hm
    rw [hd z h (known k e links _ _)] at hs
    exact hs
  choose f hf using hh
  have inj : Function.Injective f := by
    intro a b hab
    apply candidates k e p i j hij h
    rw [← hf,← hf,hab]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

end

end FormalProof4FHE.LWE.GSWOneCircular.BridgeParity
