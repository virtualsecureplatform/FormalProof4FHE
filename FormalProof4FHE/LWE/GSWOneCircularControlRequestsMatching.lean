import FormalProof4FHE.LWE.GSWOneCircularNativeMomentSecurity
import FormalProof4FHE.LWE.GSWOneCircularReorderLaw

/-! # Condition uniform control orders on previous answers -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ControlRequests
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativeMoment (Trees Readable reserve)
open BooleanRestriction (Short bitValue)
open Tangent.Clique.Direct

/-! ## Conditioning a uniform order on previously answered requests -/

section

variable {n t u m : ℕ}
local notation "Idx" => Fin n
local notation "Perm" => Equiv.Perm (Fin n)
local notation "K" => Bits n
local notation "History" => Finset (Fin n × Fin n)

def compatible (a s : K) (H : History) :=
  Finset.univ.filter fun π : Perm ↦ a ∘ π = s ∧ ∀ p ∈ H, π p.1 = p.2

def choices (a : K) (H : History) (i : Idx) (b : Bool) :=
  Finset.univ.filter fun j ↦ a j = b ∧ (∀ z, (i,z) ∈ H → z = j) ∧
    (∀ v, (v,j) ∈ H → v = i)

variable (a s : Bits n) (H : Finset (Fin n × Fin n)) (i : Fin n)

theorem mem {π : Perm} :
    π ∈ compatible a s H ↔ a ∘ π = s ∧ ∀ p ∈ H, π p.1 = p.2 := by
  simp [compatible]

theorem valid {π : Perm} (h : π ∈ compatible a s H) :
    π i ∈ choices a H i (s i) := by
  obtain ⟨hs,hp⟩ := (mem a s H).mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrFun hs i,fun z hz ↦
    (hp (i,z) hz).symm,fun v hv ↦ π.injective (hp (v,π i) hv)⟩

theorem more (j : Idx) :
    compatible a s (insert (i,j) H) = (compatible a s H).filter (fun π ↦ π i = j) := by
  ext π
  simp only [mem,Finset.mem_filter,Finset.forall_mem_insert]
  tauto

theorem next_mem {π : Perm} {j : Idx}
    (h : π ∈ compatible a s H) (hj : j ∈ choices a H i (s i)) :
    π.trans (Equiv.swap (π i) j) ∈ compatible a s (insert (i,j) H) := by
  obtain ⟨_,hb,hz,hv⟩ := Finset.mem_filter.mp hj
  have hh := (mem a s H).mp h
  rw [more,Finset.mem_filter,mem]
  refine ⟨⟨?_,?_⟩,by simp⟩
  · funext v
    have hx : a (π v) = s v := congrFun hh.1 v
    have hi : a (π i) = s i := congrFun hh.1 i
    simp only [Function.comp_apply,Equiv.trans_apply,Equiv.swap_apply_def]
    split
    next he => rw [hb,π.injective he]
    split
    next he => rw [hi,← hb,← he,hx]
    exact hx
  rintro ⟨v,z⟩ hp
  have he : π v = z := hh.2 (v,z) hp
  by_cases hc : v = i
  · subst v
    rw [← hz z hp,he,Equiv.swap_self]
    exact he
  have h₁ : π v ≠ π i := fun e ↦ hc (π.injective e)
  have h₂ : π v ≠ j := fun e ↦ hc (hv v (by rwa [← e,he]))
  exact (Equiv.swap_apply_of_ne_of_ne h₁ h₂).trans he

end

/-! ## One uniformly chosen answer among the available names -/

section

variable {n t u m : ℕ}
local notation "Idx" => Fin n
local notation "Perm" => Equiv.Perm (Fin n)
local notation "Test" => Equiv.Perm (Fin n) → ℝ

variable (a s : Bits n) (H : Finset (Fin n × Fin n)) (i : Fin n)

theorem available (h : (compatible a s H).Nonempty) :
    (choices a H i (s i)).Nonempty := by
  obtain ⟨π,hπ⟩ := h
  exact ⟨π i,valid a s H i hπ⟩

theorem feasible (h : (compatible a s H).Nonempty) {j : Idx}
    (hj : j ∈ choices a H i (s i)) :
    (compatible a s (insert (i,j) H)).Nonempty := by
  obtain ⟨π,hπ⟩ := h
  exact ⟨_,next_mem a s H i hπ hj⟩

theorem exchange {j v : Idx} (hv : v ∈ choices a H i (s i)) {π : Perm}
    (hπ : π ∈ compatible a s (insert (i,j) H)) :
    π.trans (Equiv.swap j v) ∈ compatible a s (insert (i,v) H) := by
  rw [more,Finset.mem_filter] at hπ
  rw [← hπ.2]
  exact next_mem a s H i hπ.1 hv

theorem equal_count {j v : Idx} (hj : j ∈ choices a H i (s i)) (hv : v ∈ choices a H i (s i)) :
    (compatible a s (insert (i,j) H)).card = (compatible a s (insert (i,v) H)).card := by
  refine Finset.card_bij' (fun π _ ↦ π.trans (Equiv.swap j v))
    (fun π _ ↦ π.trans (Equiv.swap v j)) (fun π ↦ exchange a s H i hv)
    (fun π ↦ exchange a s H i hj) (fun π _ ↦ ?_) (fun π _ ↦ ?_)
  · apply Equiv.ext
    intro z
    simp [Equiv.swap_comm v j]
  apply Equiv.ext
  intro z
  simp [Equiv.swap_comm v j]

theorem answer_mean (h : (compatible a s H).Nonempty) (F : Idx → Test) :
    (𝔼 π ∈ compatible a s H, F (π i) π) =
      𝔼 j ∈ choices a H i (s i), 𝔼 π ∈ compatible a s (insert (i,j) H), F j π := by
  let B := choices a H i (s i)
  let C := compatible a s H
  obtain ⟨v,hv⟩ := available a s H i h
  let d := (compatible a s (insert (i,v) H)).card
  have hc (j) (hj : j ∈ B) : (compatible a s (insert (i,j) H)).card = d :=
    equal_count a s H i hj hv
  have hp : ∀ π ∈ C, π i ∈ B := fun _ ↦ valid a s H i
  have hn : C.card = B.card*d := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun π : Perm ↦ π i)
      (s := C) (t := B) hp]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
      (show (∑ _j ∈ B, d) = B.card*d by simp)
    rw [← hc j hj,more]
  rw [Finset.expect_eq_sum_div_card,hn,Nat.cast_mul,Finset.expect_eq_sum_div_card]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Perm ↦ π i) hp]
  rw [mul_comm,← div_div,Finset.sum_div _ _ (d:ℝ)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.expect_eq_sum_div_card,hc j hj,more]
  congr 1
  exact Finset.sum_congr rfl (fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2])

end

end FormalProof4FHE.LWE.GSWOneCircular.ControlRequests
