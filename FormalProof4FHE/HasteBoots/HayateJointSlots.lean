module
public import FormalProof4FHE.HasteBoots.HayateJointBinding
public import FormalProof4FHE.HasteBoots.WhirSlotScan

@[expose] public section
/-! A successful slot allocation plus distinct in-range writes fills all
vectors. There is no assumption that Rust performs an additional scan
for holes after its last assignment. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Directory
open WhirTableSlots (Tables key slot members)
open WhirSlotScan (Known scan)
variable {t cap : ℕ} (a : Tables t)

theorem coverage (xs : List (Fin t)) (seen : Finset (Fin t))
    {left : ℕ} {out : Finset (Fin t)} {rest : ℕ}
    (h : scan a xs seen left = some (out,rest)) (j : Fin t)
    (mem : Known a seen j ∨ j ∈ xs) : Known a out j := by
  induction xs generalizing left seen with
  | nil =>
    simp only [scan,Option.some.injEq,Prod.mk.injEq] at h
    rw [← h.1]
    exact mem.resolve_right (by simp)
  | cons i is ih =>
    rw [scan] at h
    split at h
    next hit =>
      apply ih _ h
      rcases mem with old|mem
      · exact .inl old
      rcases List.mem_cons.mp mem with rfl|tail
      · exact .inl hit
      exact .inr tail
    split at h
    · apply ih _ h
      rcases mem with ⟨k,hk,eq⟩|mem
      · exact .inl ⟨k,mem_insert_of_mem hk,eq⟩
      rcases List.mem_cons.mp mem with rfl|tail
      · exact .inl ⟨_,mem_insert_self ..,rfl⟩
      exact .inr tail
    contradiction

structure Checks (cap : ℕ) : Prop where
  nonempty : 0 < t
  sizes : ∀ i, 0 < a.rows i ∧ a.rows i ≤ cap
  range : ∀ i, slot a i < WhirTableSlots.count a i
  agree : ∀ i j, key a i = key a j → WhirTableSlots.count a i = WhirTableSlots.count a j
  distinct : ∀ i j, key a i = key a j → slot a i = slot a j → i = j
  budget : ∃ out rest, scan a (List.finRange t) ∅ t = some (out,rest)

theorem valid (h : Checks a cap) : WhirTableSlots.Valid a cap := by
  obtain ⟨out,rest,run⟩ := h.budget
  have cover (j) := coverage a _ _ run j (.inr (List.mem_finRange _))
  have filled : out.biUnion (members a) = univ := by
    apply eq_univ_of_forall
    intro j
    obtain ⟨k,hk,eq⟩ := cover j
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
  have le (i : Fin t) : (members a i).card ≤ WhirTableSlots.count a i := by
    have inj : Set.InjOn (slot a) (members a i) := fun _ hj _ hk =>
      h.distinct _ _ ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm)
    rw [← card_image_of_injOn inj,← card_range (WhirTableSlots.count a i)]
    refine card_le_card ?_
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr ((h.range j).trans_eq (h.agree j i (mem_filter.mp hj).2))
  have lower : t ≤ ∑ j ∈ out, (members a j).card := by
    have b := card_biUnion_le (s := out) (t := members a)
    rwa [filled,card_univ,Fintype.card_fin] at b
  have limit := WhirSlotScan.fits a _ run
  have exactCount (j) (hj : j ∈ out) : (members a j).card = WhirTableSlots.count a j := by
    by_contra ne
    have lt := sum_lt_sum (s := out) (fun k _ => le k) ⟨j,hj,lt_of_le_of_ne (le j) ne⟩
    exact lt.not_ge (limit.trans lower)
  refine ⟨h.nonempty,h.sizes,h.range,h.agree,h.distinct,?_⟩
  intro i
  obtain ⟨j,hj,eq⟩ := cover i
  have same : members a i = members a j := by simp only [members,eq]
  rw [same,h.agree i j eq,exactCount j hj]

theorem checks_iff : Checks a cap ↔ WhirTableSlots.Valid a cap := by
  refine ⟨valid a,fun h => ?_⟩
  obtain ⟨out,run⟩ := WhirSlotScan.complete a h
  exact ⟨h.nonempty,h.sizes,h.range,h.agree,h.distinct,out,0,run⟩

end Directory

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
