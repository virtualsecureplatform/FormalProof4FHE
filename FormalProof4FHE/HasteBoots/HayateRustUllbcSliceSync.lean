module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSlicePatch

@[expose] public section
/-!
# Preserve successful reads through array, vector and slice aliases
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSliceSync

open HayateRustUllbcHeap (Heap Datum Root Address)
open HayateRustUllbc (Field)
open HayateRustUllbcStore (store load_store replace root_eq away rebuild data_fields
  present_rebuild)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcWriteIdentity (original)
open HayateRustUllbcSiblings (other_form)
open HayateRustUllbcSlicePatch (Patch Aligned slot before)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {a b : Address} {r : Root} {x y z v w : Datum} {xs ys zs : List Datum}
    {mem post final : Heap} {i j k n : Nat} {f g : Field} {u t q : Option Datum}
theorem changed (lt : k < xs.length)
    (edit : Patch (slot xs k) v.present (slot zs k)) (i : Nat) :
    Patch (slot xs i) (slot (xs.set k v) i) (slot zs i) := by
  by_cases eq : k = i
  · subst i
    unfold slot
    rw [List.getElem?_set_self lt]
    exact edit
  · unfold slot
    rw [List.getElem?_set_ne eq]
    exact .keep ..

theorem spliced (size : ys.length = n)
    (edit : Patch (some (.array (xs.take n))) (some (.array ys)) (some (.array (zs.take n))))
    (i : Nat) : Patch (slot xs i) (slot (ys ++ xs.drop n) i) (slot zs i) := by
  subst n
  by_cases lt : i < ys.length
  · have h : Patch (slot (xs.take ys.length) i) (slot ys i) (slot (zs.take ys.length) i) :=
      edit.element_at i
    rw [before lt,before lt] at h
    unfold slot
    rw [List.getElem?_append_left lt]
    exact h
  · have ge := Nat.le_of_not_lt lt
    unfold slot
    rw [List.getElem?_append_right ge,List.getElem?_drop,Nat.add_sub_of_le ge]
    exact .keep ..

theorem loaded (seen : a.load final = some v) : v.present = some v := by
  cases a with
  | root r =>
    rw [Address.load] at seen
    exact (congrArg Datum.present (present seen).symm).trans seen
  | staticText => cases seen; rfl
  | field | element =>
    all_goals
      rw [Address.load] at seen
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp seen
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      exact (congrArg Datum.present (present h).symm).trans h
  | metadata =>
    rw [Address.load] at seen
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    rfl
  | slice =>
    rw [Address.load] at seen
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    split at eq <;> first | contradiction | cases eq; rfl
theorem at_root (edit : Patch (mem r).present v.present (final r).present) :
    Aligned mem (replace mem r v) final := by
  intro s
  by_cases eq : s = r
  · subst s
    rw [root_eq]
    exact edit
  · rw [away eq]
    exact .keep ..

/-- Lift a pointwise change through the parents of its address.
    Overlapping slices need no disjointness or exclusivity premise. -/
theorem aligned (wrote : store mem a v = some post) (seen : a.load final = some w)
    (edit : Patch (a.load mem) v.present (a.load final)) : Aligned mem post final := by
  induction a generalizing v w with
  | root r =>
    cases r <;> try contradiction
    all_goals
      cases wrote
      exact at_root edit
  | field b f k ih =>
    rw [store] at wrote
    obtain ⟨x,src,next⟩ := Option.bind_eq_some_iff.mp wrote
    obtain ⟨xs,fields,next⟩ := Option.bind_eq_some_iff.mp next
    rw [Address.load] at seen
    obtain ⟨z,ref,seen⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨zs,view,_⟩ := Option.bind_eq_some_iff.mp seen
    split at next
    · rename_i lt
      apply ih next ref
      rw [src,ref,present_rebuild]
      refine .fields fields (data_fields fields k v) view (List.length_set ..).symm ?_
      simp only [Address.load,src,ref,fields,view,Option.bind_eq_bind,Option.bind_some] at edit
      exact changed lt edit
    · contradiction
  | element b k ih =>
    rw [store] at wrote
    obtain ⟨x,src,next⟩ := Option.bind_eq_some_iff.mp wrote
    rw [Address.load] at seen
    obtain ⟨z,ref,seen⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨zs,view,_⟩ := Option.bind_eq_some_iff.mp seen
    cases x <;> try contradiction
    all_goals
      rename_i xs
      simp only at next
      split at next
      · rename_i lt
        apply ih next ref
        rw [src,ref]
        simp only [Address.load,src,ref,view,Option.bind_eq_bind,Option.bind_some] at edit
        refine .elements (xs := xs) (ys := xs.set k v) rfl rfl view
          (List.length_set ..).symm (fun e => by rw [e.symm]) (changed lt edit)
      · contradiction
  | slice b n ih =>
    cases v <;> try contradiction
    rename_i ys
    rw [store] at wrote
    obtain ⟨x,src,next⟩ := Option.bind_eq_some_iff.mp wrote
    rw [Address.load] at seen
    obtain ⟨z,ref,seen⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨zs,view,seen⟩ := Option.bind_eq_some_iff.mp seen
    have fits : n ≤ zs.length := by split at seen <;> first | assumption | contradiction
    cases x <;> try contradiction
    all_goals
      rename_i xs
      simp only at next
      split at next
      · rename_i size
        apply ih next ref
        rw [src,ref]
        simp only [Address.load,src,ref,view,Option.bind_eq_bind,Option.bind_some,
          ite_eq_left fits,Datum.present] at edit
        simp only [Datum.elements,Option.bind_some,ite_eq_left size.2] at edit
        refine .elements (xs := xs) (ys := ys ++ xs.drop n) rfl rfl view
          ?_ (fun e => by rw [e.symm]) (spliced size.1 edit)
        rw [List.length_append,List.length_drop,size.1,Nat.add_sub_of_le size.2]
      · contradiction
  | metadata | staticText => contradiction
theorem copied (wrote : store mem a v = some post) (seen : a.load final = some v) :
    Aligned mem post final := by
  apply aligned wrote seen
  rw [loaded seen,seen]
  exact .copy ..

theorem synchronized (wrote : store mem a v = some post) (target : a.load final = some v)
    (read : b.load final = some w) (same : b.load mem = b.load final) :
    b.load post = b.load final :=
  ((copied wrote target).read read).preserves same
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSliceSync
