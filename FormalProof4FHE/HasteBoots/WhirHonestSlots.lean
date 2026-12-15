module
public import FormalProof4FHE.HasteBoots.WhirHonestCompletion

@[expose] public section
/-! Static conditions for the four descriptor rows to fill the verifier
table. Every key in a filled table comes from an actual descriptor. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSlots
open WhirGroupSlots (Row Info Table Key key empty put fill Valid Accepted)
open scoped Classical
noncomputable section

variable (d : Info)

def Known (t : Table) :=
  ∀ a ∈ t.keys, ∃ i, key d i = a ∧ (d i).count.val = t.width a

theorem added (t : Table) (h : Known d t) (r : Row) : Known d (put d t r) := by
  intro a ha
  by_cases eq : a = key d r
  · subst a
    exact ⟨r,rfl,by simp [put]⟩
  · have mem : a ∈ t.keys := by
      simp only [put] at ha
      split at ha
      · exact ha
      · simpa [eq] using ha
    obtain ⟨i,hi,len⟩ := h a mem
    exact ⟨i,hi,by simp [put,eq,len]⟩

theorem known (t u : Table) (xs : List Row) (h : Known d t) (ok : fill d t xs = some u) :
    Known d u := by
  induction xs generalizing t with
  | nil =>
    simp only [fill,Option.some.injEq] at ok
    exact ok ▸ h
  | cons i xs ih =>
    rw [fill] at ok
    split at ok
    · exact ih _ (added d t h i) ok
    · contradiction

theorem source {t : Table} (h : Accepted d t) : Known d t :=
  known d empty t _ (by simp [Known,empty]) h.1

structure Fits : Prop where
  lt : ∀ i, (d i).slot.val < (d i).count.val
  width : ∀ i j, key d i = key d j → (d i).count.val = (d j).count.val
  unique : ∀ i j, key d i = key d j → (d i).slot.val = (d j).slot.val → i = j
  full : ∀ i j, j < (d i).count.val → ∃ r, key d r = key d i ∧ (d r).slot.val = j

theorem insert (h : Fits d) (xs : List Row) (nd : xs.Nodup) (t : Table) (seen : Known d t)
    (fresh : ∀ i ∈ xs, t.owner (key d i) (d i).slot.val = none) :
    ∃ u, fill d t xs = some u := by
  induction xs generalizing t with
  | nil => exact ⟨t,rfl⟩
  | cons i xs ih =>
    obtain ⟨ne,rest⟩ := List.nodup_cons.mp nd
    have ok : Valid d t i := by
      refine ⟨h.lt i,?_,fresh i (by simp)⟩
      intro mem
      obtain ⟨r,eq,len⟩ := seen _ mem
      exact len.symm.trans (h.width _ _ eq)
    rw [fill,ite_eq_left ok]
    apply ih rest _ (added d t seen i)
    intro j hj
    have diff : ¬ (key d j = key d i ∧ (d j).slot.val = (d i).slot.val) :=
      fun e => ne (h.unique j i e.1 e.2 ▸ hj)
    simp only [put,ite_eq_right diff]
    exact fresh j (List.mem_cons_of_mem _ hj)

theorem accepted (h : Fits d) : ∃ t, Accepted d t := by
  have nd : (List.ofFn (id : Row → Row)).Nodup := List.nodup_ofFn.mpr Function.injective_id
  obtain ⟨t,ok⟩ := insert d h _ nd empty (by simp [Known,empty]) (by simp [empty])
  have placed := (WhirGroupSlots.invariant d ok (by simp [WhirGroupSlots.Sound,empty])).2
  refine ⟨t,ok,?_⟩
  intro a mem j lt
  obtain ⟨i,rfl,len⟩ := known d empty t _ (by simp [Known,empty]) ok _ mem
  obtain ⟨r,hr,slot⟩ := h.full i j (len.symm ▸ lt)
  have own := (placed r (.inl (List.mem_ofFn.mpr ⟨r,rfl⟩))).2.2.2
  rw [hr,slot] at own
  exact ⟨r,own⟩

theorem necessary {t : Table} (ok : Accepted d t) : Fits d := by
  have all := (WhirGroupSlots.complete d ok).2
  refine ⟨fun i => (all i).2.2.1,?_,?_,?_⟩
  · intro i j eq
    rw [← (all i).2.1,← (all j).2.1,eq]
  · intro i j eq same
    have own := (all i).2.2.2
    rw [eq,same] at own
    exact Option.some.inj (own.symm.trans (all j).2.2.2)
  · intro i j lt
    have hit := WhirGroupSlots.reverse d ok (all i).1 ⟨j,by rw [(all i).2.1]; exact lt⟩
    exact ⟨_,hit⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestSlots
