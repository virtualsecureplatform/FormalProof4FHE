module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionIndex

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionGroups
open WhirLookupLayout (Key unique count repetitions rows heights baseAt)
open WhirNativeTableLayout (readKey rotationKey switchingKey rotationUnique switchingUnique
  rotationSize switchingSize)
open WhirHonestNativeLookup (keys)
open WhirHonestNativeComparisons (br ks)
open WhirHonestRepetitions (group)
open Finset
noncomputable section

/-- Native groups have one challenge per distinct table. The first
occurrence order fixes both the challenge index and the start of the
corresponding interval of denominators. -/
structure Layout (xs : List Key) {m : ℕ} (key : Fin m → Key) (size : Fin m → ℕ) : Prop where
  groups : unique xs = List.ofFn key
  once : ∀ i, (key i).reps = 1
  height : ∀ i, (key i).table.length = size i

theorem rotation : Layout (keys br) rotationKey rotationSize :=
  ⟨rotationUnique,fun _ => rfl,fun _ => List.length_ofFn⟩

theorem switching : Layout (keys ks) switchingKey switchingSize :=
  ⟨switchingUnique,fun _ => rfl,fun _ => List.length_ofFn⟩

variable {xs : List Key} {m : ℕ} {key : Fin m → Key} {size : Fin m → ℕ}
  (h : Layout xs key size)

include h

theorem groups : (unique xs).length = m := by rw [h.groups,List.length_ofFn]

theorem once (g : WhirLookupLayout.Rep xs) : repetitions xs g = 1 := by
  rw [repetitions,readKey h.groups g (finCongr (groups h) g) rfl,h.once]

theorem draws : count xs = m := by
  simp only [count,once h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,groups h]

theorem slot (i : Fin (count xs)) : (group xs i).val = i.val := by
  obtain ⟨⟨g,j⟩,rfl⟩ := (finSigmaFinEquiv (n := repetitions xs)).surjective i
  have z : j.val = 0 := by have := once h g; omega
  rw [group,Equiv.symm_apply_apply,finSigmaFinEquiv_apply]
  simp only [once h,z,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,add_zero]

theorem rowInfo (i : Fin (count xs)) (g : Fin m) (same : i.val = g.val) :
    (rows xs i).start = baseAt size g ∧ List.ofFn (rows xs i).data = (key g).table := by
  have val : (group xs i).val = g.val := (slot h i).trans same
  have base : baseAt (heights xs) (group xs i) = baseAt size g := by
    let j := finCongr (groups h) (group xs i)
    have eq : g = j := Fin.ext val.symm
    rw [eq,baseAt,baseAt]
    apply sum_congr rfl
    intro k _
    rw [heights,← h.height,readKey h.groups _ (Fin.castLE j.isLt.le k) rfl]
  exact ⟨base,(List.ofFn_get _).trans (congrArg Key.table (readKey h.groups _ g val))⟩

theorem height (i : Fin (count xs)) : (rows xs i).rows = size (finCongr (draws h) i) := by
  have h' := congrArg List.length (rowInfo h i (finCongr (draws h) i) rfl).2
  rwa [List.length_ofFn,h.height] at h'

theorem contiguous (i : Fin (count xs)) :
    (rows xs i).start = baseAt (fun j => (rows xs j).rows) i := by
  rw [(rowInfo h i (finCongr (draws h) i) rfl).1,baseAt,baseAt]
  apply sum_congr rfl
  intro k _
  rw [height h]
  rfl

theorem span : (∑ i : Fin (count xs), (rows xs i).rows) = WhirLookupLayout.length xs := by
  refine Fintype.sum_equiv (finCongr ((draws h).trans (groups h).symm)) _ _ ?_
  intro i
  rw [height h,heights,readKey h.groups _ (finCongr (draws h) i) rfl,h.height]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionGroups
