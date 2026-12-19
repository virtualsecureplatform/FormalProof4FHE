module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuxView

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMultiTag

open WhirNativeFractionGroups (Layout rotation switching)
open WhirNativeTableLayout (rotationKey switchingKey rotationKeys switchingKeys
    rotationInjective switchingInjective rotationTag switchingTag readKey)
open WhirNativeFractionGateLocations (L R leftWidth rightWidth)
open WhirLookupLayout (Key requests repetitions slots assignment rep matched)
open WhirHonestRepetitions (group request assigned width)
open WhirHonestNativeLookup (brSizes ksSizes)
noncomputable section

variable {xs : List Key} {n m : ℕ} {key : Fin n → Key} {size : Fin n → ℕ}
    (h : Layout xs key size)

include h
theorem ordinal (i : Fin (slots xs)) : (request xs i).val = i.val := by
  have single (r : WhirLookupLayout.Req xs) : requests xs r = 1 :=
    (width xs r).trans (WhirNativeFractionGroups.once h _)
  obtain ⟨⟨r,j⟩,rfl⟩ := (finSigmaFinEquiv (n := requests xs)).surjective i
  have z : j.val = 0 := by have := single r; omega
  rw [request,Equiv.symm_apply_apply,finSigmaFinEquiv_apply]
  simp only [single,z,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one,add_zero]

theorem tag (f : Fin m → Fin n) (order : xs = List.ofFn (key ∘ f))
    (inj : Function.Injective key) (i : Fin (slots xs)) (j : Fin m) (same : i.val = j.val) :
    (assignment xs i).val = (f j).val := by
  rw [← WhirNativeFractionGroups.slot h,assigned]
  let g := rep xs (request xs i)
  have len := WhirNativeFractionGroups.groups h
  have eq : finCongr len g = f j := by
    apply inj
    rw [← readKey h.groups g _ rfl]
    unfold g
    rw [matched,readKey order (request xs i) j ((ordinal h i).trans same)]
    rfl
  exact congrArg Fin.val eq

omit h
def groupAt (rot : Bool) (i : ℕ) : ℕ :=
  if rot then (if i%9 < 4 then 0 else if i%9 < 8 then 1 else 2)
  else if i = 0 then 0 else if i < 6 then 1 else if i = 6 then 2 else if i < 12 then 3 else 4

theorem topGroup (i : Fin (slots L.keys)) :
    (assignment L.keys i).val = groupAt true i.val := by
  let j : Fin brSizes.length := ⟨i.val,i.isLt.trans_le leftWidth.le⟩
  refine (tag rotation rotationTag rotationKeys rotationInjective i j rfl).trans ?_
  change (rotationTag j).val = groupAt true j.val
  unfold rotationTag groupAt
  simp only [ite_true]
  split_ifs <;> rfl

theorem bottomGroup (i : Fin (slots R.keys)) :
    (assignment R.keys i).val = groupAt false i.val := by
  let j : Fin ksSizes.length := ⟨i.val,i.isLt.trans_le rightWidth.le⟩
  refine (tag switching switchingTag switchingKeys switchingInjective i j rfl).trans ?_
  change (switchingTag j).val = groupAt false j.val
  unfold switchingTag groupAt
  simp only [Bool.false_eq_true,ite_false]
  split_ifs <;> rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMultiTag
