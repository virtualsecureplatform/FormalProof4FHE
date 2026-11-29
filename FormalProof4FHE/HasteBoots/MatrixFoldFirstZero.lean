module
public import FormalProof4FHE.HasteBoots.PackedSumcheckSubclaim
@[expose] public section

/-! Deterministic first-zero witnesses for the original ordered matrix fold.
A cut retains its actual tail query and intermediate table. Later matrices
are absent from the prefix-dependence theorem; no sampling law is assumed. -/
namespace FormalProof4FHE.HasteBoots.MatrixFoldFirstZero
open PackedSumcheckSubclaim (Query)
variable {F : Type} [Field F] {b : ℕ}
noncomputable section

inductive At : {n : ℕ} → Query F b n → (MatrixFold.Cube n → Fin b → F) →
    ℕ → {remaining : ℕ} → Query F b remaining → (MatrixFold.Cube remaining → Fin b → F) → Prop
  | here {n : ℕ} (query : Query F b n) (table : MatrixFold.Cube n → Fin b → F) : At query table 0 query table
  | next {n i remaining : ℕ} (pair : MatrixFold.Pair (F := F) (Lane := Fin b)) (tail : Query F b n)
      (table : MatrixFold.Cube (n+1) → Fin b → F) (rest : Query F b remaining)
      (residual : MatrixFold.Cube remaining → Fin b → F)
      (earlier : At tail (MatrixFold.foldFirst pair table) i rest residual) :
      At (.cons pair tail) table (i+1) rest residual

theorem arity {n i remaining : ℕ} {query : Query F b n} {table : MatrixFold.Cube n → Fin b → F}
    {rest : Query F b remaining} {residual : MatrixFold.Cube remaining → Fin b → F}
    (cut : At query table i rest residual) : i+remaining = n := by
  induction cut with
  | here => omega
  | next pair tail table rest residual earlier ih => omega

theorem tail_list {n i remaining : ℕ} {query : Query F b n} {table : MatrixFold.Cube n → Fin b → F}
    {rest : Query F b remaining} {residual : MatrixFold.Cube remaining → Fin b → F}
    (cut : At query table i rest residual) : rest.toList = query.toList.drop i := by
  induction cut with
  | here => rfl
  | next pair tail table rest residual earlier ih => simpa only [Query.toList,List.drop_succ_cons] using ih

theorem fold {n i remaining : ℕ} {query : Query F b n} {table : MatrixFold.Cube n → Fin b → F}
    {rest : Query F b remaining} {residual : MatrixFold.Cube remaining → Fin b → F}
    (cut : At query table i rest residual) : rest.fold residual = query.fold table := by
  induction cut with
  | here => rfl
  | next pair tail table rest residual earlier ih => exact ih

theorem current {n i remaining : ℕ} {query : Query F b n} {table : MatrixFold.Cube n → Fin b → F}
    {pair : MatrixFold.Pair (F := F) (Lane := Fin b)} {tail : Query F b remaining}
    {residual : MatrixFold.Cube (remaining+1) → Fin b → F}
    (cut : At query table i (.cons pair tail) residual) : query.toList[i]? = some pair := by
  have selected := congrArg (fun entries => entries[0]?) (tail_list cut)
  simpa only [Query.toList,List.getElem?_cons_zero,List.getElem?_drop,Nat.add_zero] using selected.symm

theorem table_eq {n i remaining : ℕ} {query other : Query F b n}
    {table otherTable : MatrixFold.Cube n → Fin b → F} {rest otherRest : Query F b remaining}
    {residual otherResidual : MatrixFold.Cube remaining → Fin b → F}
    (left : At query table i rest residual) (right : At other otherTable i otherRest otherResidual)
    (sameTable : table = otherTable) (samePrefix : query.toList.take i = other.toList.take i) : residual = otherResidual := by
  cases sameTable
  induction left with
  | here query table => cases right; rfl
  | next pair tail table rest residual earlier ih =>
    cases right with
    | next otherPair otherTail _ otherRest otherResidual otherEarlier =>
      simp only [Query.toList,List.take_succ_cons,List.cons.injEq] at samePrefix
      obtain ⟨equal,tailEqual⟩ := samePrefix
      cases equal
      exact ih tailEqual otherEarlier

theorem table_heq {n i remaining otherRemaining : ℕ} {query other : Query F b n}
    {table otherTable : MatrixFold.Cube n → Fin b → F} {rest : Query F b remaining} {otherRest : Query F b otherRemaining}
    {residual : MatrixFold.Cube remaining → Fin b → F} {otherResidual : MatrixFold.Cube otherRemaining → Fin b → F}
    (left : At query table i rest residual) (right : At other otherTable i otherRest otherResidual)
    (sameTable : table = otherTable) (samePrefix : query.toList.take i = other.toList.take i) : HEq residual otherResidual := by
  have count : remaining = otherRemaining := by have := arity left; have := arity right; omega
  have transfer (m k : ℕ) (equal : m = k) (rest : Query F b m) (otherRest : Query F b k)
      (residual : MatrixFold.Cube m → Fin b → F) (otherResidual : MatrixFold.Cube k → Fin b → F)
      (left : At query table i rest residual) (right : At other otherTable i otherRest otherResidual) : HEq residual otherResidual := by
    cases equal
    exact heq_of_eq (table_eq left right sameTable samePrefix)
  exact transfer _ _ count rest otherRest residual otherResidual left right

theorem stopped {n : ℕ} (query : Query F b n) (table : MatrixFold.Cube n → Fin b → F)
    (nonzero : table ≠ 0) (zero : query.fold table = 0) :
    ∃ (index remaining : ℕ) (pair : MatrixFold.Pair (F := F) (Lane := Fin b)) (tail : Query F b remaining)
      (residual : MatrixFold.Cube (remaining+1) → Fin b → F),
      At query table index (.cons pair tail) residual ∧ residual ≠ 0 ∧ MatrixFold.foldFirst pair residual = 0 := by
  induction query with
  | nil =>
    apply False.elim
    apply nonzero
    funext cell
    cases cell
    exact zero
  | cons pair tail ih =>
    by_cases killed : MatrixFold.foldFirst pair table = 0
    · exact ⟨0,_,pair,tail,table,.here _ _,nonzero,killed⟩
    · obtain ⟨index,remaining,selected,rest,residual,cut,nonzero,killed⟩ := ih (MatrixFold.foldFirst pair table) killed zero
      exact ⟨index+1,remaining,selected,rest,residual,.next pair tail table _ _ cut,nonzero,killed⟩

end
end FormalProof4FHE.HasteBoots.MatrixFoldFirstZero
