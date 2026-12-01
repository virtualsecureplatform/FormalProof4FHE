module
public import FormalProof4FHE.HasteBoots.MatrixFoldFirstZero
public import FormalProof4FHE.HasteBoots.PackedLinear
@[expose] public section

/-! Select one false trusted relation from the original source family alone,
then retain its deterministic first-zero fold. Selection does not inspect
query matrices; all relations still share the one original query. -/
namespace FormalProof4FHE.HasteBoots.PackedLinearFirstZero
open PackedSumcheckSubclaim (Query)
open PackedLinear (Relation residual Holds)
variable {F Factor : Type} [Field F] {b n : ℕ}
open scoped Classical
noncomputable section

def select : List (Relation F Factor) → (Factor → MatrixFold.Cube n → Fin b → F) → Option (Relation F Factor)
  | [],_ => none
  | relation::rest,sources => if residual relation sources ≠ 0 then some relation else select rest sources

theorem selected (relations : List (Relation F Factor)) (sources : Factor → MatrixFold.Cube n → Fin b → F)
    (wrong : ¬ Holds relations sources) :
    ∃ relation, select relations sources = some relation ∧ relation ∈ relations ∧ residual relation sources ≠ 0 := by
  induction relations with
  | nil => exact False.elim (wrong (by simp [Holds]))
  | cons relation rest ih =>
    by_cases nonzero : residual relation sources ≠ 0
    · exact ⟨relation,by change (if residual relation sources ≠ 0 then some relation else select rest sources) = some relation; exact ite_eq_left nonzero,List.mem_cons_self,nonzero⟩
    · have tailWrong : ¬ Holds rest sources := by
        intro holds
        apply wrong
        intro candidate member
        rcases List.mem_cons.mp member with rfl | later
        · exact not_ne_iff.mp nonzero
        · exact holds candidate later
      obtain ⟨chosen,found,member,different⟩ := ih tailWrong
      exact ⟨chosen,by change (if residual relation sources ≠ 0 then some relation else select rest sources) = some chosen; rw [ite_eq_right nonzero]; exact found,List.mem_cons_of_mem _ member,different⟩

structure Stop (query : Query F b n) (relations : List (Relation F Factor))
    (sources : Factor → MatrixFold.Cube n → Fin b → F) where
  relation : Relation F Factor
  selected : select relations sources = some relation
  member : relation ∈ relations
  index : ℕ
  remaining : ℕ
  pair : MatrixFold.Pair (F := F) (Lane := Fin b)
  tail : Query F b remaining
  table : MatrixFold.Cube (remaining+1) → Fin b → F
  cut : MatrixFoldFirstZero.At query (residual relation sources) index (.cons pair tail) table
  nonzero : table ≠ 0
  zero : MatrixFold.foldFirst pair table = 0

theorem stopped (query : Query F b n) (relations : List (Relation F Factor))
    (sources : Factor → MatrixFold.Cube n → Fin b → F) (wrong : ¬ Holds relations sources)
    (passed : ∀ relation ∈ relations, query.fold (residual relation sources) = 0) : Nonempty (Stop query relations sources) := by
  obtain ⟨relation,chosen,member,nonzero⟩ := selected relations sources wrong
  obtain ⟨index,remaining,pair,tail,table,cut,nonzero,zero⟩ := MatrixFoldFirstZero.stopped query _ nonzero (passed relation member)
  exact ⟨⟨relation,chosen,member,index,remaining,pair,tail,table,cut,nonzero,zero⟩⟩

theorem index_lt {query : Query F b n} {relations : List (Relation F Factor)}
    {sources : Factor → MatrixFold.Cube n → Fin b → F} (stop : Stop query relations sources) : stop.index < n := by
  have := MatrixFoldFirstZero.arity stop.cut
  omega

theorem current {query : Query F b n} {relations : List (Relation F Factor)}
    {sources : Factor → MatrixFold.Cube n → Fin b → F} (stop : Stop query relations sources) :
    query.toList[stop.index]? = some stop.pair := MatrixFoldFirstZero.current stop.cut


theorem table_heq {query other : Query F b n} {relations : List (Relation F Factor)}
    {sources otherSources : Factor → MatrixFold.Cube n → Fin b → F}
    (left : Stop query relations sources) (right : Stop other relations otherSources)
    (sameSources : sources = otherSources) (sameIndex : left.index = right.index)
    (samePrefix : query.toList.take left.index = other.toList.take left.index) : HEq left.table right.table := by
  cases sameSources
  have relation : left.relation = right.relation := Option.some.inj (left.selected.symm.trans right.selected)
  have rightCut := right.cut
  rw [←relation,←sameIndex] at rightCut
  exact MatrixFoldFirstZero.table_heq left.cut rightCut rfl samePrefix

end
end FormalProof4FHE.HasteBoots.PackedLinearFirstZero
