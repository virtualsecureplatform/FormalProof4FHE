module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPrivateView

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPrivateCut
open OracleSpec OracleComp MeasureTheory
open CanonicalCoefficientVector (program cons value)
open CanonicalByteSampler (byteCount)
open CanonicalByteMask (Bytes)
open scoped Classical
noncomputable section

variable {p a b : ℕ} (fuel : ℕ)

open WhirNativeFractionPrivateView (Trace view cat pushCat pushView)

/-- A call for b+a fields reads the a-field prefix first. The second
trace can be arbitrary on prefix failure, since cat discards it. -/
theorem cut (r : CanonicalCoefficientVector.Result p (b+a))
    (seen : r ∈ support (program p fuel (b+a))) :
    ∃ x ∈ support (program p fuel a), ∃ y ∈ support (program p fuel b),
      view r = cat (view x) (view y) := by
  induction a with
  | zero =>
    refine ⟨⟨some Fin.elim0,[],[]⟩,by simp [program],r,seen,?_⟩
    rcases r with ⟨(_|v),l,c⟩ <;> simp [cat,view]
  | succ n ih =>
    simp only [Nat.add_succ,program,support_bind,Set.mem_iUnion] at seen
    obtain ⟨head,hit,branch⟩ := seen
    cases tag : head.1 with
    | none =>
      simp only [tag,support_pure,Set.mem_singleton_iff] at branch
      subst r
      obtain ⟨y,supported⟩ := support_nonempty (program p fuel b)
      refine ⟨⟨none,[],head.2⟩,?_,y,supported,rfl⟩
      simp only [program,support_bind,Set.mem_iUnion]
      exact ⟨head,hit,by simp [tag]⟩
    | some raw =>
      simp only [tag,support_map,Set.mem_image] at branch
      obtain ⟨tail,ht,rfl⟩ := branch
      obtain ⟨x,left,y,right,eq⟩ := ih tail ht
      refine ⟨cons raw head.2 x,?_,y,right,?_⟩
      · simp only [program,support_bind,Set.mem_iUnion]
        refine ⟨head,hit,?_⟩
        simp only [tag,support_map,Set.mem_image]
        exact ⟨x,left,rfl⟩
      · rw [pushView,pushView,eq,pushCat]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPrivateCut
