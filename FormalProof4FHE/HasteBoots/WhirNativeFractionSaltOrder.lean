module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveVisible

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSaltOrder
open InputIndexedOracle MeasureTheory
open WhirDynamicScript (Salt Slot Reply coins)
open WhirDynamicFiber (iid)
open WhirDynamicSecurity (experiment)
open WhirConcreteV13ClassicalDomain (Raw session)
open WhirMultiObserve (Seen)
open WhirNativeFractionActivationGame (Schedule)
open scoped Classical
noncomputable section

variable {n : ℕ} (fit : n ≤ 2^64) (x : Raw n)
    (free : Fin n → Prop) (g : Schedule n)

/-- Extract the order in which fresh registrations would be reached.
The walk stops at a premature reveal, reads only fixed public tapes on
a probe and never consults a fresh salt to decide its own position. -/
def order : (Fin n → Prop) → Schedule n → List (Fin n)
  | _,.done => []
  | a,.external q k => order a (k (q.read x.2))
  | a,.probe i s q k => order a (k (q.read ((session fit x i).2 s)))
  | a,.reveal i q k =>
    if a i then [] else order a (k (q.read (session fit x i)))
  | a,.activate i _ k =>
    if a i then i :: order (fun j => a j ∧ i ≠ j) k else order a k

theorem available : (order fit x free g).Nodup ∧ ∀ i ∈ order fit x free g, free i := by
  induction g generalizing free with
  | done => exact ⟨.nil,by simp [order]⟩
  | external q k ih => exact ih _ free
  | probe i s q k ih => exact ih _ free
  | reveal i q k ih =>
    rw [order]
    split
    · exact ⟨.nil,by simp⟩
    · exact ih _ free
  | activate i h k ih =>
    rw [order]
    split
    next use =>
      obtain ⟨once,ok⟩ := ih (fun j => free j ∧ i ≠ j)
      refine ⟨List.nodup_cons.mpr ⟨fun m => (ok i m).2 rfl,once⟩,?_⟩
      intro j m
      rcases List.mem_cons.mp m with rfl|rest
      · exact use
      · exact (ok j rest).1
    next => exact ih free

/-- Every unused position is returned in increasing slot order. -/
def complete (l : List (Fin n)) :=
  l ++ (List.finRange n).filter (fun i => decide (i ∉ l))

theorem permutation (l : List (Fin n)) (ok : l.Nodup) :
    (complete l).Perm (List.finRange n) := by
  have once : (complete l).Nodup := by
    refine List.nodup_append.mpr ⟨ok,(List.nodup_finRange n).filter _,?_⟩
    rintro i hi j hj rfl
    exact (of_decide_eq_true (List.mem_filter.mp hj).2) hi
  apply (List.perm_ext_iff_of_nodup once (List.nodup_finRange n)).mpr
  intro i
  by_cases h : i ∈ l <;> simp [complete,h,List.mem_finRange]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSaltOrder
