module
public import FormalProof4FHE.HasteBoots.HayateFullSecurity

@[expose] public section
/-!
# Recovering the role addresses from the verifier's actual calls

Instrument the verifier by recording the challenge-side inputs
in order. The ordinary state and the cache of hash-side calls
are unchanged. The two schedules read consecutive portions of
this record. Unreached slots may have arbitrary default names.
-/
namespace FormalProof4FHE.HasteBoots.HayateCalls

open InputIndexedOracle (Input World)
open HayateByteDomain (D X left right marked)
open HayateXofReader (Verifier run old)
open HayateRoleHistory (Names)
open HayateWire (Bounded contents)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

abbrev State (n : ℕ) (S : Type) := S × List (D n)

variable {n : ℕ} {S : Type} (v : Verifier n S) (w : World) (s : S) (j : ℕ)

def record : Option (Bounded n) → List (D n)
  | none => []
  | some x => if h : marked x then [⟨x,h⟩] else []

def tape : ℕ → List (D n)
  | 0 => []
  | i+1 => tape i ++ record (v.ask i (run v w s i))

def track : Verifier n (State n S) where
  ask i x := v.ask i x.1
  advance i x a := (v.advance i x.1 a,x.2 ++ record (v.ask i x.1))

theorem actual : run (track v) w (s,[]) j = (run v w s j,tape v w s j) := by
  induction j with
  | zero => rfl
  | succ i ih => rw [run,ih,run,tape]; rfl

theorem contains (d : D n) :
    d ∈ tape v w s j ↔ ∃ i < j, v.ask i (run v w s i) = some d.val := by
  induction j with
  | zero => simp [tape]
  | succ i ih =>
    have seen : d ∈ record (v.ask i (run v w s i)) ↔ v.ask i (run v w s i) = some d.val := by
      cases v.ask i (run v w s i) with
      | none => simp [record]
      | some x =>
        by_cases h : marked x
        · simp only [record,dite_eq_left h,List.mem_singleton,Option.some.injEq]
          exact ⟨fun eq => (congrArg Subtype.val eq).symm,fun eq => Subtype.ext eq.symm⟩
        have no : x ≠ d.val := fun eq => h (eq.symm ▸ d.property)
        simp [record,h,no]
    rw [tape,List.mem_append,ih,seen]
    exact ⟨by
      rintro (⟨k,h,e⟩|e)
      · exact ⟨k,by omega,e⟩
      exact ⟨i,by omega,e⟩,
      by
        rintro ⟨k,h,e⟩
        by_cases eq : k = i
        · exact .inr (eq ▸ e)
        exact .inl ⟨k,by omega,e⟩⟩

theorem unchanged : old (track v) w (s,[]) j = old v w s j := by
  funext x
  have one : ∀ d, old (track v) w (s,[]) j x = some d → old v w s j x = some d := by
    intro d h
    obtain ⟨no,rfl,i,lt,a,e,rfl⟩ := HayateXofReader.no_other _ _ _ _ h
    rw [actual] at e
    exact (HayateXofReader.available v w s j ⟨a,no⟩).mpr ⟨i,lt,e⟩
  have two : ∀ d, old v w s j x = some d → old (track v) w (s,[]) j x = some d := by
    intro d h
    obtain ⟨no,rfl,i,lt,a,e,rfl⟩ := HayateXofReader.no_other _ _ _ _ h
    apply (HayateXofReader.available (track v) w (s,[]) j ⟨a,no⟩).mpr
    exact ⟨i,lt,by rw [actual]; exact e⟩
  cases h : old (track v) w (s,[]) j x with
  | some d => exact (one d h).symm
  | none =>
    cases e : old v w s j x with
    | none => rfl
    | some d => exact h.symm.trans (two d e)

def names (domain : 34 ≤ n) (o : ℕ) (bs : List Bool) : Names n (State n S) bs :=
  fun z i => z.2[o+i.val]?.getD (Classical.choice (HayateByteDomain.populated domain))

theorem segments (domain : 34 ≤ n) (a b : List Bool) (z : State n S)
    (len : z.2.length = a.length+b.length) :
    List.ofFn (left n ∘ names domain 0 a z) ++ List.ofFn (left n ∘ names domain a.length b z) =
      z.2.map (left n) := by
  apply List.ext_getElem
  · simp [len]
  intro i h g
  rw [List.getElem_map]
  simp only [List.length_map] at g
  by_cases ha : i < a.length
  · rw [List.getElem_append_left (by simpa using ha),List.getElem_ofFn]
    simp [names,List.getElem?_eq_getElem g]
  rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt ha),List.getElem_ofFn]
  simp [names,Nat.add_sub_of_le (Nat.le_of_not_lt ha),List.getElem?_eq_getElem g]

end
end FormalProof4FHE.HasteBoots.HayateCalls
