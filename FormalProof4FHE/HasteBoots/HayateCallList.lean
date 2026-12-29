module
public import FormalProof4FHE.HasteBoots.HayateCalls

@[expose] public section
/-!
# The two projections of a single list of verifier inputs

The digest cache contains the answer at every non-challenge
call. Filtering the same list for challenges gives precisely the
record used to recover role names. Local steps add no inputs.
-/
namespace FormalProof4FHE.HasteBoots.HayateCallList

open InputIndexedOracle (World Input block)
open HayateXofReader (Verifier run old)
open HayateWire (Bounded contents)
open HayateByteDomain (D X left right marked)
open HayateDomains (challenge)
open HayateCalls (tape record)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 21000

def effective (xs : List Input) := xs.filter fun x => decide (challenge x)

theorem yes {x : Input} (xs : List Input) (h : challenge x) :
    effective (xs ++ [x]) = effective xs ++ [x] := by
  simp [effective,h]

theorem no {x : Input} (xs : List Input) (h : ¬ challenge x) :
    effective (xs ++ [x]) = effective xs := by
  simp [effective,h]

def Logged (w : World) (db : Cache) (xs : List Input) :=
  ∀ x ∈ xs, ¬ challenge x → db x = some (block w x 0 64)

theorem Logged.prior {w : World} {db : Cache} {xs ys : List Input}
    (h : Logged w db (xs ++ ys)) : Logged w db xs :=
  fun x hx => h x (List.mem_append.mpr (.inl hx))

variable {m : ℕ} {S : Type} (v : Verifier m S) (w : World) (s : S) (j : ℕ)

def asked : ℕ → List Input
  | 0 => []
  | i+1 => asked i ++ ((v.ask i (run v w s i)).map contents).toList

theorem recorded (q : Option (Bounded m)) :
    (record q).map (left m) = effective (q.map contents).toList := by
  cases q with
  | none => rfl
  | some a =>
    by_cases e : marked a
    · have h : challenge (contents a) := e
      simp [record,e,effective,h,left]
      rfl
    have h : ¬ challenge (contents a) := e
    simp [record,e,effective,h]

theorem names : (tape v w s j).map (left m) = effective (asked v w s j) := by
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [tape,asked,List.map_append,ih,recorded]
    exact (List.filter_append ..).symm

theorem occurs {x : Input} (h : x ∈ asked v w s j) :
    ∃ i < j, ∃ a, v.ask i (run v w s i) = some a ∧ contents a = x := by
  induction j with
  | zero => simp [asked] at h
  | succ i ih =>
    rw [asked,List.mem_append] at h
    rcases h with before|here
    · obtain ⟨k,hk,h⟩ := ih before
      exact ⟨k,by omega,h⟩
    refine ⟨i,by omega,?_⟩
    cases e : v.ask i (run v w s i) with
    | none => simp [e] at here
    | some a =>
      simp [e] at here
      exact ⟨a,rfl,here.symm⟩

theorem logged : Logged w (old v w s j) (asked v w s j) := by
  intro x hx no
  obtain ⟨i,h,a,e,rfl⟩ := occurs _ _ _ _ hx
  exact (HayateXofReader.available v w s j ⟨a,no⟩).mpr ⟨i,h,e⟩

end
end FormalProof4FHE.HasteBoots.HayateCallList
