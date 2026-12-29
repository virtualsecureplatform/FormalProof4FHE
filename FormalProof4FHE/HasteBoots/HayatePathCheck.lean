module
public import FormalProof4FHE.HasteBoots.HayateChain
public import FormalProof4FHE.HasteBoots.HayateRecording

@[expose] public section
/-!
# Rechecking expanded paths as a nonadaptive oracle log

An opening contains a path precisely at the specified coordinates.
Domain checks prevent extra unconstrained proof material. After the
grammar check, the verifier rechecks the concatenated query log.
-/
namespace FormalProof4FHE.HasteBoots.HayatePathCheck

open NativeRootMessage (Digest)
open InputIndexedOracle (Input)
open HayateChain (Entries Path Parser Follows present)
open HayateDatabase (cache atKey)
open OracleComp OracleSpec Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

abbrev Proof (X : Type) (l k : ℕ) := Fin l → Option (Path X k)

structure Format (X M S C : Type) (l : ℕ) where
  parse : Parser S X M
  root : C → Fin l → Digest
  state : C → Fin l → S

variable {X M S C : Type} {l k : ℕ}

def opening (Q : Finset (Fin l)) (td : Proof X l k) : Proof X l k :=
  fun i => if i ∈ Q then td i else none

def queries (p : Option (Path X k)) : QueryLog (X →ₒ Digest) :=
  match p with
  | none => []
  | some a => a.list.map (fun z => ⟨z.1,z.2⟩)

theorem queries_le (p : Option (Path X k)) : (queries p).length ≤ k := by
  cases p with
  | none => simp [queries]
  | some a => simpa [queries] using a.limit

def collect (pf : Proof X l k) (indices : List (Fin l)) :=
  indices.flatMap (fun i => queries (pf i))

theorem count (pf : Proof X l k) (indices : List (Fin l)) :
    (collect pf indices).length ≤ indices.length * k := by
  induction indices with
  | nil => simp [collect]
  | cons i xs ih =>
    rw [collect,List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (queries_le _)

namespace Format

variable (a : Format X M S C l) (cm : C) (ans : PartialVec l M) (pf : Proof X l k)

def shape := ∀ i, (ans i = none ∧ pf i = none) ∨
  ∃ m p, ans i = some m ∧ pf i = some p ∧ Follows a.parse (a.state cm i) (a.root cm i) m p.list

def log := if a.shape cm ans pf then some (collect pf ans.dom.toList) else none

theorem length {L : QueryLog (X →ₒ Digest)} (h : a.log cm ans pf = some L) :
    L.length ≤ ans.dom.card * k := by
  unfold log at h
  split at h
  · rw [← Option.some.inj h]
    simpa using count pf ans.dom.toList
  contradiction

/-- The security games quantify over arbitrary commitments. The
    nonadaptive check is independent of the honest commit algorithm. -/
abbrev Commit (X M C : Type) (l k : ℕ) :=
  (Fin l → M) → OracleComp (unifSpec + (X →ₒ Digest)) (C × Proof X l k)

variable (commit : Commit X M C l k)

def scheme : DetVectorCommitment X Digest M C (Proof X l k) (Proof X l k) l where
  commit := commit
  opening := opening
  check c v p := (a.log c v p).elim (pure false) QueryLog.recheck

def checker : (a.scheme commit).toVectorCommitment.NonadaptiveCheck where
  log := a.log
  check_eq _ _ _ := rfl
  qVC n := n*k
  qVC_mono _ _ h := Nat.mul_le_mul_right k h
  length_le _ _ _ _ h := a.length _ _ _ h

variable (enc : X ↪ Input) (D : Database X Digest)

def accepted := ∀ i, (ans i = none ∧ pf i = none) ∨
  ∃ m p, ans i = some m ∧ pf i = some p ∧
    Follows a.parse (a.state cm i) (a.root cm i) m p.list ∧ present enc (cache enc D) p.list

theorem exact_check : (a.checker commit).checkOn D cm ans pf = true ↔
    a.accepted cm ans pf enc D := by
  change (a.log cm ans pf).elim false (QueryLog.agreesWith (.ofFn D)) = true ↔ _
  unfold log
  split
  · next shape =>
      rw [Option.elim_some,QueryLog.agreesWith_eq_true_iff]
      constructor
      · intro ok i
        rcases shape i with missing|⟨m,p,value,path,grammar⟩
        · exact Or.inl missing
        refine Or.inr ⟨m,p,value,path,grammar,?_⟩
        intro z hz
        rw [atKey]
        apply ok ⟨z.1,z.2⟩
        apply List.mem_flatMap.mpr
        refine ⟨i,?_,?_⟩
        · simp [value]
        rw [path,queries]
        exact List.mem_map.mpr ⟨z,hz,rfl⟩
      intro ok z hz
      obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp hz
      rcases ok i with ⟨noneAt,_⟩|⟨m,p,_,path,_,cells⟩
      · simp [noneAt] at hi
      rw [path,queries] at hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact (atKey enc D w.1).symm.trans (cells _ hw)
  next no =>
    constructor
    · intro h
      contradiction
    intro ok
    apply (no ?_).elim
    intro i
    rcases ok i with empty|⟨m,p,value,path,grammar,_⟩
    · exact Or.inl empty
    exact Or.inr ⟨m,p,value,path,grammar⟩

end Format
end
end FormalProof4FHE.HasteBoots.HayatePathCheck
