module
public import FormalProof4FHE.HasteBoots.WhirWirePrelude

@[expose] public section
/-! Count observations inside successful wire checks, including repeated
requests. Each Merkle level contributes at least one parent hash. -/
namespace FormalProof4FHE.HasteBoots.WhirGroupBudget
noncomputable section
open InputIndexedOracle NativeTranscript
open WhirForkExecution (Check Passed next returned checked)
open WhirSharedMachine (shared)
open WhirProofProgram (leaves each level tree ensured)
open WhirMultiProof (Entry)
open NativeRootMessage (Digest)
open scoped Classical

variable {A B P : Type} {w : World} {log : List Observation}

/-- The two successful subprograms use disjoint portions of the log. -/
theorem parts {p : Check A} {f : A → Check B} {b : B}
    (ok : Passed w log (next p f) b) :
    ∃ a l r, Passed w l p a ∧ Passed w r (f a) b ∧ l.length + r.length ≤ log.length := by
  obtain ⟨a,left,right⟩ := WhirForkExecution.split ok
  refine ⟨a,_,_,⟨left.1,List.Sublist.refl _⟩,⟨right.1,List.Sublist.refl _⟩,?_⟩
  have h := ok.2.length_le
  simp only [next,OracleProgram.run_bind,ObservationReplay.run_bind,left.1,List.length_append] at h
  exact h

theorem hashed {x : Input} {d : Digest} (ok : Passed w log (WhirProofProgram.hash x) d) :
    1 ≤ log.length := ok.2.length_le

theorem leaf_count {encode : ℕ → P → Input} {opened : ℕ → P}
    {js : List ℕ} {ds : List Digest} (ok : Passed w log (leaves encode opened js) ds) :
    js.length ≤ log.length := by
  induction js generalizing ds log with
  | nil => simp
  | cons i js ih =>
    rw [leaves] at ok
    obtain ⟨_,_,_,one,rest,le⟩ := parts ok
    obtain ⟨_,tail,_⟩ := WhirForkExecution.split rest
    rw [List.length_cons,add_comm]
    exact (Nat.add_le_add (hashed one) (ih tail)).trans le

theorem path_count {root : Digest} {depth l : ℕ} {xs : List Entry} {aux : List Digest}
    (ok : Passed w log (tree root depth l xs aux) ()) :
    xs ≠ [] ∧ depth ≤ log.length := by
  induction depth generalizing xs aux l log with
  | zero =>
    rw [tree] at ok
    exact ⟨by rw [(ensured w ok).1.2]; simp,Nat.zero_le _⟩
  | succ depth ih =>
    rw [tree] at ok
    cases hg : WhirMultiProof.group xs aux with
    | none =>
      rw [hg] at ok
      exact (WhirProofProgram.rejected w ok).elim
    | some pair =>
      obtain ⟨gs,rest⟩ := pair
      rw [hg] at ok
      obtain ⟨ys,_,_,layer,tail,le⟩ := parts ok
      obtain ⟨ne,cost⟩ := ih tail
      cases gs with
      | nil =>
        rw [level] at layer
        exact (ne (returned layer).symm).elim
      | cons head more =>
        obtain ⟨i,p⟩ := head
        rw [level] at layer
        obtain ⟨_,one,_⟩ := WhirForkExecution.split layer
        refine ⟨?_,?_⟩
        · rintro rfl
          simp [WhirMultiProof.group] at hg
        · rw [add_comm]
          exact (Nat.add_le_add (hashed one) cost).trans le

theorem merkle {encode : ℕ → P → Input} {opened : ℕ → P}
    {root : Digest} {depth : ℕ} {js : List ℕ} {aux : List Digest}
    (ok : Passed w log (WhirProofProgram.verify encode opened root depth js aux) ()) :
    depth + 1 ≤ log.length := by
  obtain ⟨_,_,_,hashes,rest,le⟩ := parts ok
  obtain ⟨shape,path⟩ := ensured w rest
  have pos := List.length_pos_iff.mpr shape.2.1
  rw [add_comm]
  exact (Nat.add_le_add (pos.trans_le (leaf_count hashes)) (path_count path).2).trans le

theorem repeated {f : A → Check Unit} {xs : List A} {n : ℕ}
    (each_cost : ∀ i obs, Passed w obs (f i) () → n ≤ obs.length)
    (ok : Passed w log (each f xs) ()) : xs.length * n ≤ log.length := by
  induction xs generalizing log with
  | nil => simp
  | cons i xs ih =>
    rw [each] at ok
    obtain ⟨_,_,_,one,rest,le⟩ := parts ok
    rw [List.length_cons,Nat.succ_mul,add_comm]
    exact (Nat.add_le_add (each_cost i _ one) (ih rest)).trans le

open WhirLiftCache (Groups)
open WhirMainColumns (Columns)
open WhirMainChecks (group columns)
open WhirStageReader (Spec Message)
open WhirMainInner (Readers)

variable {g r p q bits fuel : ℕ} {G : Groups g r} {c : Columns G}
    {key : Input} {ctx root pr : Digest}

theorem group_count {i : Fin g} (ok : Passed w log (group G c key i) ()) :
    21 ≤ log.length := by
  obtain ⟨_,_,_,one,rest,le⟩ := parts ok
  exact (Nat.add_le_add (hashed one) (merkle (ensured w rest).2)).trans le

theorem column_count (ok : Passed w log (columns G c ctx root key) ()) :
    g * 21 + 20 ≤ log.length := by
  obtain ⟨_,_,_,all,mask,le⟩ := parts ok
  have bound := repeated (fun _ _ h => group_count h) all
  rw [List.length_finRange] at bound
  exact (Nat.add_le_add bound (merkle mask)).trans le

/-- Only the first round is needed. Every group uses a binding hash,
at least one leaf and 19 parent hashes. The mask also has a path. -/
theorem branch {S R : Type} {base : Readers S R q}
    {grind : bits = 17 ∨ bits = 18} {spec : Spec p r} {msg : Message spec}
    {data : WhirMainWire.Wire G}
    (ok : Passed w log (WhirMainWire.verify ctx fuel pr grind base spec msg G data) ()) :
    g * 21 + 20 ≤ log.length := by
  obtain ⟨_,first,_⟩ := WhirForkExecution.split ok
  obtain ⟨_,program⟩ := checked first
  obtain ⟨_,_,cont⟩ := WhirForkExecution.split program
  obtain ⟨_,batch,_⟩ := WhirForkExecution.split cont
  obtain ⟨_,cols,_⟩ := WhirForkExecution.split batch
  exact column_count cols

end
end FormalProof4FHE.HasteBoots.WhirGroupBudget
