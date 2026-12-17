module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteReplay

@[expose] public section
/-! Count hash calls in a verifier multiproof by level, including partial paths. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteTree
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirMultiProof (Entry Group group)
open WhirProofProgram (ensure each leaves level tree verify)
open WhirForkExecution (Check next)
open WhirHonestStageRisk (seqCost)
open NativeBabyBearLookupLogBudget (Entries)
noncomputable section

variable {A B : Type} (w : World)

theorem weaken {p : Check A} {n m : ℕ} (h : Entries p w n) (le : n ≤ m) : Entries p w m :=
  Nat.le_trans h le

theorem guardCost {cond : Prop} [Decidable cond] {p : Check A} {n : ℕ}
    (h : Entries p w n) : Entries (ensure cond p) w n := by
  unfold ensure
  split
  · exact h
  · exact Entries.pure _ _ _

theorem following {p : Check A} {f : A → Check B} {u v : ℕ}
    (h : Entries p w u)
    (g : ∀ x, (OracleProgram.run p w).run.1 = some x → Entries (f x) w v) :
    Entries (next p f) w (u+v) := by
  unfold next
  apply Entries.bind _ _ _ _ _ h
  cases eq : (OracleProgram.run p w).run.1 with
  | none => exact Entries.pure _ _ _
  | some x => exact g x eq

theorem eachCost (f : A → Check Unit) (xs : List A) (n : ℕ) (h : ∀ x, Entries (f x) w n) :
    Entries (each f xs) w (xs.length*n) := by
  induction xs with
  | nil => exact Entries.pure _ _ _
  | cons x xs ih =>
    rw [each,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact seqCost w (h x) fun _ => ih

theorem grouped {xs : List Entry} {aux rest : List Digest} {gs : List Group}
    (ok : group xs aux = some (gs,rest)) : gs.length ≤ xs.length := by
  induction xs,aux using group.induct generalizing gs rest with
  | case1 => simp [group] at ok; simp [← ok.1]
  | case2 => simp [group] at ok
  | case3 x s ss => simp [group] at ok; simp [← ok.1]
  | case4 x y xs aux pair ih =>
    rw [group.eq_def] at ok
    simp only [ite_eq_left pair] at ok
    obtain ⟨⟨tail,left⟩,run,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact Nat.succ_le_succ (Nat.le_succ_of_le (ih run))
  | case5 x y xs ne => simp [group,ne] at ok
  | case6 x y xs ne s ss ih =>
    rw [group,ite_eq_right ne] at ok
    obtain ⟨⟨tail,left⟩,run,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact Nat.succ_le_succ (ih run)

theorem levelCost (l : ℕ) (gs : List Group) :
    Entries (level l gs) w gs.length ∧
    ∀ ys, (OracleProgram.run (level l gs) w).run.1 = some ys → ys.length = gs.length := by
  induction gs with
  | nil =>
    rw [level]
    exact ⟨Entries.pure _ _ _,fun ys h => by cases Option.some.inj h; rfl⟩
  | cons g gs ih =>
    obtain ⟨i,p⟩ := g
    rw [level,List.length_cons,Nat.add_comm]
    constructor
    · apply seqCost (u := 1) w (by exact le_rfl)
      intro
      exact seqCost (v := 0) w ih.1 fun _ => Entries.pure _ _ _
    · intro ys h
      simp only [next,WhirProofProgram.hash,OracleProgram.run,OracleProgram.run_bind,
        ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure] at h
      cases eq : (OracleProgram.run (level l gs) w).run.1 with
      | none => rw [eq] at h; cases h
      | some ts =>
        rw [eq] at h
        cases Option.some.inj h
        rw [List.length_cons,ih.2 ts eq,Nat.add_comm]

theorem treeCost (root : Digest) (depth l : ℕ) (xs : List Entry) (aux : List Digest) :
    Entries (tree root depth l xs aux) w (depth*xs.length) := by
  induction depth generalizing l xs aux with
  | zero => rw [tree]; exact guardCost w (Entries.pure _ _ _)
  | succ depth ih =>
    rw [tree,Nat.succ_mul,Nat.add_comm (depth*xs.length)]
    cases eq : group xs aux with
    | none => exact Entries.pure _ _ _
    | some r =>
      obtain ⟨gs,rest⟩ := r
      have le := grouped eq
      have h := levelCost w (l+1) gs
      apply following w (weaken w h.1 le)
      intro ys run
      apply weaken w (ih _ _ _)
      exact Nat.mul_le_mul_left _ ((h.2 ys run).le.trans le)

variable (enc : ℕ → A → Input) (opened : ℕ → A) (js : List ℕ)

theorem leavesCost : Entries (leaves enc opened js) w js.length := by
  induction js with
  | nil => exact Entries.pure _ _ _
  | cons i js ih =>
    rw [leaves,List.length_cons,Nat.add_comm]
    apply seqCost (u := 1) w (by exact le_rfl)
    intro
    exact seqCost (v := 0) w ih fun _ => Entries.pure _ _ _

theorem verifyCost (root : Digest) (depth : ℕ) (path : List Digest) :
    Entries (verify enc opened root depth js path) w ((depth+1)*js.length) := by
  rw [Nat.succ_mul,Nat.add_comm]
  apply seqCost w (leavesCost w enc opened js)
  intro ds
  apply guardCost
  apply weaken w (treeCost _ _ _ _ _ _)
  rw [List.length_zip]
  exact Nat.mul_le_mul_left _ (min_le_left _ _)

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteTree
