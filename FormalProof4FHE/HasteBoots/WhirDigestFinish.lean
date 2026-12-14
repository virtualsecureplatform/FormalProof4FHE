module
public import FormalProof4FHE.HasteBoots.WhirLoggedColumns

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDigestFinish
open InputIndexedOracle NativeTranscript OracleProgram
open WhirMultiProof (Cache)
open WhirSharedMachine (shared view history seen)
open WhirMerkleCache (keys cache mem_keys)
open WhirLoggedColumns (logged Agree relevant Complete)
open WhirPreludeCases (filled tape)
open WhirLookupRegistration (monitor monitored)
open scoped Classical
noncomputable section

def full (obs : List Observation) (x : Input) :=
  ∃ bs, Observation.output x 0 bs ∈ obs.map view ∧ bs.length = 64

/-- One additional hash per distinct relevant key lacking a full response. -/
def missing (obs : List Observation) :=
  (keys obs).dedup.filter fun x => decide (relevant x ∧ ¬ full obs x)

theorem count (obs : List Observation) : (missing obs).length ≤ obs.length :=
  (List.length_filter_le _ _).trans ((List.dedup_sublist _).length_le.trans (List.length_filterMap_le _ _))

theorem empty_iff (obs : List Observation) : missing obs = [] ↔ Complete obs := by
  simp only [missing,List.filter_eq_nil_iff,List.mem_dedup]
  constructor
  · intro h x mem rel
    by_contra no
    exact h x mem (decide_eq_true ⟨rel,no⟩)
  · intro h x mem eq
    have ok : relevant x ∧ ¬ full obs x := of_decide_eq_true eq
    exact ok.2 (h x mem ok.1)

def fetch : List Input → Cache → Program Cache
  | [], old => .pure old
  | x :: xs, old => .hash x fun d => fetch xs (Function.update old x (some d))

def completed (w : World) (xs : List Input) (old : Cache) : Cache := fun x =>
  if x ∈ xs then some (block w x 0 64) else old x

def entry (w : World) (x : Input) := Observation.hash x (bytes w x 0 64)

theorem fetch_eq (w : World) (xs : List Input) (old : Cache) :
    (run (fetch xs old) (shared w)).run = (completed w xs old,xs.map (entry w)) := by
  induction xs generalizing old with
  | nil =>
    have h : completed w [] old = old := by funext x; simp [completed]
    rw [h]
    rfl
  | cons x xs ih =>
    have h : completed w (x :: xs) old =
        completed w xs (Function.update old x (some (block w x 0 64))) := by
      funext y
      by_cases eq : y = x
      · subst y; simp [completed]
      · simp [completed,eq]
    rw [h]
    change ((run (fetch xs (Function.update old x (some (block w x 0 64)))) (shared w)).run.1,
      entry w x :: (run (fetch xs (Function.update old x (some (block w x 0 64)))) (shared w)).run.2) = _
    rw [ih]
    rfl

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)

theorem agreement (w : World) :
    let obs := (history step q start w).2
    Agree (completed w (missing obs) (logged obs)) (cache step start q w) := by
  intro obs x rel
  by_cases mem : x ∈ keys obs
  · have yes := (mem_keys _ _).mp mem
    change (history step q start w).2.any (WhirSharedMachine.exposed x) = true at yes
    simp only [completed,cache,seen,yes,↓reduceIte]
    split
    · rfl
    rename_i miss
    have ok : full obs x := by
      by_contra no
      exact miss (List.mem_filter.mpr ⟨List.mem_dedup.mpr mem,decide_eq_true ⟨rel,no⟩⟩)
    obtain ⟨bs,found,len⟩ := ok
    have truth := WhirMerkleCache.truthful_view step start q w
    have copy := ObservationReplay.agrees_of_same _ _ _ truth (filled truth)
    have a := truth _ found
    have b := copy _ found
    simp only [ObservationReplay.Matches,len,bytes] at a b
    rw [logged,ite_eq_left mem]
    exact congrArg some (List.ofFn_injective (b.trans a.symm))
  · have no : ¬ (history step q start w).2.any (WhirSharedMachine.exposed x) = true :=
      mt (mem_keys _ _).mpr mem
    simp [completed,missing,mem,logged,cache,seen,no]

variable {A : Type} (f : S ⊕ R → Cache → A)

def finish : Program A :=
  bind (monitor (OracleMachine.take step q start) (fun obs res => (res,obs))) fun h =>
  bind (fetch (missing h.2) (logged h.2)) fun old => .pure (f h.1 old)

theorem exact_run (w : World) :
    let h := history step q start w
    (run (finish step start q f) (shared w)).run =
      (f h.1 (completed w (missing h.2) (logged h.2)),h.2 ++ (missing h.2).map (entry w)) := by
  intro h
  rw [finish,OracleProgram.run_bind,ObservationReplay.run_bind,monitored]
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,fetch_eq,List.append_nil,
    show ∀ a : A, (run (.pure a) (shared w)).run = (a,[]) from fun _ => rfl]
  rfl

theorem length (w : World) :
    (run (finish step start q f) (shared w)).run.2.length ≤ 2*q := by
  have h := exact_run step start q f w
  dsimp only at h
  rw [h,List.length_append,List.length_map,two_mul]
  have cap : (history step q start w).2.length ≤ q :=
    OracleMachineExposure.log_length_le step q start (shared w)
  exact Nat.add_le_add cap ((count _).trans cap)

end
end FormalProof4FHE.HasteBoots.WhirDigestFinish
