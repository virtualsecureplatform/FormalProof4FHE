module
public import FormalProof4FHE.HasteBoots.WhirAttemptReceipt
public import FormalProof4FHE.HasteBoots.WhirScalarPool

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHistoryView
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript
open WhirSharedMachine (shared history)
open WhirTotalView (view ready bad)
open WhirPriorScalars (View Ready stop Request)
open ObservationReplay (Agrees)
open scoped Classical
noncomputable section

def Consistent (log : List Observation) (u : World) := u ∉ bad ∧ Agrees (shared u) log

def replay (log : List Observation) : World :=
  if h : ∃ v, Consistent log v then h.choose else fun _ => 0

theorem agrees {u : World} {log : List Observation} (h : Consistent log u) :
    Consistent log (replay log) := by
  have ex : ∃ v, Consistent log v := ⟨_,h⟩
  rw [replay,dite_eq_left ex]
  exact ex.choose_spec

theorem actual {S A : Type} (step : S → OracleMachine.Command S A) (start : S)
    (i : ℕ) {u : World} (good : u ∉ bad) :
    Consistent (history step i start u).2 u :=
  ⟨good,(OracleProgram.run_replay (OracleMachine.take step i start)).truthful (shared u)⟩

variable {r : ℕ} (pr : Digest) (key : Input) (plan : Fin r → Request) (log : List Observation)

def Visible (u : World) :=
  ∀ v, Consistent log v → view pr key plan v = view pr key plan u

def Recorded (u : World) :=
  ∀ i, stop pr (plan i) ≤ key.length →
    ∃ post z, WhirGamma.completed pr (plan i).tag (key.take (plan i).pos) post z (shared u) log

theorem visible {u : World} (good : u ∉ bad) (h : Recorded pr key plan log u) :
    Visible pr key plan log u := by
  intro v hv
  have hit : Ready pr key plan u (view pr key plan v) := by
    intro i
    have earlier := ready pr key plan v hv.1 i
    split
    next le =>
      obtain ⟨post,z,f,st,done,eq,sub⟩ := h i le
      let p := TypedFieldRequest.extension NativeFields.goldilocksModulus 4 7 f
        ⟨key.take (plan i).pos,pr⟩ .scalar (plan i).tag 1
      have same := (OracleProgram.run_replay p).replay (shared u) (shared v)
        (fun o ho => hv.2 o (sub o ho))
      let slot : Fin 1 → Request := fun _ => plan i
      have value : Ready pr key slot v (fun _ => z) := by
        intro j
        change if stop pr (plan i) ≤ key.length then _ else _
        rw [ite_eq_left le]
        exact ⟨f,st,_,(congrArg Prod.fst same).trans done,eq⟩
      have other : Ready pr key slot v (fun _ => view pr key plan v i) := fun _ => earlier
      have result := congrFun (WhirBlockAccess.unique other value) 0
      change view pr key plan v i = z at result
      rw [result]
      exact ⟨f,st,_,done,eq⟩
    next le =>
      rwa [ite_eq_right le] at earlier
  exact WhirBlockAccess.unique hit (ready _ _ _ _ good)

/-- Every finite plan stabilizes on the auxiliary observations. The bound
may depend on the world and the plan, including the rejection counts. -/
theorem pooled {u : World} (good : u ∉ bad) :
    ∀ᶠ m in Filter.atTop, Visible pr key plan (WhirCompletion.pool m u) u := by
  have each (i : Fin r) : ∀ᶠ m in Filter.atTop, ∀ v,
      Consistent (WhirCompletion.pool m u) v →
      if stop pr (plan i) ≤ key.length then
        WhirRowSearch.sampled pr (plan i).tag (key.take (plan i).pos) (shared v)
          (view pr key plan u i)
      else view pr key plan u i = 0 := by
    have h := ready pr key plan u good i
    split at h
    next le =>
      filter_upwards [WhirScalarPool.sampled_again _ _ _ h] with m hm
      intro v hv
      rw [ite_eq_left le]
      exact hm v hv.2
    next lt =>
      exact Filter.Eventually.of_forall fun _ _ _ => by rw [ite_eq_right lt]; exact h
  filter_upwards [Filter.eventually_all.mpr each] with m hm
  intro v hv
  exact WhirBlockAccess.unique (ready _ _ _ _ hv.1) (fun i => hm i v hv)

end
end FormalProof4FHE.HasteBoots.WhirHistoryView
