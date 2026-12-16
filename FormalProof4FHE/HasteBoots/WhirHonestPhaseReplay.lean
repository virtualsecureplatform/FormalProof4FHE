module
public import FormalProof4FHE.HasteBoots.WhirHonestQuerySelector

@[expose] public section
/-! Replace intermediate oracle results by finite transcript data.
Reconstruction preserves all calls, in order, including failed paths. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPhaseReplay
open InputIndexedOracle NativeTranscript
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open WhirPreludeReplay (observe observed)
open WhirPreludeCases (tape)
open WhirHonestAdaptivePlan (value)
noncomputable section

abbrev Log := List Observation

def exec {A : Type} (p : Program A) (w : World) := (run p (shared w)).run

variable {A B C S T : Type}

def Records (p : Program A) (recorder : Program S) (decode : S → A) :=
  ∀ w, exec p w = ((decode (exec recorder w).1),(exec recorder w).2)

def collect (p : Program S) (f : S → Program T) : Program (S × T) :=
  OracleProgram.bind p fun s => OracleProgram.bind (f s) fun t => .pure (s,t)

private theorem step (p : Program A) (f : A → Program B) (w : World) :
    exec (OracleProgram.bind p f) w =
      let x := exec p w
      let y := exec (f x.1) w
      (y.1,x.2 ++ y.2) := by
  unfold exec
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]

private theorem ret (x : A) (w : World) :
    exec (OracleProgram.Program.pure x) w = (x,[]) := rfl

theorem mapped (p : Program S) (f : S → A) :
    Records (OracleProgram.bind p fun s => .pure (f s)) p f := by
  intro w
  simp only [step,ret,List.append_nil]

def log (p : Program A) : Program Log := observe p id
def replay (p : Program A) (xs : Log) := value p (tape xs)

theorem recorded (p : Program A) : Records p (log p) (replay p) := by
  intro w
  have h := (OracleProgram.run_replay p).replay (shared w) _
    (WhirPreludeCases.truthful ((OracleProgram.run_replay p).truthful (shared w)))
  unfold exec log replay value
  rw [observed]
  dsimp only [id]
  rw [h]
  rfl

theorem observed_log (p : Program A) (f : Log → B) :
    Records (observe p f) (log p) f := by
  intro w
  unfold exec log
  rw [observed,observed]
  rfl

theorem sequence {p : Program A} {r : Program S} {d : S → A} (front : Records p r d)
    {f : A → Program B} {g : S → Program T} {h : S → T → B}
    (back : ∀ s, Records (f (d s)) (g s) (h s)) :
    Records (OracleProgram.bind p f) (collect r g) (fun z => h z.1 z.2) := by
  intro w
  simp only [collect,step,ret,List.append_nil,front w,back _ w]

theorem continueWith {p : Program A} {r : Program S} {d : S → A} (front : Records p r d)
    {f : A → Program B} {g : S → Program C} (project : B → C)
    (back : ∀ s w, exec (g s) w = (project (exec (f (d s)) w).1,(exec (f (d s)) w).2))
    (w : World) :
    exec (OracleProgram.bind r g) w =
      (project (exec (OracleProgram.bind p f) w).1,(exec (OracleProgram.bind p f) w).2) := by
  simp only [step,front w,back _ w]

end
end FormalProof4FHE.HasteBoots.WhirHonestPhaseReplay
