module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSalt

@[expose] public section
/-! Encode the external oracle inputs, retaining the internal transcript and read offsets. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamEncoding
open InputIndexedOracle NativeTranscript
open OracleProgram (Program run)
open WhirHonestAdaptivePlan (value cost)
open WhirLifetimeSearch (path)
open WhirSharedMachine (shared)
open WhirHonestStreamCache (key keys)
noncomputable section

variable {X : Type} (f : Input → Input)

def rename : Program X → Program X
  | .pure a => .pure a
  | .start x t => .start (f x) (rename t)
  | .read x off n k => .read (f x) off n fun y => rename (k y)
  | .hash x k => .hash (f x) fun d => rename (k d)

def domain (w : World) : World
  | .inl (x,i) => w (.inl (f x,i))
  | .inr (x,i) => w (.inr (f x,i))

def label : Observation → Observation
  | .start x => .start (f x)
  | .output x off ys => .output (f x) off ys
  | .hash x d => .hash (f x) d

theorem execution (p : Program X) (w : World) :
    value (rename f p) w = value p (domain f w) ∧
    path (rename f p) w = (path p (domain f w)).map (label f) := by
  unfold path value
  induction p with
  | pure => exact ⟨rfl,rfl⟩
  | start x t ih =>
    rw [rename,run,run,ObservationReplay.run_bind,ObservationReplay.run_bind]
    exact ⟨ih.1,congrArg (List.cons (Observation.start (f x))) ih.2⟩
  | read x off n k ih =>
    rw [rename,run,run,ObservationReplay.run_bind,ObservationReplay.run_bind]
    let y := bytes (shared w) (f x) off n
    exact ⟨(ih y).1,congrArg (List.cons (Observation.output (f x) off y)) (ih y).2⟩
  | hash x k ih =>
    rw [rename,run,run,ObservationReplay.run_bind,ObservationReplay.run_bind]
    let d := sha512 (shared w) (f x)
    exact ⟨(ih d).1,congrArg (List.cons (Observation.hash (f x) (List.ofFn d))) (ih d).2⟩

theorem commands (p : Program X) (w : World) :
    cost (rename f p) w = cost p (domain f w) := by
  change (path _ _).length = (path _ _).length
  rw [(execution f p w).2,List.length_map]

def prep (x : Input) : Input := 255 :: x

abbrev reserved (x : Input) := x.head? = some 254 ∨ x.head? = some 255

def escape (x : Input) : Input :=
  if reserved x then 254 :: x else x

theorem prepInjective : Function.Injective prep := fun _ _ h => (List.cons.inj h).2

theorem escapeInjective : Function.Injective escape := by
  intro x y h
  unfold escape at h
  split at h <;> split at h
  · exact (List.cons.inj h).2
  · subst y
    exact False.elim (by apply ‹¬ reserved (254 :: x)›; exact Or.inl rfl)
  · subst x
    exact False.elim (by apply ‹¬ reserved (254 :: y)›; exact Or.inl rfl)
  · exact h

theorem apart (x y : Input) : prep x ≠ escape y := by
  unfold escape prep
  split
  · simp
  · rename_i h
    rintro rfl
    exact h (Or.inr rfl)

theorem overhead (x : Input) : (escape x).length ≤ x.length + 1 := by
  unfold escape
  split <;> simp

theorem unchanged (p : Program X) (w : World)
    (ok : ∀ x ∈ keys (path p w), ¬ reserved x) :
    (run (rename escape p) (shared w)).run = (run p (shared w)).run := by
  unfold keys path at ok
  induction p with
  | pure => rfl
  | start x t ih =>
    rw [run,ObservationReplay.run_bind] at ok
    have e : escape x = x := ite_eq_right (ok x (by simp [ObservationReplay.start,key]))
    rw [rename,run,run,ObservationReplay.run_bind,ObservationReplay.run_bind,e]
    rw [ih (by intro y hy; apply ok y; simp only [List.map_append,List.toFinset_append]
               exact Finset.mem_union_right _ hy)]
  | read x off n k ih =>
    rw [run,ObservationReplay.run_bind] at ok
    have e : escape x = x := ite_eq_right (ok x (by simp [ObservationReplay.read,key]))
    rw [rename,run,run,ObservationReplay.run_bind,ObservationReplay.run_bind,e]
    rw [ih _ (by intro y hy; apply ok y; simp only [List.map_append,List.toFinset_append]
                 exact Finset.mem_union_right _ hy)]
  | hash x k ih =>
    rw [run,ObservationReplay.run_bind] at ok
    have e : escape x = x := ite_eq_right (ok x (by simp [ObservationReplay.hash,key]))
    rw [rename,run,run,ObservationReplay.run_bind,ObservationReplay.run_bind,e]
    rw [ih _ (by intro y hy; apply ok y; simp only [List.map_append,List.toFinset_append]
                 exact Finset.mem_union_right _ hy)]

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamEncoding
