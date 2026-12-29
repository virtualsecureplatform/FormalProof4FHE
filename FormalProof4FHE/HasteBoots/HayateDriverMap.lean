module
public import FormalProof4FHE.HasteBoots.HayateCommandRun

@[expose] public section
/-!
# Extending a driver with read-only data

A change of driver state acts on continuations, including the
pending field receipt. If the new driver agrees on the image of
the old one, the whole suffix has the same requests and the same
terminal mode, with the change applied to its local state.
-/
namespace FormalProof4FHE.HasteBoots.HayateDriverMap

open InputIndexedOracle (World)
open HayateCommands (Command Mode Driver get collect command program verifier)
open HayateFlow (Cursor)
open HayateReaderProgram (Step atStep)
open HayateXofReader (run)
open scoped Classical
noncomputable section
set_option maxRecDepth 17500
set_option maxHeartbeats 1300000

variable {S T : Type} {m : ℕ} (f : S → T)

def change : Command S → Command T
  | .reject => .reject
  | .next z => .next (f z)
  | .hash x n h g => .hash x n h (f ∘ g)
  | .append a x h l z => .append a x h l (f z)
  | .bytes a n h l u g => .bytes a n h l u (f ∘ g)
  | .field a n h l u g => .field a n h l u (f ∘ g)
  | .fork a x h l z => .fork a x h l (f z)
  | .finish z => .finish (f z)

def mode : Mode S → Mode T
  | .ready c z => .ready c (f z)
  | .pending c a n r z => .pending c a n r (f z)

def step : Step m S → Step m T
  | .pure z => .pure (z.map f)
  | .get x n g => .get x n (fun y => (g y).map f)
  | .field s a n h g => .field s a n h (fun y => (g y).map f)

theorem ask (s : Step m S) : (step f s).ask = s.ask := by cases s <;> rfl

theorem execute (s : Step m S) (w : World) :
    (step f s).execute w = (s.execute w).map f := by
  cases s with
  | pure => rfl
  | get => rfl
  | field s a n h g =>
    simp only [step,HayateReaderProgram.field]
    cases HayateStreamField.read w s a n <;> rfl

theorem move (m : ℕ) (c : Cursor) (u : Command S) :
    command m c (change f u) = step (mode f) (command m c u) := by
  cases u <;> simp only [change,command,HayateCommands.get,collect] <;> repeat' first | rfl | split

variable (d : Driver S) (e : Driver T) (offset : ℕ)
    (agrees : ∀ i c z, e (offset+i) c (f z) = change f (d i c z))
    (m : ℕ) (w : World) (s : Option (Mode S)) (t : Option (Mode T))
    (start : run (verifier m e) w t offset = s.map (mode f))

include agrees
theorem atTime (i : ℕ) (z : Option (Mode S)) :
    atStep (program m e) (offset+i) (z.map (mode f)) =
      step (mode f) (atStep (program m d) i z) := by
  rcases z with _|(_|_)
  · rfl
  · simp only [Option.map_some,mode,atStep,program,agrees,move]
  simp only [Option.map_some,mode,atStep,program,HayateCommands.get]
  split <;> rfl

include start
theorem suffix (i : ℕ) : run (verifier m e) w t (offset+i) =
    (run (verifier m d) w s i).map (mode f) := by
  induction i with
  | zero => exact start
  | succ i ih =>
    rw [← Nat.add_assoc,verifier,verifier,HayateReaderProgram.step,HayateReaderProgram.step]
    unfold verifier at ih
    rw [ih,atTime f d e offset agrees,execute]

theorem request (i : ℕ) :
    (verifier m e).ask (offset+i) (run (verifier m e) w t (offset+i)) =
      (verifier m d).ask i (run (verifier m d) w s i) := by
  rw [suffix f d e offset agrees m w s t start]
  change (atStep (program m e) _ _).ask = _
  rw [atTime f d e offset agrees,ask]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateDriverMap
