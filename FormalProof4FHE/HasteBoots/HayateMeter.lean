module
public import FormalProof4FHE.HasteBoots.HayateDriverMap
public import FormalProof4FHE.HasteBoots.HayateQueryLog

@[expose] public section
/-!
# An exact call counter for command drivers

Reserve the receipt together with a field draw. The counter is
one ahead while the receipt is pending. An invalid command or an
oversized request cannot lead to a completed decision.
-/
namespace FormalProof4FHE.HasteBoots.HayateMeter

open InputIndexedOracle (World)
open HayateCommands (Command Mode Driver collect command program verifier)
open HayateFlow (Cursor)
open HayateReaderProgram (Step atStep)
open HayateDriverMap (change mode)
open HayateXofReader (run)
open HayateQueryLog (count)
open scoped Classical
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

variable {S : Type} (m : ℕ) (w : World) (t : ℕ)

def charge : Command S → ℕ
  | .reject | .next _ | .append .. => 0
  | .field .. => 2
  | .hash .. | .bytes .. | .fork .. | .finish _ => 1

def counted (d : Driver S) : Driver (ℕ × S) := fun j c z =>
  let u := d j c z.2
  change (Prod.mk (z.1 + charge u)) u

def tag : Mode S → Mode (ℕ × S)
  | .ready c s => .ready c (t,s)
  | .pending c a n r s => .pending c a n r (t+1,s)

def add (u : Step m (Mode S)) := t + if u.ask.isSome then 1 else 0

theorem cost (c : Cursor) (u : Command S) :
    ((command m c u).execute w).map (mode (Prod.mk (t + charge u))) =
      ((command m c u).execute w).map (tag (add m t (command m c u))) := by
  cases u <;> simp only [charge,command,HayateCommands.get,collect] <;>
    repeat' first | rfl | split
  rw [HayateReaderProgram.field]
  cases HayateStreamField.read w _ _ _ <;> rfl

variable (d : Driver S) (i : ℕ) (s : Option (Mode S))

local notation "old" => atStep (program m d) i s
local notation "next" => atStep (program m (counted d)) i (s.map (tag t))

theorem request : (next).ask = (old).ask := by
  rcases s with _|(_|_)
  · rfl
  · simp only [Option.map_some,tag,atStep,program,counted,HayateDriverMap.move,HayateDriverMap.ask]
  simp only [Option.map_some,tag,atStep,program,HayateCommands.get]
  split <;> rfl

theorem advance :
    (next).execute w = ((old).execute w).map (tag (add m t (old))) := by
  rcases s with _|(_|_)
  · rfl
  · simp only [Option.map_some,tag,atStep,program,counted,HayateDriverMap.move,HayateDriverMap.execute]
    exact cost m w t _ _
  simp only [Option.map_some,tag,atStep,program,HayateCommands.get]
  split <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateMeter
