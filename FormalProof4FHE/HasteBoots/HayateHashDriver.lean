module
public import FormalProof4FHE.HasteBoots.HayateHashProgram

@[expose] public section
/-!
# Running adaptive preprocessing programs as verifier commands

The first phase has only hash commands. It leaves the entire
transcript cursor untouched. Once the program returns a result,
the verifier can consult it and cannot change it.
-/
namespace FormalProof4FHE.HasteBoots.HayateHashDriver

open InputIndexedOracle (World Input)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open OracleProgram (Program)
open HayateHashProgram (value trace Fits Loaded)
open HayatePrefetch (read read_hash)
open HayateCommands (Mode Driver command program verifier)
open HayateFlow (Cursor)
open HayateReaderProgram (atStep)
open HayateXofReader (run)
open HayateDigestLog (asked logged)
open HayateByteDomain (bounded)
open HayateWire (contents)
open HayateArchive (cache book)
open HayateDriverMap (mode change)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

abbrev Store (A S : Type) := Program A × S

variable {A S : Type} (d : A → Driver S) (cost : ℕ)

def driver : Driver (Store A S) := fun i c z =>
  match z.1 with
  | .pure a => change (Prod.mk (.pure a)) (d a (i-cost) c z.2)
  | .hash x f =>
    if h : ¬ HayateDomains.challenge x then
      .hash x 64 h (fun b => (f (read b),z.2))
    else .reject
  | _ => .reject

theorem after (a : A) (i : ℕ) (c : Cursor) (s : S) :
    driver d cost (cost+i) c (.pure a,s) =
      change (Prod.mk (.pure a)) (d a i c s) := by
  simp only [driver,Nat.add_sub_cancel_left]

variable (m : ℕ) (w : World) (t : Option (Mode (Store A S))) (c : Cursor) (s : S)

abbrev atTime (j : ℕ) := run (verifier m (driver d cost)) w t j

theorem advance (j : ℕ) (x : Input) (f : Digest → Program A)
    (h : x.length ≤ m ∧ ¬ HayateDomains.challenge x)
    (e : atTime d cost m w t j = some (.ready c (.hash x f,s))) :
    atTime d cost m w t (j+1) = some (.ready c (f (HayateOracleSetup.hash w x),s)) ∧
      (verifier m (driver d cost)).ask j (atTime d cost m w t j) = some (bounded x h.1) := by
  change (atStep (program m (driver d cost)) j (atTime d cost m w t j)).execute w = _ ∧
    (atStep (program m (driver d cost)) j (atTime d cost m w t j)).ask = _
  have eq : contents (bounded x h.1) = x := List.ofFn_get _
  rw [e]
  simp only [atStep,program,driver,h.2,not_false_eq_true,↓reduceDIte,command,
    HayateCommands.get,h.1,HayateReaderProgram.fixed,eq,Function.comp_apply,
    read_hash,HayateReaderProgram.Step.ask,and_self]

theorem segment (p : Program A) (j last : ℕ) (fit : Fits w p m)
    (e : atTime d cost m w t j = some (.ready c (p,s))) (enough : j+(trace w p).length ≤ last) :
    atTime d cost m w t (j+(trace w p).length) = some (.ready c (.pure (value w p),s)) ∧
    Loaded w p (asked (verifier m (driver d cost)) w t last) := by
  induction p generalizing j with
  | pure a => exact ⟨e,fun _ h => (List.not_mem_nil h).elim⟩
  | start x p =>
    have head : NativeTranscript.Observation.start x ∈ trace w (.start x p) := List.mem_cons_self
    exact False.elim (fit _ head)
  | read x off count f =>
    have head : NativeTranscript.Observation.output x off (InputIndexedOracle.bytes w x off count) ∈
        trace w (.read x off count f) := List.mem_cons_self
    exact False.elim (fit _ head)
  | hash x f ih =>
    rw [Fits,HayateHashProgram.step,List.forall_mem_cons] at fit
    rw [HayateHashProgram.step,List.length_cons] at enough
    obtain ⟨next,ha⟩ := advance d cost m w t c s j x f fit.1 e
    obtain ⟨endEq,loaded⟩ := ih (HayateOracleSetup.hash w x) (j+1) fit.2 next (by omega)
    rw [HayateHashProgram.step,List.length_cons,HayateHashProgram.answer,
      Loaded,HayateHashProgram.step,List.forall_mem_cons]
    refine ⟨?_,⟨rfl,j,by omega,_,ha,List.ofFn_get _⟩,loaded⟩
    rw [← Nat.add_assoc,Nat.add_right_comm j _ 1]
    exact endEq

variable (p : Program A) (steps : ℕ)

def start (p : Program A) (c : Cursor) (s : S) : Option (Mode (Store A S)) :=
  some (.ready c (p,s))

theorem loaded (fit : Fits w p m) (size : (trace w p).length = cost) :
    atTime d cost m w (start p c s) cost = some (.ready c (.pure (value w p),s)) ∧
    Loaded w p (logged (cache (book (verifier m (driver d cost)) w (start p c s) (cost+steps)))) := by
  have h := segment d cost m w (start p c s) c s p 0 (cost+steps) fit rfl (by omega)
  rw [Nat.zero_add,size] at h
  refine ⟨h.1,?_⟩
  intro event member
  have he := h.2 event member
  have hp := fit event member
  cases event with
  | hash x y => exact (HayateDigestLog.receipt _ _ _ _ x _ hp.2).mpr he
  | start | output => exact False.elim hp

theorem full (fit : Fits w p m) (size : (trace w p).length = cost) :
    atTime d cost m w (start p c s) (cost+steps) =
      (run (verifier m (d (value w p))) w (some (.ready c s)) steps).map
        (mode (Prod.mk (.pure (value w p)))) :=
  HayateDriverMap.suffix _ _ _ _ (after d cost _) m w (some (.ready c s)) _
    (loaded d cost m w c s p steps fit size).1 steps

theorem requests (fit : Fits w p m) (size : (trace w p).length = cost) :
    (verifier m (driver d cost)).ask (cost+steps) (atTime d cost m w (start p c s) (cost+steps)) =
      (verifier m (d (value w p))).ask steps
        (run (verifier m (d (value w p))) w (some (.ready c s)) steps) :=
  HayateDriverMap.request _ _ _ _ (after d cost _) m w (some (.ready c s)) _
    (loaded d cost m w c s p steps fit size).1 steps

end
end FormalProof4FHE.HasteBoots.HayateHashDriver
