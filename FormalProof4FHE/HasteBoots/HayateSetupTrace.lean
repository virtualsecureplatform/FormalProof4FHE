module
public import FormalProof4FHE.HasteBoots.HayatePublicStart

@[expose] public section
/-!
# The exact prefix of setup requests and replies

The recorded addresses and first 64 bytes at each address give
the complete trace of the adaptive preprocessing program, in order
and with all repetitions. The proof commands follow this prefix.
-/
namespace FormalProof4FHE.HasteBoots.HayateSetupTrace

open InputIndexedOracle (Input World shake block)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open OracleProgram (Program)
open HayateHashProgram (trace Fits)
open HayateHashDriver (Store driver atTime)
open HayateCommands (Driver Mode verifier)
open HayateFlow (Cursor)
open HayateProfiles (Tape)
open HayateWire (Bounded contents)
open HayateByteDomain (bounded)
open HayateArchive (Book book save)
open HayateOracleSetup (hash)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

def entry {m : ℕ} (e : Bounded m × Tape) : Observation :=
  .hash (contents e.1) (List.ofFn fun j : Fin 64 => e.2 ⟨j.val,by omega⟩)

variable {A S : Type} (d : A → Driver S) (cost : ℕ)
    (m : ℕ) (w : World) (t : Option (Mode (Store A S))) (c : Cursor) (s : S)

local notation "drv" => verifier m (driver d cost)

theorem one (j : ℕ) (x : Input) (fit : x.length ≤ m)
    (h : (verifier m (driver d cost)).ask j (atTime d cost m w t j) = some (bounded x fit)) :
    (book drv w t (j+1)).map entry =
      (book drv w t j).map entry ++ [.hash x (List.ofFn (hash w x))] := by
  have eq : contents (bounded x fit) = x := List.ofFn_get _
  rw [HayateArchive.next,List.map_append,h]
  simp only [Option.map_some,save,List.map_cons,List.map_nil,entry,eq]
  have same : (fun j : Fin 64 => HayateArchive.page (shake w x) ⟨j.val,by omega⟩) =
      hash w x := by
    funext i
    simp only [HayateArchive.page,HayateOracleSetup.hash,block,Nat.zero_add]
  rw [same]

theorem segment (p : Program A) (j : ℕ) (fit : Fits w p m)
    (e : atTime d cost m w t j = some (.ready c (p,s))) :
    (book drv w t (j+(trace w p).length)).map entry =
      (book drv w t j).map entry ++ trace w p := by
  induction p generalizing j with
  | pure a =>
    change (book drv w t j).map entry = (book drv w t j).map entry ++ []
    rw [List.append_nil]
  | start x p =>
    have head : Observation.start x ∈ trace w (.start x p) := List.mem_cons_self
    exact False.elim (fit _ head)
  | read x off n f =>
    have head : Observation.output x off (InputIndexedOracle.bytes w x off n) ∈
        trace w (.read x off n f) := List.mem_cons_self
    exact False.elim (fit _ head)
  | hash x f ih =>
    rw [Fits,HayateHashProgram.step,List.forall_mem_cons] at fit
    obtain ⟨next,ha⟩ := HayateHashDriver.advance d cost m w t c s j x f fit.1 e
    rw [HayateHashProgram.step,List.length_cons,← Nat.add_assoc,Nat.add_right_comm j _ 1,
      ih (hash w x) (j+1) fit.2 next,one d cost m w t j x fit.1.1 ha,List.append_assoc]
    rfl

variable (p : Program A)

theorem complete (fit : Fits w p m) (size : (trace w p).length = cost) :
    (book drv w (HayateHashDriver.start p c s) cost).map entry = trace w p := by
  have h := segment d cost m w (HayateHashDriver.start p c s) c s p 0 fit rfl
  rw [size,Nat.zero_add] at h
  exact h

theorem split (fit : Fits w p m) (size : (trace w p).length = cost) (steps : ℕ) :
    book drv w (HayateHashDriver.start p c s) (cost+steps) =
      book drv w (HayateHashDriver.start p c s) cost ++
      book (verifier m (d (HayateHashProgram.value w p))) w (some (.ready c s)) steps := by
  induction steps with
  | zero => exact (List.append_nil _).symm
  | succ j ih =>
    rw [← Nat.add_assoc,HayateArchive.next,ih,HayateArchive.next _ _ _ j,
      HayateHashDriver.requests d cost m w c s p j fit size,List.append_assoc]

end
end FormalProof4FHE.HasteBoots.HayateSetupTrace
