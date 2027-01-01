module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceExceptionOrdinary
public import FormalProof4FHE.HasteBoots.HayateRustTree
public import FormalProof4FHE.HasteBoots.HayateRustPrime

@[expose] public section
/-! Restrict the checked challenge responses to any contiguous sequence of feedback calls. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open Wire (Bytes)
open InputIndexedOracle (World)
open HayateRustTokens (Token)
open HayateRustPairs (Safe)
open HayateCallList (effective)
open HayateRustAccess (page)
open HayateFlow (Cursor)
open HayateConsistency (Log)
open ByteOracle.Xof.Deferred.Packed.Adaptive.Range (current idBytes)
open HayateDomains (framed)
open HayateQuantumFold (scalar)
open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateLeaves (Sextic decode)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

namespace Feedback
variable {w : World} {x y z : Cursor} {ts us vs rest : List Token}
    {xs ys ds ls rs : List Bytes} {a b : Bytes} {n : ℕ} {db : Log Bytes}

/-- Safety of the actual requests consumed by a verifier fragment. -/
structure Secure (w : World) (ds : List Bytes) : Prop where
  enough : ∀ a ∈ ds, HayateReply.Available w a (page w a)
  pair : ∀ {ls rs a b}, ds = ls ++ [a,b] ++ rs → HayateFramed.adjacent a b →
    ¬ HayateStops.stop (scalar (page w a)) (page w b)

theorem secure (safe : ∀ q, Safe w q ds) : Secure w ds := by
  constructor
  · intro a mem
    obtain ⟨i,h,rfl⟩ := List.getElem_of_mem mem
    exact (safe _).enough h (List.getElem?_eq_getElem h)
  intro ls rs a b eq
  obtain ⟨e,f⟩ := HayateRustPairs.first_two eq
  exact (safe _).regular (Nat.lt_succ_self (ls.length+1)) e f

theorem Secure.split (h : Secure w (ls ++ rs)) : Secure w ls ∧ Secure w rs := by
  constructor
  · refine ⟨fun x mem => h.enough x (List.mem_append_left _ mem),?_⟩
    intro l r a b eq
    apply h.pair (ls := l) (rs := r ++ rs)
    rw [eq,List.append_assoc]
  refine ⟨fun x mem => h.enough x (List.mem_append_right _ mem),?_⟩
  intro l r a b eq
  apply h.pair (ls := ls ++ l) (rs := r)
  simp only [eq,List.append_assoc]

theorem trace_split (run : HayateRustTokens.Trace w x (ts ++ us) y xs) :
    ∃ z ls rs, HayateRustTokens.Trace w x ts z ls ∧ HayateRustTokens.Trace w z us y rs ∧
      xs = ls ++ rs := by
  induction ts generalizing x xs with
  | nil => exact ⟨x,[],xs,.nil x,run,rfl⟩
  | cons t ts ih =>
    rw [List.cons_append] at run
    obtain ⟨m,q,rest,first,later,rfl⟩ := run.first
    obtain ⟨z,left,right,a,b,rfl⟩ := ih later
    exact ⟨z,_,right,.cons first a,b,(List.append_assoc _ _ _).symm⟩

end Feedback

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
