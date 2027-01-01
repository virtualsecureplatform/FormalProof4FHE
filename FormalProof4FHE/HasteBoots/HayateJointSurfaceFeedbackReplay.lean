module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFeedbackSafety

@[expose] public section
/-! Split an observed token stream at helper boundaries, preserving the same transcript cursor and effective request sequence. -/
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

def Replay (w : World) (x : Cursor) (ts : List Token) (y : Cursor) (ds : List Bytes) :=
  Secure w ds ∧ ∃ db here xs, CircuitFlow.Seen idBytes db x here ∧
    CircuitFlow.Logged idBytes db w xs ∧ HayateRustTokens.Trace w x ts y xs ∧
    effective xs = ds

theorem replay (sent : Logged.Sent w x ts y xs)
    (init : current idBytes db x) (seen : CircuitFlow.Logged idBytes db w xs)
    (ok : Secure w (effective xs)) : Replay w x ts y (effective xs) := by
  obtain ⟨_,here,prior⟩ := Pages.initial init
  exact ⟨ok,db,here,xs,prior,seen,sent.trace,rfl⟩

theorem Replay.ready (h : Replay w x ts y ds) : framed x.current := by
  obtain ⟨_,_,_,_,start,_⟩ := h
  exact start.frame

theorem Replay.actual (h : Replay w x ts y ds) :
    ∃ xs, HayateRustTokens.Trace w x ts y xs ∧ effective xs = ds := by
  obtain ⟨_,_,_,xs,_,_,run,eq⟩ := h
  exact ⟨xs,run,eq⟩

theorem Replay.split (h : Replay w x (ts ++ us) y ds) :
    ∃ z ls rs, ds = ls ++ rs ∧ Replay w x ts z ls ∧ Replay w z us y rs := by
  obtain ⟨ok,db,here,xs,prior,seen,run,rfl⟩ := h
  obtain ⟨z,l,r,left,right,rfl⟩ := trace_split run
  have pl : CircuitFlow.Logged idBytes db w l :=
    fun _ h => seen _ (List.mem_append_left _ h)
  have pr : CircuitFlow.Logged idBytes db w r :=
    fun _ h => seen _ (List.mem_append_right _ h)
  have mid := (CircuitFlow.trace left prior pl).1
  have eq : effective (l ++ r) = effective l ++ effective r := List.filter_append _ _
  rw [eq] at ok
  exact ⟨z,_,_,eq,⟨ok.split.1,db,here,l,prior,pl,left,rfl⟩,
    ⟨ok.split.2,db,_,r,mid,pr,right,rfl⟩⟩

/-- A translated function consumes a prefix of its input tokens and
returns the unused suffix. Only the consumed tokens contribute draws. -/
def Read (w : World) (x : Cursor) (ts us : List Token) (y : Cursor) (ds : List Bytes) :=
  ∃ here, ts = here ++ us ∧ Replay w x here y ds

theorem Replay.read (h : Replay w x ts y ds) (us : List Token) :
    Read w x (ts ++ us) us y ds := ⟨ts,rfl,h⟩

theorem Read.used (h : Read w x ts us y ds) (eq : ts = vs ++ us) :
    Replay w x vs y ds := by
  obtain ⟨here,h,run⟩ := h
  cases List.append_cancel_right (eq.symm.trans h)
  exact run

theorem Read.nil (h : Read w x ts ts y ds) : y = x ∧ ds = [] := by
  obtain ⟨xs,run,rfl⟩ := (h.used (List.nil_append _).symm).actual
  cases run
  exact ⟨rfl,rfl⟩

theorem Read.split (h : Read w x ts vs y ds)
    (left : ∃ l, ts = l ++ us) (right : ∃ r, us = r ++ vs) :
    ∃ z ls rs, ds = ls ++ rs ∧ Read w x ts us z ls ∧ Read w z us vs y rs := by
  obtain ⟨l,eq⟩ := left
  obtain ⟨r,eq'⟩ := right
  have part : ts = (l ++ r) ++ vs := by rw [eq,eq',List.append_assoc]
  obtain ⟨z,ls,rs,cut,front,back⟩ := (h.used part).split
  exact ⟨z,ls,rs,cut,⟨l,eq,front⟩,⟨r,eq',back⟩⟩

end Feedback

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
