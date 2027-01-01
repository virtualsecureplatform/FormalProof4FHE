module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePrefixBound

@[expose] public section
/-! Recover operation feedback only up through the last affordable ordinary query. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

open Filter
open HayateWide (Reads)
open Wire (Bytes)
open ByteOracle (Address)
open InputIndexedOracle (World)
open ByteOracle.Xof (table)
open ByteOracle.Xof.Deferred.Packed (RawStream)
open ByteOracle.Xof.Deferred.Packed
open ByteOracle.Xof.Deferred.Packed.Adaptive
open Submission (full)
namespace Caller.Capped
open MachineCode.Queries (visited visited_bind visited_length)
variable {α T X Y : Type} {w : World} {n d L : ℕ} {x : X} {y : Y}
    {xs ys zs : List Bytes} {p : Program L X} {q : Program L (Option X)}
open ByteOracle (Outer)
open HayateCallList (effective)
open Audit (Flag Clear indices entries)
variable {i : Outer full} {ds other : List (Outer full)} {m k : ℕ}
    {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k}
    {log : CallLog α} {left right : ArgumentsAt α}
    {run : Program full (Option (CallLog α))}
open HayateRustTokens (Token)
open Caller.Messages (Recorded)
open Accounting (spent spent_append count_trace)
open Range (current idBytes)
open HayateFlow (Cursor)
variable {start stop : Cursor} {db : HayateConsistency.Log Bytes}
    {ts us vs pre post body : List Token}
/-- Only prefixes whose last query fits the allowance need feedback.
The initial charge may include a preceding role. -/
def Known (w : World) (n : ℕ) (ts : List Token) :=
  ∀ pre post, ts = pre ++ post → n + spent pre ≤ quota → ∃ ds, Recorded w pre ds

theorem Known.front (ok : Known w n (ts ++ us)) : Known w n ts := by
  intro pre post cut bound
  exact ok pre (post ++ us) (by rw [cut,List.append_assoc]) bound

theorem Known.after (ok : Known w n (ts ++ us)) :
    Known w (n + spent ts) us := by
  intro pre post cut bound
  have room : n + spent (ts ++ pre) ≤ quota := by
    rw [spent_append,←Nat.add_assoc]
    exact bound
  obtain ⟨ds,run⟩ := ok (ts ++ pre) post (by rw [cut,List.append_assoc]) room
  exact ⟨_,run.split.2⟩

theorem Known.paid (ok : Known w n ts) (room : n + spent ts ≤ quota) :
    ∃ ds, Recorded w ts ds := ok ts [] (List.append_nil _).symm room

theorem known_of_sent (sent : Logged.Sent w start ts stop xs)
    (init : current idBytes db start) (read : CircuitFlow.Logged idBytes db w xs)
    (approve : ∀ ls rs, xs = ls ++ rs → n + ls.length ≤ quota → Clear w (indices ls)) :
    Known w n ts := by
  rintro pre post rfl limit
  obtain ⟨mid,ls,rs,first,last,rfl⟩ := Feedback.trace_split sent.trace
  have front : Logged.Sent w start pre mid ls :=
    ⟨first,fun t h => sent.clear t (List.mem_append_left _ h),
      fun t h => sent.ordinary t (List.mem_append_left _ h),
      fun a h => sent.sized a (List.mem_append_left _ h)⟩
  have prefixLog : CircuitFlow.Logged idBytes db w ls :=
    fun a h => read a (List.mem_append_left _ h)
  have clear := approve ls rs rfl (by rw [count_trace first];exact limit)
  have safe := Feedback.secure (clear.safe (front.covered init prefixLog))
  exact ⟨_,front.ordinary,_,_,Feedback.replay front init prefixLog safe⟩

theorem clear_prefix (clear : Clear w (indices ((xs ++ ys).take quota)))
    (fit : xs.length ≤ quota) : Clear w (indices xs) := by
  have keep : ((xs ++ ys).take xs.length).Sublist ((xs ++ ys).take quota) :=
    List.take_sublist_take_left fit
  rw [List.take_left] at keep
  exact clear_sub clear (indices_sublist keep)

theorem known_pair (main : Logged.Sent w start ts stop xs)
    {fromKey toKey : Cursor} (key : Logged.Sent w fromKey us toKey ys)
    (origin : current idBytes db start) (mid : current idBytes db fromKey)
    (read : CircuitFlow.Logged idBytes db w xs) (later : CircuitFlow.Logged idBytes db w ys)
    (clear : Clear w (indices ((xs ++ ys).take quota))) :
    Known w 0 ts ∧ Known w (spent ts) us := by
  constructor
  · apply known_of_sent main origin read
    rintro ls rs rfl limit
    rw [List.append_assoc] at clear
    exact clear_prefix clear (by omega)
  apply known_of_sent key mid later
  rintro ls rs rfl limit
  have le : (xs ++ ls).length ≤ quota := by
    rw [List.length_append,count_trace main.trace]
    exact limit
  rw [←List.append_assoc] at clear
  exact clear_sub (clear_prefix clear le) (indices_sublist (List.sublist_append_right _ _))
end Caller.Capped

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
