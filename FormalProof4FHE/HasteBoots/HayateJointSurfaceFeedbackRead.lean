module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFeedbackReplay

@[expose] public section
/-! Identify append and field records at the front of a translated helper's unused token list. -/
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
open NativeTranscript (utf8 finishField)
open HayateFieldRequest (address)
open HayateTypedInput (prepare query typed marker basis)
open HayateFlow (drawn identity receipt)
open HayateRustChannel (reply)
open HayateRustPrime (gold)
open WhirMultiProof (baseValue)
variable {u v : List ℕ} {tag : Bytes} {f : TranscriptFrame.Frame}
    {i : String}

theorem Replay.post (h : Replay w x (.append a b :: ts) y ds) :
    Replay w (HayateFlow.message x a b) ts y ds := by
  obtain ⟨z,l,r,eq,first,last⟩ := h.split (ts := [.append a b]) (us := ts)
  obtain ⟨xs,run,rfl⟩ := first.actual
  cases run.only
  exact eq.symm ▸ last

theorem Read.post (h : Read w x (.append a b :: ts) us y ds)
    (cut : ∃ vs, ts = vs ++ us) : Read w (HayateFlow.message x a b) ts us y ds := by
  obtain ⟨vs,e⟩ := cut
  have run := h.used (vs := .append a b :: vs) (by rw [List.cons_append,← e])
  exact ⟨vs,e,run.post⟩

theorem Replay.field (h : Replay w x [.field a n u] y ds)
    (used : a ≠ identity) :
    ∃ r, HayateStreamField.read w x.current a n = some r ∧ u = r.values ∧
      y = drawn x (finishField w r.phase).run.1 1 ∧ ds = [address x.current a n] ∧
      n ≤ 548 ∧ HayateReply.Available w (address x.current a n) (page w (address x.current a n)) := by
  have valid := h.ready
  have safe := h.1
  obtain ⟨xs,run,rfl⟩ := h.actual
  cases run.only with
  | field _ _ r fit len _ read =>
    have yes : HayateDomains.challenge (address x.current a n) := (HayateDomains.field valid fit HayateCollector.prime n).mpr used
    have no : ¬ HayateDomains.challenge (receipt r) := HayateDomains.receipt r.phase.consumed
    have ok : effective [address x.current a n,receipt r] = [address x.current a n] := by
      simp [effective,yes,no]
    rw [ok] at safe
    exact ⟨r,read,rfl,by rw [ite_eq_right used],ok,len,safe.enough _ List.mem_cons_self⟩

def note (f : TranscriptFrame.Frame) := Token.append f.label f.message

def coin (a : Bytes) (v : List ℕ) :=
  [note (typed false), note (marker true), note basis, Token.field a 6 v]

def prime (a : Bytes) (n : ℕ) (v : List ℕ) :=
  [note (typed true), note (marker false), Token.field a n v]

def scalars (w : World) (ds : List Bytes) := ds.map (scalar ∘ page w)

theorem scalars_append : scalars w (ls ++ rs) = scalars w ls ++ scalars w rs :=
  List.map_append

end Feedback

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
