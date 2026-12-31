module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceSimulation
public import FormalProof4FHE.HasteBoots.HayateRustCausal

@[expose] public section
/-! A chronological interaction history for an ordinary caller segment. Every field event records the sample operation followed by the hash of its consumed bytes. Append events make no queries. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open InputIndexedOracle (World bytes)
open NativeTranscript (Transcript requestInput)
open NativeFieldVector (State)
open HayateFlow (Cursor receipt)
open HayateFieldRequest (address)
open HayateReaderProgram (Step)
open HayateRustTokens (Token)
open HayateRustCausal (Hist Language Causal current Admits)
open ByteOracle.Xof.Deferred.Packed.Adaptive
open Wire (Bytes)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {α : Type} {w : World} {L n j : ℕ}
    {x y z : Cursor} {t : Token} {ts us : List Token} {xs ys : List Bytes}

namespace Observations

inductive Action (α : Type)
  | fixed (key : Bytes) (n : ℕ)
  | sample (source : Transcript) (label : Bytes) (n : ℕ)
  | verify (args : ArgumentsAt α)

inductive Answer
  | data (value : Bytes)
  | sample (value : State)
  | stop

abbrev Record (α : Type) := Hist (Action α) Answer

def hash (w : World) (x : Bytes) : Action α × Answer :=
  (.fixed x 64,.data (bytes w x 0 64))

def capture (w : World) (x : Cursor) (t : Token) (xs : List Bytes) : Record α :=
  match t with
  | .bytes a n reply => [(.fixed (requestInput x.current a n) n,.data reply)]
  | .field a n _ =>
    (HayateStreamField.read w x.current a n).toList.map
      (fun state => (.sample x.current a n,.sample state)) ++ xs.tail.map (hash w)
  | _ => xs.map (hash w)

inductive Captured (w : World) :
    Cursor → List Token → Cursor → List Bytes → Record α → Prop where
  | nil (x : Cursor) : Captured w x [] x [] []
  | cons {x y z t ts xs ys log}
      (event : HayateRustTokens.Event w x t y xs)
      (tail : Captured w y ts z ys log) :
      Captured w x (t::ts) z (xs ++ ys) (capture w x t xs ++ log)

inductive Read (w : World) : Action α × Answer → Bytes → Prop where
  | fixed (key : Bytes) (n : ℕ) :
    Read w (.fixed key n,.data (bytes w key 0 n)) key
  | sample (s : Transcript) (a : Bytes) (n : ℕ) (value : State)
      (ok : HayateStreamField.read w s a n = some value) :
    Read w (.sample s a n,.sample value) (address s a n)

variable {log rest : Record α}

theorem exists_log (run : HayateRustTokens.Trace w x ts y xs) :
    ∃ log : Record α, Captured w x ts y xs log := by
  induction run with
  | nil => exact ⟨_,.nil _⟩
  | cons event _ ih =>
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.cons event tail⟩

theorem step (run : HayateRustTokens.Event w x t y xs) :
    List.Forall₂ (Read (α := α) w) (capture w x t xs) xs := by
  cases run with
  | append => exact .nil
  | field a n value _ _ _ ok =>
    rw [capture,ok]
    exact .cons (.sample _ _ _ value ok) (.cons (.fixed _ _) .nil)
  | _ => exact .cons (.fixed _ _) .nil

theorem combine (one : List.Forall₂ (Read w) log xs)
    (two : List.Forall₂ (Read w) rest ys) :
    List.Forall₂ (Read w) (log ++ rest) (xs ++ ys) := by
  induction one with
  | nil => exact two
  | cons got _ ih => exact .cons got ih

theorem Captured.read (record : Captured w x ts y xs log) :
    List.Forall₂ (Read w) log xs := by
  induction record with
  | nil => exact .nil
  | cons event _ ih => exact combine (step event) ih

theorem Captured.trace (record : Captured w x ts y xs log) :
    HayateRustTokens.Trace w x ts y xs := by
  induction record with
  | nil => exact .nil _
  | cons event _ ih => exact .cons event ih

theorem Captured.append (one : Captured w x ts y xs log) (two : Captured w y us z ys rest) :
    Captured w x (ts ++ us) z (xs ++ ys) (log ++ rest) := by
  induction one with
  | nil => exact two
  | cons event _ ih =>
    rw [List.cons_append,List.append_assoc,List.append_assoc]
    exact .cons event (ih two)

end Observations

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
