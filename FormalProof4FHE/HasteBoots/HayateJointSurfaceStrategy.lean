module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceObservations

@[expose] public section
/-! Compile a rule for the next operation into a bounded byte reader. Only the past requests and replies appear in its state. The final instruction holds the pre-call PCS arguments. -/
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
open HayateByteDomain (bounded)
open HayateWire (contents)

abbrev Rule (α : Type) := Record α → Option (Action α)

def query (L : ℕ) (past : Record α) : Option (Action α) → Step (2^27+L) (Record α)
  | some (.fixed a n) =>
    if h : fits L a then
      .get (bounded a h) n (fun reply => some (past ++ [(.fixed a n,.data reply)]))
    else .pure none
  | some (.sample s a n) =>
    if h : fits L (address s a n) then
      .field s a n h (fun reply => some (past ++ [(.sample s a n,.sample reply)]))
    else .pure none
  | _ => .pure none

def terminal : Option (Action α) → Option (ArgumentsAt α)
  | some (.verify args) => some args
  | _ => none

def reader (L : ℕ) (f : Rule α) : Reader L α (Record α) where
  init := some []
  step := fun _ past => query L past (f past)
  atPCS := fun past => terminal (f past)

variable {f : Rule α} {past log : Record α} {a : Bytes}
    {act : Action α} {reply : Answer} {args : ArgumentsAt α}

theorem Read.step (got : Read w (act,reply) a) (room : fits L a)
    (pick : f past = some act) :
    (reader L f).Block w j past (j+1) (past ++ [(act,reply)]) [a] := by
  have live : (reader L f).atPCS past = none := by
    rw [reader]
    dsimp only
    rw [pick]
    cases got <;> rfl
  have eq : ((reader L f).step j past).execute w = some (past ++ [(act,reply)]) ∧
      Driver.calls ((reader L f).step j past) = [a] := by
    have len : contents (bounded a room) = a := List.ofFn_get _
    simp only [reader,pick]
    cases got with
    | fixed =>
      simp only [query,dite_eq_left room,HayateReaderProgram.fixed,Driver.calls,Step.ask,
        Option.map_some,Option.toList_some,len,and_self]
    | sample _ _ _ _ ok =>
      rw [query,dite_eq_left room]
      constructor
      · erw [HayateReaderProgram.field,ok]
        rfl
      simp only [Driver.calls,Step.ask,Option.map_some,Option.toList_some,len]
  rw [←eq.2]
  exact Reader.Block.one live eq.1

def closing (args : ArgumentsAt α) : Record α := [(.verify args,.stop)]

theorem execute (read : List.Forall₂ (Read w) log xs) (room : ∀ a ∈ xs, fits L a)
    (program : ∀ pre suffix, log = pre ++ suffix →
      f (past ++ pre) = current (suffix ++ closing args)) :
    ∃ j', (reader L f).Block w j past j' (past ++ log) xs ∧
      (reader L f).atPCS (past ++ log) = some args := by
  induction read generalizing j past with
  | nil =>
    rw [List.append_nil]
    have exit := program [] [] rfl
    rw [List.append_nil] at exit
    exact ⟨_,.nil _ _,by simp only [reader,exit]; rfl⟩
  | @cons op key ls ks got _ ih =>
    rcases op with ⟨a,r⟩
    have pick := program [] ((a,r)::ls) rfl
    rw [List.append_nil] at pick
    have step := got.step (j := j) (room _ List.mem_cons_self) pick
    obtain ⟨j',tail,stop⟩ := ih (j := j+1) (past := past ++ [(a,r)])
      (fun x mem => room _ (List.mem_cons_of_mem key mem)) (by
        intro pre suffix eq
        rw [List.append_assoc]
        exact program ((a,r)::pre) suffix (by rw [List.cons_append,eq]))
    rw [List.append_assoc] at tail stop
    exact ⟨j',step.append tail,stop⟩

theorem arrives (read : List.Forall₂ (Read w) log xs) (room : ∀ a ∈ xs, fits L a)
    (ok : Admits f (log ++ closing args)) :
    (reader L f).Arrives w xs args := by
  obtain ⟨_,done,last⟩ := execute (past := []) (j := 0) (args := args) (f := f) read room
    (fun pre suffix eq => ok pre _ (by rw [eq,List.append_assoc]))
  exact ⟨_,_,_,rfl,done,last⟩

end Observations

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
