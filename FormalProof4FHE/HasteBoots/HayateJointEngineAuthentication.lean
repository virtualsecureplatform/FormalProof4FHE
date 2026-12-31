module
public import FormalProof4FHE.HasteBoots.HayateJointEngineTerminal

@[expose] public section
/-! Invoke the entire joint opening machine on the current
typed claim. Recovery of a returned digest uses its normal return
register and its final cursor. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateSwitch.Source
open Wire Wire.Replay
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open HayateReadRows (Plan)
open HayateRustChannel (Reader reply)
open HayateRustBatch (channel)
open NativeFieldVector (State)
open HayateDeferredOrder (Stage Stages)
open WhirProofBytes (Vec)
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace NativeBatch.Engine

variable {r n j cap : ℕ} {w : Fin 1024} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof} {u : Input p} {W : World} {s t parent : Transcript}
    {ps : List (Sextic × Sextic)} {xs : List Reader} {as : List Sextic}

namespace Context
variable (c : Context p)

def api := backend (Single.Xof.hash c.W)
def feed := Single.Xof.feed c.W
def rest := Parameters.tail c.setup

def authentication (q : Vectors.Claim c.width) (d : Digest) (endState : Cursor) :=
  let b := Release.load c.setup p.layout.lift c.rest c.api q c.pf.authentication
  let m := Release.machine (Model.config c.setup c.api c.feed p.layout.lift)
  let initial := Release.initial p.layout.lift c.rest c.api q
  m.normal (b.entry initial) = some (.present (Model.digest d),endState)

def run (q : Vectors.Claim c.width) : Option (Digest × Cursor) :=
  if h : ∃ out : Digest × Cursor, c.authentication q out.1 out.2 then some h.choose
  else none

theorem authentication_eq (q : Vectors.Claim c.width) (d : Digest) (t : Cursor) :
    c.authentication q d t ↔
      Release.runs c.setup c.api c.feed c.rest p.layout.lift q c.pf.authentication d t :=
  Code.normal_iff

theorem authentication_unique (q : Vectors.Claim c.width) {o z : Digest × Cursor}
    (h : c.authentication q o.1 o.2) (k : c.authentication q z.1 z.2) : o = z := by
  obtain ⟨a,ha⟩ := (Release.runs_iff _).mp ((c.authentication_eq ..).mp h)
  obtain ⟨b,hb⟩ := (Release.runs_iff _).mp ((c.authentication_eq ..).mp k)
  have eq := Outcome.done.inj (a.symm.trans b)
  exact Prod.ext (ha.trans ((congrArg Cursor.state eq).trans hb.symm)) eq

theorem run_iff (q : Vectors.Claim c.width) (d : Digest) (t : Cursor) :
    c.run q = some (d,t) ↔
      Release.runs c.setup c.api c.feed c.rest p.layout.lift q c.pf.authentication d t := by
  rw [← authentication_eq,run]
  split
  · next h =>
    rw [Option.some.injEq]
    constructor
    · intro e
      have a := h.choose_spec
      rw [e] at a
      exact a
    exact fun e => c.authentication_unique _ h.choose_spec e
  · next h => exact ⟨(by intro e; cases e),fun e => (h ⟨(d,t),e⟩).elim⟩

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
