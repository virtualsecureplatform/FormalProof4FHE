module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveMachine

@[expose] public section
/-! Track slot enumeration and the rows vector through exhaustion, including the Result and Group constructors. -/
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

open HayateRustUllbc
open WhirMultiProof (Raw)
open WhirTableSlots (Tables)
namespace Resolution
variable (H : Wire.Hash) {t i m : ℕ}

variable (e : Capture) (tree : Digest) (tabs : ArrayView) (d : Digest)
    (j k : ℕ) (rows : List ℕ)

def enum (j : ℕ) : Slot := .iter tabs.len (fun i => .pair (.word i) (tabs.get i)) j

def memory : Live Item := [(1,e.cell),(4,bytes64 tree),(14,bytes64 d),
  (21,(integers rows).cell),(28,enum tabs j)]

def loop : Site Item Unit := ⟨19,memory e tree tabs d j rows,()⟩

def branch (x : Slot) : Site Item Unit := ⟨20,(29,x)::memory e tree tabs d j rows,()⟩

theorem entered :
    (closure H).leads (bound e tree tabs d) (loop e tree tabs d 0 []) :=
  Code.path 6 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem iter_eq (b : Bank Item) :
    let m := (closure H).before (loop e tree tabs d j rows) b 0 19
    (closure H).run (loop e tree tabs d j rows) b 1 = Source.resume 20 29
      (if j < tabs.len then some (.present (.pair (.word j) (tabs.get j)),m.write 28 (enum tabs (j+1)))
        else some (.absent,m)) := rfl

def visit : Site Item Unit :=
  ⟨22,(29,.present (.pair (.word j) (.word k)))::memory e tree tabs d (j+1) rows,()⟩

theorem more (lt : j < tabs.len) (eq : tabs.get j = .word k) :
    (closure H).leads (loop e tree tabs d j rows) (visit e tree tabs d j k rows) := by
  let m := fun b => (closure H).before (loop e tree tabs d j rows) b 0 19
  have go : (closure H).leads (loop e tree tabs d j rows)
      (branch e tree tabs d (j+1) rows (.present (.pair (.word j) (.word k)))) := by
    refine Code.hop 1 (m := fun b => ((m b).write 28 (enum tabs (j+1))).write 29
      (.present (.pair (.word j) (.word k)))) ?_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    intro b
    simpa only [ite_eq_left lt,eq] using! iter_eq H e tree tabs d j rows b
  exact go.trans (Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))

def done : Site Item Unit := ⟨21,[(4,bytes64 tree),(21,(integers rows).cell)],()⟩

theorem exhausted :
    (closure H).leads (loop e tree tabs d tabs.len rows) (done tree rows) := by
  have go : (closure H).leads (loop e tree tabs d tabs.len rows)
      (branch e tree tabs d tabs.len rows .absent) := by
    refine Code.hop 1 (m := fun b => ((closure H).before (loop e tree tabs d tabs.len rows)
      b 0 19).write 29 .absent) ?_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    intro b
    simpa only [ite_eq_right (Nat.lt_irrefl _)] using! iter_eq H e tree tabs d tabs.len rows b
  exact go.trans (Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,trivial⟩))

theorem final_value (b : Bank Item) :
    let m := (closure H).before (done tree rows) b 0 21
    m.slots 0 = Deferred.ok (tuple tree (integers rows)) := by
  dsimp only
  apply congrArg (Cell.data 0)
  funext i
  match i with
  | 0 =>
    change Cell.data 0 _ = Cell.data 0 _
    apply congrArg (Cell.data 0)
    funext j
    match j with
    | 0 | 1 | _+2 => rfl
  | _+1 => rfl

theorem finish :
    (closure H).agrees (loop e tree tabs d tabs.len rows)
      (Deferred.ok (tuple tree (integers rows))) () True := by
  apply (exhausted H e tree tabs d rows).agree
  refine (Code.ends (ans := Deferred.ok (tuple tree (integers rows))) (out := ()) 3 ?_).change (by simp)
  intro b
  rw [← final_value H tree rows b]
  rfl

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
