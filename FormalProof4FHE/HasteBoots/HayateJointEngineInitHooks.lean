module
public import FormalProof4FHE.HasteBoots.HayateJointEngineInitRows

@[expose] public section
/-! Instantiate begin on canonical stage inputs. The parent call accepts exactly the ordered claim fields, never the pending transcript as an input. -/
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

open HayateDeferredLayout (sub at_index)
open NativeUsizeMessage (Usize)
open HayateDeferredStages (Good count tables queries original)

def tableNames := items (fun ids => (ints ids).cell) c.u.claim.1

def transcriptArgs :=
  [c.job.geometry,c.parentAt,(ofList bytes64 (List.ofFn p.layout.commit)).cell,c.tableNames.cell,
    c.info.queries.cell,c.info.values.cell,bytes64 c.u.ctx]

def hooks : Deferred.Init.Hooks Item where
  classical _ := true
  canonical _ xs := Deferred.ok (Deferred.Init.columns 1 xs).cell
  values xs _ _ := Deferred.ok (Deferred.Init.columns 2 xs).cell
  layouts x _ _ _ _ := match x with
    | .data 1 g => Deferred.ok (g 0)
    | _ => Deferred.error
  start xs :=
    if xs = c.transcriptArgs then (.custom (.parent c.after),c.start) else (.empty,.empty)

def regular (s : HayateDeferredStages.Slot c.input) :=
  0 < (queries c.input s).val.length ∧
  (∀ q ∈ (queries c.input s).val, HayateDeferredLayout.QueryOK p.layout.lift q) ∧
  (HayateDeferredStages.original c.input s).val.length = (tables c.input s).length ∧
  ∀ j : HayateDeferredStages.Pos c.input s,
    let rows := sub (HayateDeferredStages.original c.input s) j.val
    rows.val.length = (queries c.input s).val.length ∧
      ∀ k : Fin (queries c.input s).val.length,
        let v := sub rows k.val
        v.val.length = 8 ∧ HayateDeferredLayout.Canonical v

theorem regular_of (h : c.admissible) (s : HayateDeferredStages.Slot c.input) : c.regular s := by
  have data := h.stage s
  refine ⟨data.asked,data.shape,data.parent,fun j => ⟨(data.checked j).parent,fun k => ?_⟩⟩
  have val := (data.checked j).valid k
  exact ⟨val.2.1,val.2.2.2.1⟩

/-- The two helper projections act on canonical stage data. The original
reader checks the query shape, canonical matrix and value entries, layout
and physical rows. Only the input part is needed by this machine. -/
structure Prepared : Prop where
  initial : c.beginOK
  stage : ∀ s, c.regular s
  order : Deferred.Init.wellPlaced c.job
  queries : c.u.claim.2.1.val.length = c.u.claim.1.val.length
  values : c.u.claim.2.2.val.length = c.u.claim.1.val.length
  lifted : p.layout.lift = true → c.u.explicit = true ∧
    Deferred.Init.physical c.layout = c.info.counts
  switching : p.layout.lift = false → c.info.counts = Deferred.Init.ones c.job.roots.len

def InputMode := (p.layout.lift = true → c.u.explicit = true) ∧
    (p.layout.lift = false → p.layout.cap = 1)

theorem prepared_of (profile : c.InputMode) (h : c.guards) : c.Prepared := by
  have good := h.2.1
  exact ⟨h.1.1.1,c.regular_of good,c.stage_order good,good.questions,good.values,
    fun mode => ⟨profile.1 mode,c.lift_count mode good⟩,
    fun mode => c.plain_count h.1.2.choose (profile.2 mode)⟩

theorem args_eq : Deferred.Init.arguments c.job c.parentAt c.info.queries c.info.values =
    c.transcriptArgs := by
  rw [Deferred.Init.arguments,c.index_sets,c.root_ids]
  rfl

theorem fork_eq :
    c.hooks.start (Deferred.Init.arguments c.job c.parentAt c.info.queries c.info.values) =
      (c.init.parent,c.start) := by
  rw [args_eq,hooks]
  exact ite_eq_left rfl

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
