module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveLayout

@[expose] public section
/-! Replace service calls 1 and 11 by their extracted normal executions. Derive the size guard from the machine before using any assumption on target length. -/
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

open HayateRustGroups (Packed Prefix)
open Resolution.Outer (Args)
namespace Context
variable (c : Context p)

def resolveRead (out : Option Packed) (id : ℕ) (args : List Slot) (h : Record) : Read :=
  if id = 11 then
    Engine.checked args [c.resolveArgs.directory,bytes64 c.resolveArgs.ctx,
      c.resolveArgs.roots.cell,c.resolveArgs.counts.cell] ((c.resolvedWith out).map fun z => (z,h))
  else c.read id args h

def source (out : Option Packed) : Service Item Record := ⟨empty,c.resolveRead out,c.modify⟩

def execute (out : Option Packed) (t : Cursor) (s y : Transcript) :=
  (Deferred.program (c.source out)).attempts c.entry (fun _ => .empty) .absent (.returned t s y)

theorem resolveRead_eq (ok : c.lengths) : c.resolveRead c.indices = c.read := by
  funext id args h
  rw [resolveRead]
  split
  · subst id
    rw [c.resolved_eq ok.2]
    rfl
  rfl

theorem source_eq (ready : c.Prepared) (ok : c.lengths) : c.source c.indices = c.service := by
  rw [source,c.resolveRead_eq ok,c.modify_eq ready]
  rfl

variable (out : Option Packed)

theorem source_init (ready : c.Prepared) :
    (Deferred.program (c.source out)).leads c.entry c.atSize := by
  have first := (begin_call (c.source out) c.job Record.initial c.parentAt).pass
    (y := (Deferred.ok (c.info.cell c.start),c.init.parent,.initial)) (by
      change c.modify 1 c.parentAt [c.job.params,c.job.roots.cell,c.job.stages.cell,c.job.supplied]
        .initial = _
      rw [c.modify_eq ready]
      change c.setupCall c.beginArgs .initial = _
      rw [setupCall,checked_eq,passed,ite_eq_left ready.initial])
  have second := (whir (c.source out) Record.initial c.start c.init).pass
    (y := (shapeAt (dim p) empty,.initial)) (by
      change c.read 4 [c.job.geometry] .initial = _
      rw [read,checked_eq])
  exact first.trans ((prepared (c.source out) Record.initial c.start c.init).trans
    (second.trans (summed (c.source out) Record.initial c.start c.init (dim p) empty)))

theorem source_sizes (ready : c.Prepared) :
    Deferred.guard (Deferred.program (c.source out)) c.entry c.lengths c.atDirectory := by
  have step := c.source_init out ready
  have next : Deferred.guard (Deferred.program (c.source out)) c.atSize c.lengths c.atDirectory := by
    rw [← c.lengths_iff]
    exact dimensions (c.source out) Record.initial c.start c.init (dim p)
  exact ⟨fun h => step.trans (next.1 h),fun h => fail_before step (next.2 h)⟩

variable {t : Cursor} {s y : Transcript}

theorem executed_lengths (ready : c.Prepared) (ok : c.execute out t s y) : c.lengths := by
  by_contra bad
  exact ((c.source_sizes out ready).2 bad _ _).mp ok

theorem error_from (bad : c.resolvedWith out = some Deferred.error) (ready : c.Prepared) : ¬ c.execute out t s y := by
  intro pass
  have go := (c.source_sizes out ready).1 (c.executed_lengths out ready pass)
  have err := (Deferred.resolve (c.source out) Record.initial c.start c.init (dim p)).pass
    (y := (Deferred.error,.initial)) (by
      change c.resolveRead out 11 [c.job.directory,c.job.context,c.job.roots.cell,c.info.counts.cell]
        .initial = _
      rw [resolveRead,ite_eq_left rfl,bad]
      exact Engine.checked_eq _ _)
  exact (fail_before (go.trans err)
    (resolve_err (c.source out) Record.initial c.start c.init (dim p)) _ _).mp pass

theorem error_reject (ready : c.Prepared) : ¬ c.execute none t s y :=
  c.error_from none c.resolved_none ready

theorem executed_trees (ready : c.Prepared) (ok : c.execute out t s y) :
    c.pf.directory.trees.val.length = p.count := by
  have eq : c.resolveArgs.trees.len = c.resolveArgs.roots.len ∧
      c.resolveArgs.roots.len = c.resolveArgs.counts.len := by
    by_contra ne
    apply c.error_from out _ ready ok
    rw [resolvedWith,Resolution.Outer.length_fail _ _ out ne]
    rfl
  exact eq.1.trans c.roots_length

theorem execute_iff (profile : c.InputMode) (t : Cursor) (s y : Transcript) :
    (c.Prepared ∧ c.execute c.indices t s y) ↔ c.accepts t s y := by
  constructor
  · rintro ⟨ready,pass⟩
    have len := c.executed_lengths _ ready pass
    rw [execute,c.source_eq ready len] at pass
    exact pass
  intro pass
  have good := ((c.accepts_iff ..).mp pass).1
  have ready := c.prepared_of profile good
  refine ⟨ready,?_⟩
  rw [execute,c.source_eq ready good.1.1.2]
  exact pass

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
