module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveReturn

@[expose] public section
/-! Recover the exact packing output from the three proof slices. The packing condition makes no reference to claimed targets, slot digests or the challenge. -/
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

def tables := Vectors.tables c.original c.pf

def resolveArgs : Args where
  trees := items bytes64 c.pf.directory.trees
  slots := ints c.pf.directory.slots
  sizes := ints c.pf.directory.sizes
  ctx := c.u.ctx
  roots := c.job.roots
  counts := c.info.counts

structure Packing : Prop where
  trees : c.pf.directory.trees.val.length = p.count
  slots : c.pf.directory.slots.val.length = p.count
  sizes : c.pf.directory.sizes.val.length = p.count
  valid : WhirTableSlots.Valid c.tables p.layout.cap

def indices : Option Packed :=
  if h : c.Packing then some (Resolution.Index.indices c.tables h.valid) else none

theorem packing (d : c.Dimensions) : c.Packing :=
  ⟨d.trees,d.slots,d.sizes,d.valid⟩

theorem packed_dimensions (h : c.Packing) (target : c.pf.targets.val.length = r) : c.Dimensions :=
  ⟨h.trees,h.slots,h.sizes,target.trans p.size.symm,
    (Directory.checks_iff c.tables).mpr h.valid⟩

theorem trace_indices {gs : Packed} {left : ℕ}
    (trees : c.pf.directory.trees.val.length = p.count)
    (slots : c.pf.directory.slots.val.length = p.count)
    (sizes : c.pf.directory.sizes.val.length = p.count)
    (pos : 0 < p.count) (heights : ∀ i, 0 < p.layout.rows i ∧ p.layout.rows i ≤ p.layout.cap)
    (trace : Prefix c.tables p.count left gs) :
    c.indices = some gs := by
  have h : c.Packing := ⟨trees,slots,sizes,trace.valid pos heights⟩
  rw [indices,dite_eq_left h,Resolution.Index.packed _ h.valid trace]

theorem loaded_groups (d : c.Dimensions) :
    groups (Directory.layout c.tables d.valid) = c.directory := by
  have transport {m n : ℕ} (eq : m = n) (l : Joint.Layout m) :
      groups l = groups (cast (congrArg Joint.Layout eq) l) := by
    subst n
    rfl
  rw [directory,dite_eq_left d]
  exact transport c.original.total _

def eraseError : Slot → Slot
  | .data 1 _ => Deferred.error
  | z => z

def resolvedWith (out : Option Packed) : Option Slot :=
  (Resolution.Outer.run (Single.Xof.hash c.W) c.resolveArgs out).map eraseError

theorem resolved_none : c.resolvedWith none = some Deferred.error := by
  rw [resolvedWith,Resolution.Outer.pack_fail]
  rfl

theorem resolved_eq (target : c.pf.targets.val.length = r) :
    c.resolvedWith c.indices = some (passed c.Resolved c.directory.cell) := by
  by_cases h : c.Packing
  · have d := c.packed_dimensions h target
    have eq := Resolution.Outer.result (Single.Xof.hash c.W) c.resolveArgs c.tables
      d.valid c.fit h.trees rfl rfl rfl p.fits (by change p.layout.size < _; rw [p.size]; exact c.width_fit)
    rw [resolvedWith,indices,dite_eq_left h,eq,c.loaded_groups d,passed]
    have iff : c.Resolved ↔ Directory.resolve c.tables d.valid c.fit (Single.Xof.hash c.W) :=
      ⟨fun ⟨_,ok⟩ => ok,fun ok => ⟨d,ok⟩⟩
    by_cases ok : c.Resolved
    · rw [ite_eq_left ok,ite_eq_left (iff.mp ok)]
      rfl
    rw [ite_eq_right ok,ite_eq_right (mt iff.mpr ok)]
    rfl
  have no : ¬c.Resolved := fun ⟨d,_⟩ => h (c.packing d)
  rw [indices,dite_eq_right h,resolved_none,passed,ite_eq_right no]

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
