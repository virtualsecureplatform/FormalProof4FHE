module
public import FormalProof4FHE.HasteBoots.HayateJointEngineSizes

@[expose] public section
/-! Read a target in the source representation. In the
plain branch each table has one physical row. Lifted rows are read
by two successive slice lookups. -/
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

def number : Slot → K
  | .custom (.field x) => x
  | .custom (.scalar y) => value y
  | _ => 0

def atTarget (lift : Bool) (multi plain : Slot) (i j : ℕ) : K :=
  if lift then number ((multi.part i).part j) else number (plain.part i)

theorem target_number (ys : List Sextic) (j : Fin n) :
    number ((ofList put ys).get j.val) = Rust.elems n ys j := by
  simp only [ofList,Rust.elems,Rust.takeN,List.getElem?_map]
  cases ys[j.val]? <;> rfl

theorem plain_slot (plain : p.layout.lift = false) (i : Fin p.count) (j : Fin (p.layout.rows i)) :
    (p.global i j).val = i.val := by
  have all := p.layout.single plain
  have one : j.val < 1 := j.isLt.trans_eq (all i)
  rw [p.offset]
  simp [WhirTableRows.offset,all,show j.val = 0 by omega]

namespace Context
variable (c : Context p)

def multi := if p.layout.lift then c.split.cell else emptySlice
def plain := if p.layout.lift then emptySlice else c.job.targets.cell

theorem split_len : c.split.len = p.count := by
  change (segments c.job.targets.get 0 (List.ofFn p.layout.rows)).length = _
  rw [segment_order,List.length_ofFn]

theorem at_target (ok : c.lengths) (i : Fin p.count) (j : Fin (p.layout.rows i)) :
    atTarget p.layout.lift c.multi c.plain i.val j.val =
      Rust.elems r c.pf.targets.val (p.global i j) := by
  rw [← target_number]
  cases h : p.layout.lift with
  | false =>
    have lt : i.val < c.job.targets.len := by
      change i.val < c.pf.targets.val.length
      rw [ok.2,← plain_slot h i j]
      exact (p.global i j).isLt
    rw [plain_slot h i j,atTarget,plain,h]
    change number (if i.val < c.job.targets.len then c.job.targets.get i.val else .empty) = _
    rw [ite_eq_left lt]
    rfl
  | true =>
    rw [atTarget,multi,h]
    change number ((if i.val < c.split.len then c.split.get i.val else .empty).part j.val) = _
    rw [ite_eq_left (by rw [split_len]; exact i.isLt)]
    rw [split,row_slice,Cell.part,ite_eq_left j.isLt,p.offset]
    rfl

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
