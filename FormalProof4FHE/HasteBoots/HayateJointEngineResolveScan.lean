module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolvePack

@[expose] public section
/-! Step the count iterator. Show that len minus one selects the last running sum in the initialized offset vector. -/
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

open HayateRustGroups (Packed)
namespace Outer
variable (x : Args) (out : Option Packed) (gs : Packed)
variable (ys : List ℕ) (i v : ℕ)

def take (item : Slot) : Site Item Unit :=
  ⟨41,(41,item)::(scanning x gs ys i).keep,()⟩

theorem iter (b : Bank Item) :
    let m := (code H x (some gs)).before (scanning x gs ys i) b 0 40
    (code H x (some gs)).run (scanning x gs ys i) b 1 = Source.resume 41 41
      (if i < x.counts.len then some (.present (x.counts.get i),
        m.write 40 (.iter x.counts.len x.counts.get (i+1))) else some (.absent,m)) := rfl

theorem more (lt : i < x.counts.len) (eq : x.counts.get i = .word v) :
    (code H x (some gs)).leads (scanning x gs ys i)
      (take x gs ys (i+1) (.present (.word v))) := by
  let m := fun b => (code H x (some gs)).before (scanning x gs ys i) b 0 40
  refine Code.hop 1 (m := fun b => ((m b).write 40
    (.iter x.counts.len x.counts.get (i+1))).write 41 (.present (.word v))) ?_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  simpa only [ite_eq_left lt,eq] using! iter H x gs ys i b

def gathered : Site Item Unit := ⟨42,state x gs ys,()⟩

theorem done : (code H x (some gs)).leads (scanning x gs ys x.counts.len) (gathered x gs ys) := by
  have go : (code H x (some gs)).leads (scanning x gs ys x.counts.len)
      (take x gs ys x.counts.len .absent) := by
    refine Code.hop 1 (m := fun b => ((code H x (some gs)).before (scanning x gs ys x.counts.len)
      b 0 40).write 41 .absent) ?_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    intro b
    simpa only [ite_eq_right (Nat.lt_irrefl _)] using! iter H x gs ys x.counts.len b
  exact go.trans (Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))

def fetched : Site Item Unit :=
  ⟨47,(45,.word v)::(47,.word ys.sum)::(scanning x gs ys i).keep,()⟩

theorem last :
    (integers (partials ys)).get ys.length = .word ys.sum := by
  apply ofList_get
  rw [partials,List.getElem?_scanl,ite_eq_left le_rfl,List.take_length,← List.sum_eq_foldl]

theorem read_last (bound : ys.length < 2^64) :
    (code H x (some gs)).leads (take x gs ys i (.present (.word v))) (fetched x gs ys i v) := by
  let mem := fun b => (code H x (some gs)).before (take x gs ys i (.present (.word v))) b 2 45
  refine Code.hop 3 (m := fun b => (mem b).write 47 (.word ys.sum)) ?_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  let a := integers (partials ys)
  refine Code.call (id := 92) (args := [a.cell,.word ((a.len+2^64-1)%2^64)]) 2 45 rfl rfl ?_
  have len : a.len = ys.length+1 := partials_length ys
  have lt : ys.length < a.len := by omega
  have idx : (a.len+2^64-1)%2^64 = ys.length := by
    rw [len,JointVM.sub_one ys.length bound]
  rw [idx]
  change (if ys.length < a.len then some (a.get ys.length,mem b) else none) = _
  rw [ite_eq_left lt,show a.get ys.length = .word ys.sum from last ys]

end Outer

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
