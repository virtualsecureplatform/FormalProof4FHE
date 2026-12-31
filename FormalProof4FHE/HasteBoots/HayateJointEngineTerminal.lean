module
public import FormalProof4FHE.HasteBoots.HayateJointEngineRow

@[expose] public section
/-! Evaluate sparse_terminal on its vector of vectors.
The loop uses a different number of terms for each stage and one
weight per stage. The target buffers are the actual VM arguments. -/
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

def indexed (f : Fin n → Slot) : ArrayView :=
  ⟨n,fun j => if h : j < n then f ⟨j,h⟩ else .empty⟩

def sumVec (x : Slot) (f : ℕ → Slot → K) :=
  match x with
  | .vector m get => ∑ j : Fin m, f j.val (get j.val)
  | _ => 0

theorem sum_indexed (get : Fin n → Slot) (f : ℕ → Slot → K) :
    sumVec (indexed get).cell f = ∑ j : Fin n, f j.val (get j) := by
  simp only [indexed,Slice.cell,sumVec,Fin.isLt,↓reduceDIte,Fin.eta]

theorem part_indexed (get : Fin n → Slot) (j : Fin n) :
    (indexed get).cell.part j.val = get j := by
  simp only [indexed,Slice.cell,Cell.part,j.isLt,↓reduceIte,↓reduceDIte,Fin.eta]

def term (s : Stage p) (k : Fin s.numRows) (scale : K) : Slot :=
  .custom (.term s.columns[(s.locate k).1.val].table.val (s.locate k).2.val scale)

def support (ss : Stages p) (ρ : K) :=
  indexed fun s : Fin ss.length =>
    (indexed fun j : Fin (ss.heights s) =>
      term ss[s.val] j (ρ ^ (WhirTableRows.offset ss.heights s + j.val))).cell

def weights (ss : Stages p) (γ : K) (xs : List K) :=
  indexed fun s : Fin ss.length => elem (factors ss γ xs (dim p) s)

def contribution (lift : Bool) (multi plain : Slot) : Slot → K
  | .custom (.term table row scale) => scale * atTarget lift multi plain table row
  | _ => 0

def sparse (sup ws : Slot) (lift : Bool) (multi plain : Slot) :=
  sumVec sup fun i ts => number (ws.part i) *
    sumVec ts (fun _ t => contribution lift multi plain t)

namespace Context
variable (c : Context p)

theorem term_eq (ok : c.lengths) (s : Stage p) (k : Fin s.numRows) (scale : K) :
    contribution p.layout.lift c.multi c.plain (term s k scale) =
      scale * Rust.elems r c.pf.targets.val (s.address k) :=
  congrArg (scale * ·) (c.at_target ok s.columns[(s.locate k).1.val].table (s.locate k).2)

theorem sparse_eq (ok : c.lengths) (ss : Stages p) (γ ρ : K) (xs : List K) :
    sparse (support ss ρ).cell (weights ss γ xs).cell p.layout.lift c.multi c.plain =
      terminal ss γ ρ xs (Rust.elems r c.pf.targets.val) (dim p) := by
  rw [sparse,support,weights,sum_indexed,terminal]
  apply sum_congr rfl
  intro s _
  rw [part_indexed,sum_indexed]
  change factors _ _ _ _ _ * _ = _
  apply congrArg (_ * ·)
  apply sum_congr rfl
  intro j _
  exact c.term_eq ok _ _ _

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
