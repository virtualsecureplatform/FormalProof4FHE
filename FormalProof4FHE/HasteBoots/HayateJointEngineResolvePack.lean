module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveLengths

@[expose] public section
/-! Identify all three slices at the shared packing call, propagate failure, and load the boxed initial zero into the offset vector. -/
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

def core : Live Item := [(2,bytes64 x.ctx),(3,x.roots.cell),(4,x.counts.cell)]
def packed : Site Item Unit := ⟨21,(18,groups out)::core x,()⟩

theorem pack (eq : x.trees.len = x.roots.len) (same : x.roots.len = x.counts.len) :
    (code H x out).leads x.entry (packed x out) := by
  apply ((trees H x out eq).trans (counts H x out same)).trans
  let mem := fun b => (code H x out).before (ready x) b 3 19
  refine Code.hop 4 (m := fun b => (mem b).write 18 (groups out)) ?_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  refine Code.call (id := 82) (args := x.pack) 3 19 rfl rfl ?_
  exact Engine.checked_eq x.pack (some (groups out,mem b))

theorem pack_fail : run H x none = some wrong := by
  by_cases h : x.trees.len = x.roots.len ∧ x.roots.len = x.counts.len
  · have fail : (code H x none).agrees (packed x none) wrong () True := by
      refine (Code.ends (ans := wrong) (out := ()) 6 ?_).change (by simp)
      intro b
      rfl
    rw [run,Code.reached ((pack H x none h.1 h.2).agree fail)]
    rfl
  exact length_fail H x none h

def initial : Site Item Unit := ⟨27,(16,(Index.list gs).cell)::core x,()⟩

theorem unpack :
    (code H x (some gs)).leads (packed x (some gs)) (initial x gs) :=
  Code.path 3 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)

def state (ys : List ℕ) : Live Item :=
  (16,(Index.list gs).cell)::(35,(integers (partials ys)).cell)::core x

def scanning (ys : List ℕ) (i : ℕ) : Site Item Unit :=
  ⟨40,(40,.iter x.counts.len x.counts.get i)::state x gs ys,()⟩

theorem allocated :
    (code H x (some gs)).leads (initial x gs) (scanning x gs [] 0) := by
  have init : partials [] = [0] := by simp [partials]
  have same : state x gs [] =
      (16,(Index.list gs).cell)::(35,(integers [0]).cell)::core x := by rw [state,init]
  rw [scanning,same]
  exact Code.path 4 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem enter (eq : x.trees.len = x.roots.len) (same : x.roots.len = x.counts.len) :
    (code H x (some gs)).leads x.entry (scanning x gs [] 0) :=
  (pack H x _ eq same).trans ((unpack H x gs).trans (allocated H x gs))

end Outer

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
