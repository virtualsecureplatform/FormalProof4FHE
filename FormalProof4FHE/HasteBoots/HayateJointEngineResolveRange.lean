module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveCompare

@[expose] public section
/-! Read both entries of the checked prefix array and append the half-open interval for this table. The second index cannot wrap. -/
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

def first (n : ℕ) : Site Item Unit :=
  ⟨32,(34,.word k)::(48,.ptr 21)::(51,.word n)::memory e tree tabs d (j+1) rows,()⟩

def second (l u : ℕ) : Site Item Unit :=
  ⟨34,(48,.ptr 21)::(50,.word l)::(55,.word u)::memory e tree tabs d (j+1) rows,()⟩

theorem read_first (n : ℕ) (lt : k < e.offsets.len) (eq : e.offsets.get k = .word n) :
    (closure H).leads (verdict e tree tabs d j k rows false) (first e tree tabs d j k rows n) := by
  let mem := fun b => (closure H).before (verdict e tree tabs d j k rows false) b 1 30
  refine Code.hop 2 (m := fun b => (mem b).write 51 (.word n)) ?_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  refine Code.call (id := 92) (args := [e.offsets.cell,.word k]) 1 30 rfl rfl ?_
  change (if k < e.offsets.len then some (e.offsets.get k,mem b) else none) = _
  rw [ite_eq_left lt,eq]

theorem read_second (l u : ℕ) (fit : k+1 < 2^64)
    (lt : k+1 < e.offsets.len) (eq : e.offsets.get (k+1) = .word u) :
    (closure H).leads (first e tree tabs d j k rows l) (second e tree tabs d j rows l u) := by
  let mem := fun b => (closure H).before (first e tree tabs d j k rows l) b 0 32
  refine Code.hop 1 (m := fun b => (mem b).write 55 (.word u)) ?_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  refine Code.call (id := 92) (args := [e.offsets.cell,.word ((k+1) % 2^64)]) 0 32 rfl rfl ?_
  change (if (k+1) % 2^64 < e.offsets.len then some (e.offsets.get ((k+1) % 2^64),mem b) else none) = _
  rw [Nat.mod_eq_of_lt fit,ite_eq_left lt,eq]

theorem append (l n : ℕ) :
    (closure H).leads (second e tree tabs d j rows l (l+n))
      (loop e tree tabs d (j+1) (rows ++ List.range' l n)) := by
  have go : (closure H).leads (second e tree tabs d j rows l (l+n))
      (loop e tree tabs d (j+1) (Deferred.Init.indexes (integers rows).cell ++
        List.range' l (l+n-l))) :=
    Code.path 2 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  rw [integers_eq,Nat.add_sub_cancel_left] at go
  exact go

theorem extend (l n : ℕ) (fit : k+1 < 2^64) (lt : k+1 < e.offsets.len)
    (low : e.offsets.get k = .word l) (high : e.offsets.get (k+1) = .word (l+n)) :
    (closure H).leads (verdict e tree tabs d j k rows false)
      (loop e tree tabs d (j+1) (rows ++ List.range' l n)) :=
  (read_first H e tree tabs d j k rows l (by omega) low).trans
    ((read_second H e tree tabs d j k rows l (l+n) fit lt high).trans
      (append H e tree tabs d j rows l n))

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
