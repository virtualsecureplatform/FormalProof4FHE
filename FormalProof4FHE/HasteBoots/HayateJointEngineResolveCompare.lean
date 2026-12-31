module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveIter

@[expose] public section
/-! Compute the slot digest, check the selected root index and compare the two digests at the Rust branch. -/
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

def hashed (h : Digest) : Site Item Unit :=
  ⟨25,(34,.word k)::(37,bytes64 h)::memory e tree tabs d (j+1) rows,()⟩

theorem hash_slot (s : Fin (2^32)) :
    (closure H).leads (visit e tree tabs d s.val k rows)
      (hashed e tree tabs d s.val k rows (H (slotInput d s))) := by
  let mem := fun b => (closure H).before (visit e tree tabs d s.val k rows) b 0 22
  refine Code.hop 1 (m := fun b => (mem b).write 37 (bytes64 (H (slotInput d s)))) ?_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  refine Code.call (id := 470) (args := [bytes64 d,.word (s.val % 2^32)]) 0 22 rfl rfl ?_
  change (DirectoryHash.hashSlot H d (s.val % 2^32)).map (fun v => (v,mem b)) = _
  rw [Nat.mod_eq_of_lt s.isLt,DirectoryHash.hashSlot,DirectoryHash.slot_return H d s]
  rfl

def checked (h : Digest) : Site Item Unit :=
  ⟨27,(34,.word k)::(36,bytes64 h)::(42,.word k)::memory e tree tabs d (j+1) rows,()⟩

theorem bounds (h : Digest) (lt : k < e.roots.len) :
    (closure H).leads (hashed e tree tabs d j k rows h) (checked e tree tabs d j k rows h) := by
  let s := hashed e tree tabs d j k rows h
  let m := fun b => (closure H).before s b 0 25
  refine Code.hop 1 (m := m) ?_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  change (if decide (k < e.roots.len) = true then Progress.atBlock 27 (m b) else .stopped) = _
  rw [ite_eq_left (decide_eq_true lt)]
  rfl

def verdict (diff : Bool) : Site Item Unit :=
  ⟨28,(34,.word k)::(35,.flag diff)::memory e tree tabs d (j+1) rows,()⟩

theorem compare (h c : Digest) (lt : k < e.roots.len) (read : e.roots.get k = root c) :
    (closure H).leads (checked e tree tabs d j k rows h)
      (verdict e tree tabs d j k rows (decide (h ≠ c))) := by
  let s := checked e tree tabs d j k rows h
  let mem := fun b => (closure H).before s b 0 27
  refine Code.hop 1 (m := fun b => (mem b).write 35 (.flag (decide (h ≠ c)))) ?_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  refine Code.call (id := 471) (args := [bytes64 h,bytes64 c]) 0 27 rfl ?_ rfl
  let bank := Bank.update (closure H).vm.globals (s.load b).slots
    (((Library.resolveGroup.blocks.find? (fun z => z.number == 27)).map
      (fun z => z.body.take 2)).getD [])
  have eq : bank 67 = root c := by
    change (if k < e.roots.len then e.roots.get k else .empty) = _
    rw [ite_eq_left lt,read]
  have arg : (mem b).slots 41 = bytes64 c := by
    change ((bank 67).deref bank).field 0 = _
    rw [eq]
    rfl
  rw [← arg]
  rfl

theorem test_slot (s : Fin (2^32)) (c : Digest) (lt : k < e.roots.len) (read : e.roots.get k = root c) :
    (closure H).leads (visit e tree tabs d s.val k rows)
      (verdict e tree tabs d s.val k rows (decide (H (slotInput d s) ≠ c))) :=
  (hash_slot H e tree tabs d k rows s).trans
    ((bounds H e tree tabs d s.val k rows _ lt).trans
      (compare H e tree tabs d s.val k rows _ _ lt read))

def wrong : Slot := .present .absent

theorem reject :
    (closure H).agrees (verdict e tree tabs d j k rows true) wrong () True := by
  refine (Code.ends (ans := wrong) (out := ()) 5 ?_).change (by simp)
  intro b
  change Progress.returned (Cell.data 1 _) () = Progress.returned (Cell.data 1 _) ()
  congr 2
  funext i
  match i with
  | 0 =>
    apply congrArg (Cell.data 0)
    funext j
    match j with
    | 0 | _+1 => rfl
  | _+1 => rfl

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
