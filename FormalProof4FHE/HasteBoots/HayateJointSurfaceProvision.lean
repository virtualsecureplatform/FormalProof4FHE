module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceDescriptor

@[expose] public section
/-! Recompute the projected profile and both code tags and all four contexts with seven adaptive queries to the same byte oracle. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateDesign (Setup)
open NativeRootMessage (Digest)
open InputIndexedOracle (World Byte)
open NativeTranscript (utf8)
open Wire (Bytes)
open Wire.Replay.Single.Xof (hash)
open HayatePayload (ordinal)
open HayateProfileBytes (text products words tag)
open TranscriptFrame (littleEndian)
open ByteOracle.Xof.Deferred.Packed.Adaptive
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 36000
set_option exponentiation.threshold 1024

variable {L : ℕ} {a : Setup} {w : World}

namespace Inventory
open Wire.Replay.Parameters (bytes)
open InputIndexedOracle (shake)

structure Labels where
  tags : Tags
  id : Digest
  contexts : Fin 4 → Digest

def derive (H : Wire.Hash) (a : Setup) : Labels :=
  let t := (H (bytes a true),H (bytes a false))
  let id := H (preimage t)
  ⟨t,id,fun i => H (context id t i)⟩

/-- All four role contexts refer to the same descriptor. The code
addresses agree in pairs even though their role numbers differ. -/
theorem positions (H : Wire.Hash) (a : Setup) :
    let y := derive H a
    y.tags = (H (bytes a true),H (bytes a false)) ∧
    y.id = H (preimage y.tags) ∧
    ∀ i, y.contexts i = H (utf8 "hayate/prs/matrix/v1" ++ List.ofFn y.id ++
      List.ofFn (H (bytes a (decide (i.val < 2)))) ++ littleEndian 8 i.val) := by
  refine ⟨rfl,rfl,?_⟩
  intro i
  fin_cases i <;> rfl

def query (x : Bytes) : Program L Digest := fetch x fun v i => v i.val

theorem query_ok {x : Bytes} (room : fits L x) :
    Program.Gives (L := L) (query x) w (hash w x) 1 := by
  apply fetch_ok room
  refine ⟨64,?_⟩
  intro y h
  funext i
  change y i.val = shake w x (0 + i.val)
  rw [Nat.zero_add]
  exact h i.val i.isLt

def matrix (t : Tags) (id : Digest) : Program L Labels :=
  (query (context id t 0)).bind fun main =>
  (query (context id t 1)).bind fun helper =>
  (query (context id t 2)).bind fun key =>
  (query (context id t 3)).map fun last =>
    ⟨t,id,![main,helper,key,last]⟩

theorem matrix_ok (t : Tags) (id : Digest) :
    Program.Gives (L := L) (matrix t id) w
      ⟨t,id,fun i => hash w (context id t i)⟩ 4 := by
  have eq : (fun i => hash w (context id t i)) =
      ![hash w (context id t 0),hash w (context id t 1),hash w (context id t 2),
        hash w (context id t 3)] := by
    funext i
    fin_cases i <;> rfl
  rw [eq,matrix]
  refine (query_ok (context_fits L id t 0)).bind (j := 3) ?_
  refine (query_ok (context_fits L id t 1)).bind (j := 2) ?_
  refine (query_ok (context_fits L id t 2)).bind (j := 1) ?_
  exact Program.Gives.map _ (query_ok (context_fits L id t 3))

def load (a : Setup) : Program L Labels :=
  (query (bytes a false)).bind fun switching =>
  (query (bytes a true)).bind fun rotation =>
  let t := (rotation,switching)
  (query (preimage t)).bind (matrix t)

theorem load_ok (a : Setup) (w : World) (L : ℕ) :
    Program.Gives (L := L) (load a) w (derive (hash w) a) 7 := by
  rw [load]
  refine (query_ok (code_fits L a false)).bind (j := 6) ?_
  refine (query_ok (code_fits L a true)).bind (j := 5) ?_
  refine (query_ok (preimage_fits L _)).bind (j := 4) ?_
  exact matrix_ok _ _

end Inventory

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
