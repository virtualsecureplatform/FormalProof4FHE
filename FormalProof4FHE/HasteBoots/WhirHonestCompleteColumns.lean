module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteMiddle

@[expose] public section
/-! Commit the main groups and mask and construct all queried authentication paths. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteColumns
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGroundQueries (answer)
open WhirMainColumns (Columns)
open WhirLiftCache (Groups Block column bound)
open WhirMultiProof (Descriptor)
open WhirHonestTree (digest root proof hashed verified)
open WhirHonestPrepare (success every ensure_iff)
open WhirVeilWire (blocks)
open WhirHonestSiblings (Shape)
noncomputable section

variable {g r : ℕ} (G : Groups g r)

structure Data where
  vals : ∀ i, ℕ → Block (G.group i).rows 1
  slot : Fin g → Fin (2^32)
  count : Fin g → Fin (2^32)
  mask : ℕ → Block 4 1

variable (src : Data G) (w : World) (ctx : Digest) (key : Input)

def desc (i : Fin g) : Descriptor :=
  ⟨root w (column (G.group i).ctx) (src.vals i) 19,src.slot i,src.count i⟩

def tree := root w (column ctx) src.mask 19

def columns : Columns G where
  vals := src.vals
  desc := desc G src w
  paths i := proof w (column (G.group i).ctx) (src.vals i) 19 (blocks key)
  mask := src.mask
  aux := proof w (column ctx) src.mask 19 (blocks key)

def Bound := ∀ i, digest w (bound (G.group i).ctx (desc G src w i)) = (G.group i).commit

theorem accepted (ok : Bound G src w) (shape : Shape 19 (blocks key)) :
    answer (WhirMainChecks.columns G (columns G src w ctx key) ctx (tree G src w ctx) key) w =
      some () := by
  rw [WhirMainChecks.columns,success]
  refine ⟨(),?_,verified _ _ _ _ _ shape _ (fun _ _ => rfl)⟩
  rw [every]
  intro i _
  rw [WhirMainChecks.group,success]
  refine ⟨_,hashed _ _,?_⟩
  rw [ensure_iff]
  exact ⟨ok i,verified _ _ _ _ _ shape _ (fun _ _ => rfl)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteColumns
