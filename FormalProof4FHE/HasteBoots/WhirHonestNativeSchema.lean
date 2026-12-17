module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeSlots
public import FormalProof4FHE.HasteBoots.WhirHonestNativeBanks

@[expose] public section
/-! Installed GKR data for the native comparison tables. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeSchema
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open WhirHonestNativeSlots (rotation switching brColumn ksColumn br_entry ks_entry)
open WhirHonestNativeComparisons (br ks rotation_member switching_member)
open WhirHonestNativeLookup (Tables keys)
open WhirHonestNativeBanks (left right)
open WhirHonestNativeProjection (data)
open WhirGkrTerminal (Data)
open WhirHonestColumns (entry)
open WhirLookupLayout (Req)
noncomputable section

def index {sizes : List ℕ} (t : Tables sizes) (i : Req (keys t)) : Fin sizes.length :=
  ⟨i.val,i.isLt.trans_le (show (keys t).length = sizes.length from List.length_ofFn).le⟩

theorem table {sizes : List ℕ} (t : Tables sizes) (i : Req (keys t)) :
    ((keys t).get i).table = List.ofFn (t (index t i)) := by
  exact congrArg WhirLookupLayout.Key.table (List.get_ofFn
    (fun j => (⟨1,List.ofFn (t j)⟩ : WhirLookupLayout.Key)) i)

def blind (roots : Fin 18 → Digest) : Data (WhirHonestNativeLookup.br br) :=
  { data (left br roots) with columns := fun i => brColumn (index br i) }

def switchBank (roots : Fin 25 → Digest) : Data (WhirHonestNativeLookup.ks ks) :=
  { data (right ks roots) with columns := fun i => ksColumn (index ks i) }

theorem blind_member (roots : Fin 18 → Digest) (x : Fin 2 → Goldilocks)
    (i : Req (keys br)) :
    entry (rotation x) ((blind roots).columns i) ∈ ((keys br).get i).table := by
  rw [table]
  change entry (rotation x) (brColumn _) ∈ _
  rw [br_entry]
  exact rotation_member _ _

theorem switch_member (roots : Fin 25 → Digest) (x : Goldilocks) (i : Req (keys ks)) :
    entry (switching x) ((switchBank roots).columns i) ∈ ((keys ks).get i).table := by
  rw [table]
  change entry (switching x) (ksColumn _) ∈ _
  rw [ks_entry]
  exact switching_member _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeSchema
