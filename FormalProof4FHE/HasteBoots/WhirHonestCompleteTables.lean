module
public import FormalProof4FHE.HasteBoots.WhirHonestCompletePair

@[expose] public section
/-! Serialize the generated wire with one authentication path per physical tree. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteTables
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirTableWire (Layout layout Payload wire)
open WhirTableSlots (order index shared)
open WhirLiftCache (Block column)
open WhirHonestCompleteColumns (Data desc columns)
open WhirHonestTree (layer proof)
open WhirMainWire (Wire)
open scoped Classical
noncomputable section

variable {m r : ℕ} (a : Layout m r) (opened : ∀ i, ℕ → Block (a.tables.rows i) 1)
    (mask : ℕ → Block 4 1) (w : World) (ctx : Digest) (key : Input)

def src : Data (layout a) :=
  ⟨WhirTableRows.concatenate a.tables a.valid opened,fun i => (a.tables.desc i).slot,
    fun i => (a.tables.desc i).count,mask⟩

def leaves (i : Fin m) := layer w (column a.tables.ctx)
  (WhirTableRows.concatenate a.tables a.valid opened i)

theorem same (i j : Fin m) (eq : index a.tables i = index a.tables j) :
    leaves a opened w i = leaves a opened w j := by
  funext b
  unfold leaves layer
  rw [WhirTableBytes.encoded,WhirTableBytes.encoded,
    WhirTableProof.same_flat _ _ _ ((shared a.tables i j).mp eq)]

def paths (j : Fin (order a.tables).length) :=
  if h : ∃ i, index a.tables i = j.val then
    WhirHonestTree.path w 19 0 (leaves a opened w h.choose) (WhirVeilWire.blocks key)
  else []

theorem sharedPaths : WhirTableProof.path a.tables (paths a opened w key) =
    (columns (layout a) (src a opened mask) w ctx key).paths := by
  funext i
  let h : ∃ j, index a.tables j = index a.tables i := ⟨i,rfl⟩
  unfold WhirTableProof.path paths
  rw [dite_eq_left h,same a opened w h.choose i h.choose_spec]
  rfl

def write (data : Wire (layout a)) : Payload a.tables :=
  ⟨opened,paths a opened w key,mask,data.columns.aux,data.otp,data.tail,data.first,
    data.tree,data.values,data.quot,data.second,data.op1,data.third,data.op2,data.polys,data.proof⟩

theorem decoded (data : Wire (layout a))
    (roots : a.tables.desc = desc (layout a) (src a opened mask) w)
    (cols : data.columns = columns (layout a) (src a opened mask) w ctx key) :
    wire a (write a opened mask w key data) = data := by
  have eq : (wire a (write a opened mask w key data)).columns = data.columns := by
    change (⟨WhirTableRows.concatenate a.tables a.valid opened,a.tables.desc,WhirTableProof.path a.tables (paths a opened w key),mask,data.columns.aux⟩ :
      WhirMainColumns.Columns (layout a)) = _
    rw [roots,sharedPaths a opened mask w ctx key,cols]
    rfl
  exact congrArg (fun c => (⟨data.otp,data.tail,data.first,c,data.tree,data.values,data.quot,
    data.second,data.op1,data.third,data.op2,data.polys,data.proof⟩ : Wire (layout a))) eq

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteTables
