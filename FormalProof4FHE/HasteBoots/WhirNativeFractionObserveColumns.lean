module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveTree

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveColumns
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

open WhirHonestCompleteColumns (Data desc columns tree)
open WhirLiftCache (Groups column)
open WhirVeilWire (blocks)
open NativeRootMessage (Digest)

variable {g r : ℕ} (G : Groups g r) (src : Data G) (ctx : Digest) (key : Input)

theorem descriptors : Stable (fun w => desc G src w) := by
  apply vector
  intro i w
  filter_upwards [WhirNativeFractionObserveTree.root (column (G.group i).ctx)
    (src.vals i) 19 w] with u eq
  simp only [desc,eq]

theorem paths : Stable (fun w => fun i => WhirHonestTree.proof w (column (G.group i).ctx)
    (src.vals i) 19 (blocks key)) :=
  vector fun _ => WhirNativeFractionObserveTree.proof _ _ _ _

theorem payload : Stable (fun w => columns G src w ctx key) := by
  intro w
  filter_upwards [descriptors G src w,paths G src key w,
    WhirNativeFractionObserveTree.proof (column ctx) src.mask 19 (blocks key) w]
    with u eq ps aux
  unfold columns
  rw [eq,ps,aux]

theorem maskRoot : Stable (fun w => tree G src w ctx) :=
  WhirNativeFractionObserveTree.root _ _ _

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveColumns
