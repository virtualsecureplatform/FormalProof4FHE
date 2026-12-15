module
public import FormalProof4FHE.HasteBoots.WhirHonestQueries

@[expose] public section
/-! Materialize only requested blocks, with one multiproof per group
and one for the mask tree. The roots use the original full tables. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestBase
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGroundQueries (answer)
open WhirHonestPrepare (success ensure_iff every)
open WhirMultiProof (plain)
open WhirHonestSiblings (Shape)
open WhirHonestTree (root proof verified)
open WhirHonestQueries (lookup)
open WhirGroupSlots (Blocks Key Info Table grouped)
open WhirOpeningRows (Flat lanes)
open WhirCacheAgreement (Commitments)
open WhirProofProgram (Base base)
noncomputable section

variable (w : World) (ctx : Digest) (t : Table) (rows : Blocks) (mask : Flat)

def tree (key : Key) := root w (fun i => plain ctx i) (grouped t rows key) 15

def maskRoot := root w (fun i => plain ctx i) (lanes mask) 15

def opening (js : List ℕ) : Base where
  rows r := js.map (rows r)
  masks := js.map mask
  paths := List.ofFn fun j : Fin t.keys.length =>
    proof w (fun i => plain ctx i) (grouped t rows (t.keys.get j)) 15 js
  maskPath := proof w (fun i => plain ctx i) (lanes mask) 15 js

theorem count (js : List ℕ) : (opening w ctx t rows mask js).paths.length = t.keys.length :=
  List.length_ofFn

theorem read_group (js : List ℕ) (ok : Shape 15 js) (key : Key) (i : ℕ) (mem : i ∈ js) :
    grouped t ((opening w ctx t rows mask js).blocks js) key i = grouped t rows key i := by
  funext j
  exact lookup (rows (WhirGroupSlots.member t key j.val)) 0 ok mem

theorem read_mask (js : List ℕ) (ok : Shape 15 js) (i : ℕ) (mem : i ∈ js) :
    lanes ((opening w ctx t rows mask js).mask js) i = lanes mask i := by
  have eq : (opening w ctx t rows mask js).mask js i = mask i := lookup mask 0 ok mem
  funext i j
  exact congrFun eq _

def Committed (d : Info) := ∀ key ∈ t.keys, WhirGroupSlots.root d key = tree w ctx t rows key

theorem accepted (d : Info) (c : Commitments) (committed : Committed w c.ctx t rows d)
    (js : List ℕ) (ok : Shape 15 js) :
    answer (base d c (maskRoot w c.ctx mask) t js (opening w c.ctx t rows mask js)) w = some () := by
  rw [base,ensure_iff,success]
  refine ⟨fun _ => List.length_map ..,(),?_,?_⟩
  · rw [every]
    intro j _
    have path : (opening w c.ctx t rows mask js).paths[j.val]?.getD [] =
        proof w (fun i => plain c.ctx i) (grouped t rows (t.keys.get j)) 15 js := by
      simp [opening,j.isLt]
    rw [path,committed _ (List.get_mem _ j)]
    exact verified w _ _ _ _ ok _ (read_group w c.ctx t rows mask js ok _)
  · rw [ensure_iff]
    exact ⟨List.length_map ..,verified w _ _ _ _ ok _ (read_mask w c.ctx t rows mask js ok)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestBase
