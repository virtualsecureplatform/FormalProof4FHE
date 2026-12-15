module
public import FormalProof4FHE.HasteBoots.WhirHonestRootProgram

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestRootSelector
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open WhirHonestRootProgram (Computes computed program hash)
open WhirHonestLayout (Layout info tree)
open WhirGroupSlots (Blocks)
open WhirMultiProof (plain bound)
open WhirHonestRound (commitments)
noncomputable section

variable (l : Layout) (ctx : Digest) (rows : Blocks)

namespace Row
variable (idx : WhirGroupSlots.Row)

def cost := (2^16-1 : ℕ) + if (l.width idx).val = 1 ∧ (l.slot idx).val = 0 then 0 else 1

def finish (d : Digest) : Program Digest :=
  if (l.width idx).val = 1 ∧ (l.slot idx).val = 0 then .pure d
  else hash (bound ctx ⟨d,l.slot idx,l.width idx⟩)

def merkle := program (fun i => plain ctx i)
  (fun i (j : Fin (l.width idx).val) => rows (l.order idx j.val) i) 15

def selector := OracleProgram.bind (merkle l ctx rows idx) (finish l ctx idx)

theorem exact_cost (w : World) :
    Computes w (selector l ctx rows idx) ((commitments w ctx (info l w ctx rows)).roots idx) (cost l idx) := by
  have h : Computes w (merkle l ctx rows idx) (tree l w ctx rows idx) (2^16-1) :=
    computed w (fun i => plain ctx i)
      (fun i (j : Fin (l.width idx).val) => rows (l.order idx j.val) i) 15
  unfold Computes selector
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  simp only [h.1,List.length_append,h.2,finish,cost,commitments,info]
  by_cases h0 : (l.width idx).val = 1 ∧ (l.slot idx).val = 0 <;>
    simp only [h0,ite_false] <;> exact ⟨rfl,rfl⟩

end Row

def cost := Row.cost l 0
def finish := Row.finish l ctx 0
def merkle := Row.merkle l ctx rows 0
def selector := Row.selector l ctx rows 0

theorem exact_cost (w : World) :
    Computes w (selector l ctx rows) ((commitments w ctx (info l w ctx rows)).roots 0) (cost l) :=
  Row.exact_cost l ctx rows 0 w

theorem single_cost : cost WhirHonestLayout.standalone = 65535 := by decide +kernel

theorem cap : cost l ≤ 65536 := by
  unfold cost Row.cost
  split <;> decide

end
end FormalProof4FHE.HasteBoots.WhirHonestRootSelector
