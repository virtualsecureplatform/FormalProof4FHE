module
public import FormalProof4FHE.HasteBoots.WhirHonestGateLayout
public import FormalProof4FHE.HasteBoots.WhirHonestQueryBounds

@[expose] public section
/-! Build the registry inputs from two capacity inequalities per design.
The gate allocation starts immediately after the last GKR layer. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGateInputs
open InputIndexedOracle
open NativeRootMessage (Digest)
open WhirHonestGateSpan (Span)
open WhirHonestGateLayout (wiring compiled gates rows)
open WhirHonestQueryInputs (Inputs Seed)
open WhirHonestEncodedReader (Bank)
open WhirPbsRelation (Claim)
open WhirPbsHonest (Wiring honest)
open WhirPbsCompiler (compile)
open WhirPbsEmit (Block)
open WhirLookupRegistration (Setup)
open WhirPbsPlacement (Available Fits gateEnd)
open WhirStageAllocation (rightSlot)
open WhirTerminalMachine (Job)
open WhirLogSelection (Case)
open WhirOtp (Memory)
noncomputable section

theorem available {br ks : Setup} {n m k g r : ℕ} (j : Job br ks n m k)
    {b : Block m} (h : Span b (gateEnd j) g r) : Available j b := by
  have pos (i : Fin b.mul.length) : (b.mul.get i).idx.val = gateEnd j + i.val := by
    have len : i.val < (b.mul.map (fun p => p.idx.val)).length := by
      rw [List.length_map]
      exact i.isLt
    have eq : (b.mul.map (fun p => p.idx.val))[i.val] = gateEnd j + i.val := by
      simp only [h.indices,List.getElem_range',Nat.one_mul]
    rw [List.getElem_map] at eq
    exact eq
  constructor
  · intro i t eq
    have e : (b.mul.get i).idx.val = (b.mul.get t).idx.val := congrArg Fin.val eq
    rw [pos,pos] at e
    exact Fin.ext (Nat.add_left_cancel e)
  · intro p hp
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    rw [pos]
    exact Nat.le_add_right _ _

structure Design where
  c : Case
  claim : Claim
  aux : Memory
  wires : Digest → Wiring c.m claim.n
  br : Bank c.rl
  ks : Bank c.rr
  seeds : Digest → Seed c br ks

variable (i : Design) (r : Digest)

def start := gateEnd (i.seeds r).base.job
def firstRow := (rightSlot (i.seeds r).base.job (i.seeds r).base.space).val + 1
def allocated := wiring (start i r) i.claim (i.wires r)

def check : Bool :=
  decide (start i r + gates i.claim (i.wires r) ≤ i.c.m+1 ∧
    firstRow i r + rows i.claim (i.wires r) ≤ i.c.n)

theorem placement (ok : check i r = true) :
    Fits (i.seeds r).base i.claim (honest i.claim i.aux (allocated i r)) ∧
    Available (i.seeds r).base.job (compile i.claim (honest i.claim i.aux (allocated i r))) := by
  rw [check,decide_eq_true_eq] at ok
  have span := compiled (start i r) i.claim (i.wires r) i.aux ok.1
  refine ⟨?_,available (i.seeds r).base.job span⟩
  unfold Fits allocated
  rw [span.length]
  exact ok.2

def build (ok : ∀ d, check i d = true) : Inputs :=
  ⟨i.c,i.claim,i.aux,allocated i,i.br,i.ks,i.seeds,
    fun d => (placement i d (ok d)).1,fun d => (placement i d (ok d)).2⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestGateInputs
