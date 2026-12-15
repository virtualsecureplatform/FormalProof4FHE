module
public import FormalProof4FHE.HasteBoots.WhirGateMessages

@[expose] public section
/-! Balance the ledger's constant coefficient in the dedicated gate
blind slot. This leaves the entire padded cube unchanged. -/
namespace FormalProof4FHE.HasteBoots.WhirGateBalance
open WhirGoldFour (K basis)
open WhirOtp (Memory pad)
open WhirStageWeights (blind usable layout)
open WhirGateLayout (Circuit book atPoint)
open WhirGateCubic (Vec Correct masked gap)
open WhirPbsWord (memory correct)
open WhirAuxLinear (Ledger combine)
noncomputable section

variable {n m k : ℕ} (c : Circuit n m k) (a : Memory)

def correction : K :=
  pad a (book c).j4Mask - pad a (blind 0) - pad (memory c a) (m*4)

def balanced : Memory := fun i =>
  if h : blind 3 ≤ i ∧ i < blind 3 + 4 then
    basis.equivFun (correction c a) ⟨i-blind 3,by omega⟩
  else memory c a i

theorem read_blind : pad (balanced c a) (blind 3) = correction c a := by
  rw [pad,LinearEquiv.symm_apply_eq]
  funext i
  simp [balanced,i.isLt]

theorem read_gate (j : ℕ) (lt : j < 2^k) :
    pad (balanced c a) (j*4) = pad (memory c a) (j*4) := by
  have cap := c.capacity
  have slot := (layout 3).2.1
  unfold pad
  apply congrArg
  funext i
  rw [balanced,dite_eq_right (by omega)]

theorem gates : Correct c a (balanced c a) := by
  intro i
  rw [read_gate c a _ (i.isLt.trans_le c.padded)]
  exact correct c a i

theorem same (r : Vec k) (rho : K) :
    masked c a (balanced c a) r rho = masked c a (memory c a) r rho := by
  funext z
  have eq : (fun i : Fin (2^k) => pad (balanced c a) (0+i.val*4)) =
      (fun i : Fin (2^k) => pad (memory c a) (0+i.val*4)) := by
    funext i
    rw [zero_add,read_gate c a _ i.isLt]
  rw [masked,masked,gap,gap,eq]

def ledger := (book c).bind a (balanced c a)

theorem valid (h : WhirRadixRows.Valid c a (memory c a)) :
    WhirRadixRows.Valid c a (balanced c a) := by
  refine ⟨fun i => ?_,gates c a⟩
  rw [WhirGateFrame.unique (gates c a) h.2 i]
  exact h.1 i

theorem coefficients (h : WhirRadixRows.Valid c a (memory c a)) :
    (ledger c a).coefficients = 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Ledger.coefficients,Fin.cons_zero]
    change pad a (blind 0) - pad a (book c).j4Mask +
      (pad (balanced c a) (blind 3) + pad (balanced c a) (m*4)) = 0
    rw [read_blind,read_gate c a m c.padded,correction]
    ring
  · rw [Ledger.coefficients,Fin.cons_succ]
    exact (valid c a h).1 j

def y (lin : K) := (ledger c a).gateValue lin

theorem aux (h : WhirRadixRows.Valid c a (memory c a)) (lin : K) :
    (ledger c a).auxValue lin = -((ledger c a).constant lin + y c a lin) := by
  have eq := Ledger.ledger (ledger c a) lin (y c a lin)
  rw [coefficients c a h,show combine (0 : Fin (n+1) → K) lin = 0 by simp [combine],
    show (ledger c a).gateValue lin - y c a lin = 0 from sub_self _,add_zero] at eq
  exact sub_eq_zero.mp eq.symm

end
end FormalProof4FHE.HasteBoots.WhirGateBalance
