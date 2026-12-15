module
public import FormalProof4FHE.HasteBoots.WhirHonestBatch

@[expose] public section
/-! Fill the complete four-by-four matrix, including both folded
diagonals, the two multiplicity openings and all twelve cross terms. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestMatrix
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirGateLayout (Circuit book)
open WhirGateCubic (Vec)
open WhirPbsWord (memory)
open WhirGateBalance (balanced ledger)
open WhirHonestBatch (endData)
open WhirStageWeights (Other opened weights entry)
open WhirAuxLinear (Terminal Ledger)
open Finset
noncomputable section

theorem claims {n : ℕ} (l : Ledger n) (t : Terminal) (lin : K)
    (ok : t.Consistent) (nz : t.rho ≠ 0)
    (aux : l.auxValue lin = -(l.constant lin + t.y)) (gate : l.gateValue lin = t.y) :
    t.actual0 l lin = t.claim0 l lin ∧ t.actual3 l lin = t.claim3 := by
  obtain ⟨ha,hb,hc,hd,hi,hl⟩ := ok
  have mask : t.sentMask = t.maskEval := by
    rw [Terminal.sentMask,hl,ha,hb,hc,hd,add_sub_cancel_left,mul_comm t.rho,
      mul_inv_cancel_right₀ nz]
  have start : t.initial * t.rho⁻¹ = t.maskSum := by
    rw [hi,mul_comm t.rho,mul_inv_cancel_right₀ nz]
  have ea : t.sent 0 - t.publicA = t.auxA := by rw [ha,add_sub_cancel_left]
  have eb : t.sent 1 - t.publicB = t.auxB := by rw [hb,add_sub_cancel_left]
  simp only [Terminal.actual0,Terminal.claim0,Terminal.actual3,Terminal.claim3,ea,eb,mask,
    start,hd,hc,aux,gate,and_self]

def slots (x : Fin 4 → Fin 4 → K) : Fin 12 → K :=
  ![x 0 1,x 0 2,x 0 3,x 1 0,x 1 2,x 1 3,x 2 0,x 2 1,x 2 3,x 3 0,x 3 1,x 3 2]

theorem matrix (x : Fin 4 → Fin 4 → K) (diag : Fin 4 → K)
    (h : ∀ i, diag i = x i i) : entry diag (slots x) = x := by
  funext i j
  by_cases eq : i = j
  · subst j
    rw [entry,dite_eq_left rfl,h]
  · fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (eq rfl)

def dot (a : Memory) (u : ℕ → K) := ∑ i : Fin (2^15), a i.val • u i.val

variable {n m k : ℕ} [NeZero k] (c : Circuit n m k) (a b d : Memory)
    (u v : ℕ → K) (lin : K) (r : Vec k) (rho : K) (z : Vec k) (fold : K)

def base : Fin 4 → Memory := ![a,b,d,balanced c a]

def diagonal : Other := ⟨u,v,dot b u,dot d v,0⟩

def data : Other :=
  let w := weights (book c) (endData c a lin r rho z) (diagonal b d u v) lin fold
  { diagonal b d u v with cross := slots (fun i j => dot (base c a b d i) (w j)) }

def opening := opened (book c) (endData c a lin r rho z)
  (data c a b d u v lin r rho z fold) lin fold (base c a b d)

private theorem all_entries (bk : WhirStageWeights.Book n) (e : WhirStageWeights.End)
    (u v : ℕ → K) (lin fold : K) (mem : Fin 4 → Memory) :
    let init := diagonal (mem 1) (mem 2) u v
    let w := weights bk e init lin fold
    let o := opened bk e {init with cross := slots (fun i j => dot (mem i) (w j))} lin fold mem
    o.sent 0 0 = o.actual 0 0 → o.sent 3 3 = o.actual 3 3 → o.sent = o.actual := by
  intro init w o h0 h3
  let diag : Fin 4 → K := ![WhirAuxLinear.combine ((e.bind 0 0).claim0 (bk.bind 0 0) lin) fold,
    dot (mem 1) u,dot (mem 2) v,WhirAuxLinear.combine (e.bind 0 0).claim3 fold]
  have eq : o.actual = fun i j => dot (mem i) (w j) := by
    dsimp only [o,opened,WhirEtaBase.matrix,weights,w,dot]
  have es : o.sent = entry diag (slots (fun i j => dot (mem i) (w j))) := by
    dsimp only [o,opened,WhirEtaBase.matrix,WhirStageWeights.sent,init,diagonal,diag]
  rw [es,eq]
  apply matrix
  rw [es,eq] at h0 h3
  intro i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact h0
  · simp [diag,w,weights,init,diagonal]
  · simp [diag,w,weights,init,diagonal]
  · exact h3

theorem exact (h : WhirRadixRows.Valid c a (memory c a)) (nz : rho ≠ 0) :
    (opening c a b d u v lin r rho z fold).sent =
      (opening c a b d u v lin r rho z fold).actual := by
  let t := WhirHonestBatch.bound c a lin r rho z
  have eq : t.y = WhirGateBalance.y c a lin := WhirHonestBatch.linear _ _ _ _ _ _
  have aux : (ledger c a).auxValue lin = -((ledger c a).constant lin + t.y) := by
    rw [eq]
    exact WhirGateBalance.aux _ _ h _
  obtain ⟨left,right⟩ := claims (ledger c a) t lin (WhirHonestBatch.consistent _ _ _ _ _ _)
    nz aux eq.symm
  obtain ⟨x0,y0,x3,y3⟩ := WhirStageWeights.bound (book c) (endData c a lin r rho z)
    (data c a b d u v lin r rho z fold) lin fold (base c a b d)
    (WhirGateLayout.valid _ _)
  exact all_entries (book c) (endData c a lin r rho z) u v lin fold (base c a b d)
    (y0.trans ((congrArg (fun f => WhirAuxLinear.combine f fold) left.symm).trans x0.symm))
    (y3.trans ((congrArg (fun f => WhirAuxLinear.combine f fold) right.symm).trans x3.symm))

theorem opened_all (h : WhirRadixRows.Valid c a (memory c a)) (nz : rho ≠ 0) (beta : K) :
    WhirAuxBatch.Opened (opening c a b d u v lin r rho z fold) beta := by
  let w := weights (book c) (endData c a lin r rho z) (data c a b d u v lin r rho z fold) lin fold
  refine ⟨2^15,fun i j => base c a b d i j.val,fun i j => w i j.val,?_,?_⟩
  · intro i j
    dsimp only [opening,opened,WhirEtaBase.matrix,w]
  intro i
  rw [WhirHonestMatrix.exact _ _ _ _ _ _ _ _ _ _ _ h nz]
  simp only [opening,opened,WhirEtaBase.matrix,WhirAuxLinear.combine,Finset.mul_sum,
    Finset.smul_sum,mul_smul_comm,w]
  exact Finset.sum_comm

end
end FormalProof4FHE.HasteBoots.WhirHonestMatrix
