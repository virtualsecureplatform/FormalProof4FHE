module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLiftFinal

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionFoldAgree

open WhirGoldFour (K basis)
open WhirOtp (Memory Terms eval block pad scaled joined eval_scaled eval_block eval_joined)
open WhirStageWeights (eval_append dense install packed auxCols gateCols Fits usable blind)
open WhirGateLayout (Circuit book)
open WhirNativeFractionAuxSplit (total)
open WhirNativeFractionLedger (form)
open WhirStageWeights (End)
noncomputable section
variable {m n : ℕ}

def unit (i : ℕ) : Memory := fun j => if j = i then 1 else 0

theorem coefficient (s : Terms) (i : ℕ) : eval (unit i) s = dense s i := by
  unfold eval dense
  refine congrArg List.sum (List.map_congr_left (fun e _ => ?_))
  unfold unit
  split <;> simp

theorem same (s t : Terms) (h : ∀ a, eval a s = eval a t) (off : ℕ) :
    install s off = install t off := by
  funext i
  have e := h (unit i)
  rw [coefficient,coefficient] at e
  simp only [install,e]

theorem pack (s t : Fin (n+1) → Terms) (h : ∀ a, eval a (s 0) = eval a (t 0))
    (tail : ∀ i : Fin n, s i.succ = t i.succ) (g : K) (off : ℕ) :
    install (packed s g) off = install (packed t g) off := by
  apply same
  intro a
  simp only [packed,eval_joined,eval_scaled,Fin.sum_univ_succ,h,tail]

variable (c : Circuit n m 11) (e : End) (z : K) (a : Memory)

theorem auxiliary :
    eval a (auxCols (book c) e z 0) = -pad a (book c).j4Mask + total a z c := by
  rw [auxCols,Fin.cons_zero,eval_append,eval_scaled,eval_block,neg_one_mul]
  unfold WhirAuxLinear.Ledger.auxTerms
  rw [eval_joined]
  simp only [eval_scaled]
  rfl

theorem gates :
    eval a (gateCols (book c) e z 0) = pad a (m*4) + form c a z := by
  rw [gateCols,Fin.cons_zero,eval_append,eval_block]
  unfold WhirAuxLinear.Ledger.gateTerms
  rw [eval_joined]
  simp only [eval_scaled]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionFoldAgree
