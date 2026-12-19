module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionTermSelected

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMaskRows

open WhirGoldFour (K)
open WhirOtp (Terms Memory block eval joined pad scaled wire rowPad eval_wire
  eval_scaled eval_joined eval_block)
open WhirStageWeights (eval_append Fits usable)
open WhirNativeFractionAuxTop (limb)
open WhirStageExecution (Trace)
open WhirStageReader (Spec Message Package check)
open WhirStageAllocation (leftSlot rightSlot)
open WhirStageWire (claim rows crosses)
open WhirNativeFractionAuxStage (masks)
open WhirNativeFractionAuxSplit (term)
noncomputable section

variable {p r : ℕ} (a : Memory) (z g : K) (off : ℕ)

def basisRow (off : ℕ) (g : K) :=
  joined fun j : Fin 4 => [(off+j.val,g^j.val)]

def geometric (off : ℕ) (p g : K) := scaled p (basisRow off g)

theorem expand (p : K) :
    geometric off p g =
      [(off,p),(off+1,p*g),(off+2,p*g*g),(off+3,p*g*g*g)] := by
  simp [geometric,basisRow,joined,List.ofFn_succ,scaled,pow_succ,← mul_assoc]

def bankRow (off : ℕ) (z g : K) (xs : Fin r → K) (i : Fin r) :=
  geometric (off + 4*i.val) (z*xs i) g

def bank (off : ℕ) (z : K) (t : Trace r) :=
  limb (off + 4*r) z ++ joined (bankRow off z t.gamma.2 t.fold.xs)

structure Flat (cfg : Spec p r) (off : ℕ) : Prop where
  endAt : cfg.off = off + 4*r
  single : cfg.t = 0
  lanes : ∀ (v : (rows cfg.shape).Val) (x : (crosses cfg.shape).Val)
    (g : K) (i : Fin r) (j : Fin (cfg.t+1)),
    (claim (cfg.book.parts j) v x g i).terms = basisRow (off + 4*i.val) g

theorem one (n : ℕ) (h : n = 0) (y : K) (f : Fin (n+1) → Terms)
    (w : Terms) (same : ∀ j, f j = w) :
    ∑ j, y^j.val * eval a (f j) = eval a w := by
  subst n
  simp [same]

theorem compiled (cfg : Spec p r) (flat : Flat cfg off) (msg : Message cfg) :
    z * eval a (check cfg msg).ts = eval a (bank off z msg.out) := by
  rw [check,WhirStageAllocation.mask,eval_wire,bank,eval_append,limb,eval_scaled,
    eval_block,eval_joined,flat.endAt,mul_add,Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl (fun i _ => ?_))
  rw [bankRow,geometric,eval_scaled,← mul_assoc]
  apply congrArg
  apply one a cfg.t flat.single
  intro j
  simp only [dite_eq_left i.isLt,flat.lanes]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMaskRows
