module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAliasIndex

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAliasTerms

open WhirGoldFour (K)
open WhirOtp (Memory Terms eval block pad scaled joined eval_scaled eval_block eval_joined)
open WhirStageWeights (Fits usable fits_append eval_append)
open WhirNativeFractionPbsVector (coeff const_eq cell_eq add_eq scale_eq total_eq)
open WhirNativeFractionAuxSplit (term)
open WhirUsedSources (Bank Id arity count address source rep row)
open WhirPulled (Query base)
open scoped Classical
noncomputable section

variable {m n h : ℕ} (b : Bank 0) (a : Memory) (z : K) (start : ℕ)

open WhirNativeFractionAliasIndex (prior priorAt sourceOff lane equalities)
variable (q : Query 0 h)

def fragment (i : Id b) (j : Fin (arity b i)) :=
  z^(start + (address b ⟨i,j⟩).val) * coeff a (row (m := m) b q ⟨i,j⟩)

theorem single (i : Id b) (j : Fin (arity b i)) (k : Fin 4) (e : j.val = k.val) :
    fragment (m := m) b a z start q i j =
      eval a (lane (sourceOff b i) (sourceOff b (rep b i)) z (start+prior b i.val) k) := by
  rw [fragment,priorAt,row,dite_eq_right (by dsimp only; omega)]
  dsimp only
  rw [add_eq,scale_eq]
  simp only [coeff,base,source,sourceOff,lane,eval,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,Nat.sub_zero,e,Nat.mul_comm i.val 4,Nat.mul_comm (rep b i).val 4,
    Nat.add_assoc,Algebra.smul_def]
  ring

theorem emitted (i : Id b) :
    ∑ j, fragment (m := m) b a z start q i j = eval a (equalities b z start i) := by
  unfold equalities
  split
  · rename_i first
    have hi : arity b i = 0 := by rw [arity,ite_eq_left first]
    have : IsEmpty (Fin (arity b i)) := ⟨fun k => by have := k.isLt; omega⟩
    rw [Fintype.sum_empty]
    rfl
  · rename_i after
    have hi : arity b i = 4 := by rw [arity,ite_eq_right after]
    rw [eval_joined]
    exact Fintype.sum_equiv (finCongr hi) _ _ (fun j => single b a z start q i j _ rfl)

def aliasTerms := joined (equalities b z start)

theorem compiled :
    (∑ i : WhirUsedSources.Row b,
      z^(start + (address b i).val) * coeff a (row (m := m) b q i)) =
      eval a (aliasTerms b z start) := by
  rw [Fintype.sum_sigma,aliasTerms,eval_joined]
  exact Finset.sum_congr rfl fun i _ => emitted b a z start q i

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAliasTerms
