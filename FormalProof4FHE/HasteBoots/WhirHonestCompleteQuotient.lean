module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteLogs

@[expose] public section
/-! Produce the VEIL batch quotient before the verifier draws the batch point. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteQuotient
open Polynomial
open WhirGoldFour (K)
open WhirAuxLinear (poly)
open WhirClaimWords (encode decoded)
open WhirMultiProof (Quartic extValue)
open WhirVeilBatch (Verify invert)
open InputIndexedOracle NativeTranscript
open WhirVeilWire (count points)
noncomputable section

variable {m : ℕ} (p : K[X]) (x : Fin m → K)

def quotient : K[X] := ∑ i, p /ₘ (X - C (x i))

theorem degree (h : p.natDegree ≤ 227) : (quotient p x).natDegree ≤ 226 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C]
  omega

theorem evaluation (z : K) (nz : ∀ i, z - x i ≠ 0) :
    Verify p (quotient p x) x (fun i => p.eval (x i)) z := by
  unfold Verify
  split
  · trivial
  refine ⟨nz,?_⟩
  rw [invert _ _ _ nz,zero_add,quotient,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg (fun q : K[X] => q.eval z) (modByMonic_add_div p (X - C (x i)))
  simp only [modByMonic_X_sub_C_eq_C_eval,eval_add,eval_mul,eval_C,eval_sub,eval_X] at h
  rw [← div_eq_mul_inv,eq_div_iff (nz i),mul_comm,eq_sub_iff_add_eq,add_comm]
  exact h

def words (q : K[X]) (i : Fin 227) : Quartic := encode (q.coeff i.val) (fun _ => false)

theorem recover (h : p.natDegree ≤ 226) : poly (fun i => extValue (words p i)) = p := by
  ext i
  by_cases hi : i < 227
  · have lookup := WhirAuxLinear.coeff (fun j => extValue (words p j)) ⟨i,hi⟩
    simpa only [words,decoded] using lookup
  · have small : (poly (fun i => extValue (words p i))).natDegree ≤ 226 :=
      WhirAuxLinear.degree (n := 226) _
    exact (coeff_eq_zero_of_natDegree_lt (by omega : (poly (fun i => extValue (words p i))).natDegree < i)).trans
      (coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)).symm

variable (tail : Fin 228 → K) (key : Input)

def values (i : Fin 212) : Quartic :=
  if h : i.val < count key then encode ((poly tail).eval (points key ⟨i.val,h⟩)) (fun _ => false)
  else 0

def encoded := words (quotient (poly tail) (points key))

theorem read (i : Fin (count key)) :
    extValue (values tail key (i.castLE (WhirVeilWire.cap key))) =
      (poly tail).eval (points key i) := by
  rw [values,dite_eq_left (show (i.castLE (WhirVeilWire.cap key)).val < count key from i.isLt)]
  exact decoded _ _

theorem verified (z : K) (nz : ∀ i, z - points key i ≠ 0) :
    Verify (poly tail) (poly (fun i => extValue (encoded tail key i))) (points key)
      (fun i => extValue (values tail key (i.castLE (WhirVeilWire.cap key)))) z := by
  unfold encoded
  rw [recover _ (degree _ _ (WhirAuxLinear.degree (n := 227) tail))]
  simp only [read]
  exact evaluation _ _ _ nz

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteQuotient
