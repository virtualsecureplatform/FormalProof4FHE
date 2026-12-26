module
public import FormalProof4FHE.TFHE.PBSRenewCircuit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared
open MeasureTheory ProbabilityTheory Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
noncomputable section
set_option synthInstance.maxSize 4096
abbrev Fresh := Rear × Prefix × Pair
abbrev History (n : ℕ) := Fin n → Fresh
variable (rows : RowLaws stock)
def freshLaw := (uniform Rear).prod ((uniform Prefix).prod ((operand rows).prod (operand rows)))
instance freshProb : IsProbabilityMeasure (freshLaw rows) := by unfold freshLaw; infer_instance
def history (n : ℕ) := Measure.pi (fun _ : Fin n => freshLaw rows)
instance histProb (n : ℕ) : IsProbabilityMeasure (history rows n) := by unfold history; infer_instance
def pathLaw (n : ℕ) := (history rows n).prod (experiment rows)
instance pathProb (n : ℕ) : IsProbabilityMeasure (pathLaw rows n) := by unfold pathLaw; infer_instance

/-- Newest input first. The entire initial draw, including the noisy key,
is passed through unchanged. -/
def splitLast (n : ℕ) : History (n+1) × Draw ≃ History n × Joint where
  toFun w := (Fin.tail w.1,(w.1 0).1,w.2,(w.1 0).2)
  invFun w := (Fin.cons (w.2.1,w.2.2.2) w.1,w.2.2.1)
  left_inv w := by simp
  right_inv w := by simp

theorem splitLaw (n : ℕ) :
    HasLaw (splitLast n) ((history rows n).prod (law rows)) (pathLaw rows (n+1)) := by
  refine ⟨(measurable_of_countable _).aemeasurable,?_⟩
  apply Measure.ext_of_singleton
  rintro ⟨h,r,v,p,e⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    show (splitLast n) ⁻¹' {(h,r,v,p,e)} = {(splitLast n).symm (h,r,v,p,e)} by
      ext w; exact (splitLast n).eq_symm_apply.symm]
  simp only [splitLast,Equiv.coe_fn_symm_mk,pathLaw,history,law,← Set.singleton_prod_singleton,
    Measure.prod_prod,Measure.pi_singleton,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  simp only [freshLaw,Measure.prod_prod]
  exact (show ∀ r p e h v : ENNReal, ((r*(p*e))*h)*v = h*(r*(v*(p*e))) from by intros; ac_rfl) _ _ _ _ _

theorem priorLaw (n : ℕ) :
    HasLaw (fun w : History n × Joint => (w.1,w.2.2.1)) (pathLaw rows n)
      ((history rows n).prod (law rows)) := by
  have hd : MeasurePreserving (fun u : Joint => u.2.1) (law rows) (experiment rows) :=
    measurePreserving_fst.comp measurePreserving_snd
  exact ((MeasurePreserving.id (history rows n)).prod hd).hasLaw

/-- A right inverse of sample extraction. Thus the renewal step can take
an arbitrary ciphertext, including one selected from a key-dependent history. -/
def liftCipher (ct : Cipher) : Stored := fun b i =>
  if b then (ct none).toNat else if h : i.val = 0 then (ct (some 0)).toNat
  else -((ct (some ⟨1024-i.val,by omega⟩)).toNat:ℤ)

theorem extract_lift (ct : Cipher) : extractCipher (liftCipher ct) = ct := by
  funext k
  cases k with
  | none => simp only [extractCipher,liftCipher,ite_true,toInt_word]
  | some i =>
    rw [extractCipher,Native.extract_eq,extractMask]
    by_cases h : i.val = 0
    · have hi : i = 0 := Fin.ext h
      subst i
      simp [liftCipher]
    rw [dite_eq_right h]
    have hn : 1024-i.val ≠ 0 := by omega
    simp only [liftCipher,Bool.false_eq_true,ite_false,dite_eq_right hn,neg_neg,toInt_word]
    congr 2
    apply Fin.ext
    simp only
    omega
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared
