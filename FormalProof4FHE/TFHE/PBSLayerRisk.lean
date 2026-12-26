module
public import FormalProof4FHE.TFHE.PBSLayerDepth
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Layer
open Double Triple.Dormant

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def gap (os : List Op) (o : Op) (v : Batch (n+1)) :=
  ¬ shallow os o ∧ ¬ Aggregate.failed48 t bits os v ∧ failedHere bits t os o v ∧
    ¬ test (secret v.1) t (Shared.Circuit.source bits) (Circuit.inputs bits v.1 v.2.1) os o v.2.2

def openGate (v : Batch (n+1)) : List Op → Prop
  | [] => False
  | o::os => openGate v os ∨ gap bits t os o v

def needsPayment (os : List Op) (o : Op) (v : Batch (n+1)) :=
  failedHere bits t os o v ∧
    (shallow os o ∨ test (secret v.1) t (Shared.Circuit.source bits)
      (Circuit.inputs bits v.1 v.2.1) os o v.2.2)

theorem pay_deep (os : List Op) (o : Op) (h : ¬ shallow os o) :
    (stockLaw rows (n+1)).real (Set.ofPred (needsPayment bits t os o)) ≤ 1/2^45 := by
  let f := Shared.Circuit.source bits
  let a := ordered o
  let A := fun i => fun (k : Secret) (m : Inputs (n+1)) => tree (Circuit.inputs bits k m) os i
  let P := fun v : Batch (n+1) =>
    Aggregate.paid (secret v.1) t (A a.1 v.1 v.2.1) (A a.2 v.1 v.2.1)
      (logic f os a.1) (logic f os a.2) (decide (a.1 = a.2)) 48 v.2.2
  have hu : (stockLaw rows (n+1)).real {v | ¬ exceptional v.1 ∧ P v} ≤ 1/2^45 := by
    refine le_trans (Aggregate.mixture _ P (m := 1) (by norm_num) ?_) (by rw [one_mul])
    intro k hk c hc hd hl
    rw [one_mul]
    apply Gates.average _ _ (Aggregate.positive_cost c)
    intro m
    have ht := Aggregate.local_bound (secret k) t (A a.1 k m) (A a.2 k m)
      (logic f os a.1) (logic f os a.2) c (decide (a.1 = a.2)) rows hc hl
      (not_not.mp (not_or.mp hk).1) (not_not.mp (not_or.mp hk).2)
    rw [hd] at ht
    exact ht
  refine (measureReal_mono ?_).trans hu
  intro v hv
  refine ⟨hv.1.1,(Aggregate.raw_eq48 _ t f (Circuit.inputs bits v.1 v.2.1) os a v.2.2).mp ?_⟩
  exact ⟨Aggregate.sort_fault _ _ _ _ _ _ _ hv.1.2,hv.2.resolve_left h⟩

theorem pay (os : List Op) (o : Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (needsPayment bits t os o)) ≤ 81/2^51 := by
  by_cases h : shallow os o
  · refine (measureReal_mono ?_).trans (here bits rows t os o h)
    exact fun _ hx => hx.1
  exact (pay_deep bits rows t os o h).trans (by norm_num)

def risk (os : List Op) (v : Batch (n+1)) :=
  ¬ exceptional v.1 ∧ ¬ Aggregate.wideInput v.2.1 ∧
    Aggregate.failed48 t bits os v ∧ ¬ openGate bits t v os

theorem reduce_risk (os : List Op) (o : Op) (v : Batch (n+1)) (h : risk bits t (o::os) v) :
    risk bits t os v ∨ needsPayment bits t os o v := by
  obtain ⟨hk,hm,hf,hn⟩ := h
  rw [openGate] at hn
  by_cases hp : Aggregate.failed48 t bits os v
  · exact .inl ⟨hk,hm,hp,(not_or.mp hn).1⟩
  let s := secret v.1
  let f := Shared.Circuit.source bits
  let input := Circuit.inputs bits v.1 v.2.1
  have hg (i) : Aggregate.good s t f input os v.2.2 i :=
    not_not.mp fun h => hp ⟨i,h⟩
  obtain ⟨i,hi⟩ := hf
  cases i with
  | succ i => exact (hi (hg i)).elim
  | zero =>
    have hh : failedHere bits t os o v :=
      ⟨hk,Aggregate.weaken s (hg _),Aggregate.weaken s (hg _),hi⟩
    exact .inr ⟨hh,or_iff_not_imp_left.mpr fun hs => not_not.mp fun ht =>
      hn (.inr ⟨hs,hp,hh,ht⟩)⟩

theorem risk_bound (os : List Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (risk bits t os)) ≤ os.length * (81/2^51) := by
  induction os with
  | nil =>
    have hh : Set.ofPred (risk bits t []) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro v ⟨_,hm,⟨i,hf⟩,_⟩
      exact hf (Aggregate.input48_ok bits v.1 v.2.1 hm i)
    simp [hh]
  | cons o os ih =>
    refine (measureReal_mono (fun v h => reduce_risk bits t os o v h)).trans
      ((measureReal_union_le _ _).trans ((add_le_add ih (pay bits rows t os o)).trans ?_))
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul]

end Circuit.Layer
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
