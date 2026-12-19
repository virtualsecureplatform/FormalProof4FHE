module
public import FormalProof4FHE.TFHE.PBSTripleStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (a b : Child) (reuse : Bool)
def covered (R : RingTape) (w : Draw3) :=
  live (withRing s R) t r a b reuse w ∧
    (switchBad (withRing s R) t r a b reuse w ∨ issue (now s t r a b reuse R w) R)

private theorem union {P A B : Prop} :
    flag (P ∧ (A ∨ B)) ≤ flag (P ∧ A) + flag (P ∧ B) := by
  by_cases h : P ∧ (A ∨ B)
  · rw [flag_true h]
    rcases h with ⟨hp,ha|hb⟩
    · rw [flag_true (And.intro hp ha)]
      exact le_add_of_nonneg_right (flag_nonneg _)
    · rw [flag_true (And.intro hp hb)]
      exact le_add_of_nonneg_left (flag_nonneg _)
  rw [flag_false h]
  exact add_nonneg (flag_nonneg _) (flag_nonneg _)

theorem covered_bound (hk : FitsKey joint s) :
    (𝔼 R, 𝔼 w, flag (covered s t r a b reuse R w)) ≤ 5121/2^53 := by
  have h := Finset.expect_le_expect (s := Finset.univ) fun R _ =>
    Finset.expect_le_expect (s := Finset.univ) fun w _ =>
      union (P := live (withRing s R) t r a b reuse w)
        (A := switchBad (withRing s R) t r a b reuse w) (B := issue (now s t r a b reuse R w) R)
  simp only [Finset.expect_add_distrib] at h
  have ha := Finset.expect_le Finset.univ_nonempty fun R _ => signed (withRing s R) t r a b reuse
  exact h.trans ((add_le_add ha (gadget s t r a b reuse hk)).trans (by norm_num))

def setup (f : Fixed) := baseSetup (f.1.1,f.1.2,0,0)
def branch (f : Fixed) (e : Errors3) (side i j : Bool) : Child :=
  let o := if side then f.2.2 else f.2.1
  let z := if side then e.2.2 else e.2.1
  ⟨o.1,i,z.1,some (encrypt (setup f) (rightMask o.2) j z.2)⟩

variable (i j k l : Bool) (rows : RowLaws stock)
def paid (v : Sample) :=
  let f := v.1.1
  FitsKey joint (setup f) ∧ covered (setup f) t v.2.1 (branch f v.2 false i j)
    (branch f v.2 true k l) reuse v.1.2.1 v.1.2.2

def noises := (Measure.pi (rowLaw rows)).prod ((pairNoise rows).prod (pairNoise rows))
instance noiseProb : IsProbabilityMeasure (noises rows) := by unfold noises pairNoise; infer_instance

theorem paid_bound :
    (law rows).real (Set.ofPred (paid t reuse i j k l)) ≤ 5121/2^53 := by
  have hs : MeasurePreserving Prod.swap ((noises rows).prod (uniform Random)) (law rows) :=
    Measure.measurePreserving_swap
  rw [← hs.hasLaw.measureReal_eq (p := paid t reuse i j k l) ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by norm_num)
  intro e
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro f _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  by_cases h : FitsKey joint (setup f)
  · simp only [paid,Prod.swap,h,true_and]
    exact covered_bound _ _ _ _ _ _ h
  · simp only [paid,Prod.swap,h,false_and,flag_false (not_false),Fintype.expect_const]
    norm_num

theorem weight_bound : (law rows).real {v | ¬ FitsKey joint (setup v.1.1)} ≤ 1/2^44 := by
  have h : HasLaw (fun w => (gate false w).1) (uniform Base) (law rows) :=
    (measurePreserving_fst.comp (gateLaw rows false)).hasLaw
  have he := h.measureReal_eq (p := fun u => ¬ FitsKey joint (baseSetup u))
    ((Set.to_countable _).measurableSet)
  have ht (z : Setup stock) : FitsKey joint z ↔ FitsKey tight z :=
    ⟨fun h => ⟨h.low,h.high⟩, fun h => ⟨h.low,h.high⟩⟩
  have hf (w : Sample) : FitsKey joint (setup w.1.1) ↔ FitsKey joint (baseSetup (gate false w).1) :=
    ⟨fun h => ⟨h.low,h.high⟩, fun h => ⟨h.low,h.high⟩⟩
  simp only [hf]
  exact he.le.trans (by simp only [ht]; exact Exact.key_tail)

end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
