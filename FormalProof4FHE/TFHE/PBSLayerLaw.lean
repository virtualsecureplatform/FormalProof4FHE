module
public import FormalProof4FHE.TFHE.PBSLayerAvailable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Layer
open Double Triple.Dormant
abbrev Arranged (n : ℕ) := ((Fin n → Word) × RowWords) × MasksIn n × RingTape × SwitchMasks
def reorder (n : ℕ) : Arranged n ≃ Inputs n × Sample where
  toFun
    | ((e,r),m,R,W) => ((m,e),R,W,r)
  invFun
    | ((m,e),R,W,r) => ((e,r),m,R,W)
  left_inv _ := rfl
  right_inv _ := rfl

variable (rows : RowLaws stock)
def noise (n : ℕ) := (Measure.pi (fun _ : Fin n => operand rows)).prod (rowDist rows)
instance noiseProb (n : ℕ) : IsProbabilityMeasure (noise rows n) := by unfold noise; infer_instance

theorem reordered (n : ℕ) : HasLaw (reorder n) ((inputLaw rows n).prod (law rows))
    ((noise rows n).prod (uniform (MasksIn n × RingTape × SwitchMasks))) := by
  refine ⟨(measurable_of_countable _).aemeasurable,?_⟩
  apply Measure.ext_of_singleton
  rintro ⟨⟨m,e⟩,R,W,x⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    show reorder n ⁻¹' {((m,e),R,W,x)} = {(reorder n).symm ((m,e),R,W,x)} by
      ext a; exact (reorder n).eq_symm_apply.symm]
  rw [uniform_prod (α := MasksIn n),uniform_prod (α := RingTape)]
  simp only [noise,inputLaw,law,dist,reorder,Equiv.coe_fn_symm_mk,← Set.singleton_prod_singleton,
    Measure.prod_prod]
  ac_rfl


variable {n : ℕ} (t : Twiddles)
abbrev Slot (n : ℕ) := Setup stock → Inputs n → Tree
variable (a b : Slot n) (reuse : Bool) (i j : Bool)

def raw (v : Batch n) :=
  lacking (secret v.1) t (a (secret v.1) v.2.1) (b (secret v.1) v.2.1) reuse v.2.2

def availability :=
  ∀ (s : Setup stock) (e : Fin n → Word) (r : RowWords),
    (𝔼 m, 𝔼 R, 𝔼 W, flag (lacking s t (a s (m,e)) (b s (m,e)) reuse (R,W,r))) ≤ 17/2^51

theorem raw_bound (h : availability t a b reuse) :
    (stockLaw rows n).real (Set.ofPred (raw t a b reuse)) ≤ 17/2^51 := by
  apply Gates.average _ _ (by norm_num)
  intro q
  rw [← (reordered rows n).measureReal_eq (p := fun z => raw t a b reuse (q,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by norm_num)
  rintro ⟨u,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  refine le_trans ?_ (h (secret q) u x)
  apply Finset.expect_le_expect
  intro m _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact le_rfl

def localFault (v : Batch n) :=
  let s := secret v.1
  let w := v.2.2
  ¬ exceptional v.1 ∧ Aggregate.misses s t w.1 w.2.2 (a s v.2.1) (b s v.2.1) i j w.2.1 48

def charged (v : Batch n) :=
  let s := secret v.1
  Aggregate.paid s t (a s v.2.1) (b s v.2.1) i j reuse 48 v.2.2

theorem charged_bound :
    (stockLaw rows n).real {v | ¬ exceptional v.1 ∧ charged t a b reuse i j v} ≤ 1/2^45 := by
  refine le_trans (Aggregate.mixture _ (charged t a b reuse i j) (m := 1)
    (by norm_num) ?_) (by rw [one_mul])
  intro k hk c hc hd hl
  rw [one_mul]
  apply Gates.average _ _ (Aggregate.positive_cost c)
  intro m
  have h := Aggregate.local_bound (secret k) t (a (secret k) m) (b (secret k) m) i j c reuse
    rows hc hl (not_not.mp (not_or.mp hk).1) (not_not.mp (not_or.mp hk).2)
  rw [hd] at h
  exact h

theorem local_bound (h : availability t a b reuse) (he : reuse = true → a = b) :
    (stockLaw rows n).real (Set.ofPred (localFault t a b i j)) ≤ 81/2^51 := by
  have hb := (measureReal_union_le _ _).trans (add_le_add (raw_bound rows t a b reuse h)
    (charged_bound rows t a b reuse i j))
  refine (measureReal_mono ?_).trans (hb.trans (by norm_num))
  intro v hv
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨ha,hf⟩ := not_not.mp (show ¬ ¬ _ from hn)
  refine ⟨hv.1,?_,.inl ⟨hf,.inr ha⟩⟩
  have hs : second reuse (a (secret v.1) v.2.1) (b (secret v.1) v.2.1) = b (secret v.1) v.2.1 := by
    cases reuse with
    | false => rfl
    | true => rw [he rfl];rfl
  rw [hs]
  exact hv.2

end Circuit.Layer
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
