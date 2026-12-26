module
public import FormalProof4FHE.TFHE.PBSRenewDepth
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared
open MeasureTheory ProbabilityTheory Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
noncomputable section
set_option synthInstance.maxSize 4096
variable (t : Twiddles) (f : Gate) (a b : Bool) (s : Setup stock)
  (rows : RowLaws stock) (y : Gate.Mask stock)

def first (v : Draw) := run t f a b s y v.1 v.2

theorem initial_bound (hk : FitsKey joint s) :
    (experiment rows).real {v | outsideAt Wide.lim (readPhase s (first t f a b s y v))
      (f.truth a b)} ≤ 7/2^44 := by
  refine (measureReal_mono ?_).trans (step t f a b s rows y 0 true hk (by norm_num))
  intro v
  change outsideAt _ (readPhase s (run t f a b s y v.1 v.2)) _ → _
  rw [first_eq,read_extract,outsideAt_iff _ _ (by decide : 8 < Wide.lim.d)]
  intro bad good
  obtain ⟨e,h,he⟩ := good
  exact bad ⟨e,h,he.trans (by norm_num [Wide.lim])⟩

abbrev StockPath (n : ℕ) := Base × RightMask × History n × Draw
def stockLaw (n : ℕ) : Measure (StockPath n) :=
  (uniform Base).prod ((uniform RightMask).prod (pathLaw rows n))
instance stockProb (n : ℕ) : IsProbabilityMeasure (stockLaw rows n) := by
  unfold stockLaw
  infer_instance

variable (ls : List Link)
def failure (w : StockPath ls.length) :=
  anyBad t (baseSetup w.1) (f.truth a b)
    (first t f a b (baseSetup w.1) (rightMask w.2.1)) ls w.2.2.1 w.2.2.2

/-- One sampled-secret exception and one initial gate cost, followed by
the same renewal cost for every subsequent gate. -/
theorem stock_depth :
    (stockLaw rows ls.length).real (Set.ofPred (failure t f a b ls)) ≤
      1/2^41 + ls.length * rate := by
  have hk : (stockLaw rows ls.length).real {v | ¬ FitsKey joint (baseSetup v.1)} ≤ 1/2^44 := by
    have hf : HasLaw Prod.fst (uniform Base) (stockLaw rows ls.length) := measurePreserving_fst.hasLaw
    rw [hf.measureReal_eq (p := fun u => ¬ FitsKey joint (baseSetup u))
      ((Set.to_countable _).measurableSet)]
    have he (z : Setup stock) : FitsKey joint z ↔ FitsKey tight z :=
      ⟨fun h => ⟨h.low,h.high⟩, fun h => ⟨h.low,h.high⟩⟩
    simp only [he]
    exact Exact.key_tail
  have hn : (0:ℝ) ≤ 7/2^44 + ls.length * rate := by unfold rate; positivity
  have hb : (stockLaw rows ls.length).real {v | FitsKey joint (baseSetup v.1) ∧
      failure t f a b ls v} ≤ 7/2^44 + ls.length * rate := by
    apply average _ _ hn
    intro u
    by_cases h : FitsKey joint (baseSetup u)
    · simp only [h,true_and]
      apply average _ _ hn
      intro r
      exact depth t (baseSetup u) rows (f.truth a b) (first t f a b (baseSetup u) (rightMask r))
        h (by norm_num) (initial_bound t f a b _ rows _ h) ls
    · simpa only [h,false_and,Set.ofPred_false,measureReal_empty] using hn
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hk hb).trans (by linarith)))
  intro v bad
  exact or_iff_not_imp_left.mpr fun hn => ⟨not_not.mp hn,bad⟩

/-- For D = 1 + ls.length gates the joint risk is at most D times 2^-41. -/
theorem depth41 :
    (stockLaw rows ls.length).real (Set.ofPred (failure t f a b ls)) ≤
      ((ls.length:ℝ) + 1)/2^41 := by
  refine (stock_depth t f a b rows ls).trans ?_
  unfold rate
  linarith [Nat.cast_nonneg (α := ℝ) ls.length]

theorem depth40 :
    (stockLaw rows ls.length).real (Set.ofPred (failure t f a b ls)) ≤
      ((ls.length:ℝ) + 1)/2^40 := by
  refine (depth41 t f a b rows ls).trans ?_
  gcongr <;> norm_num
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared
