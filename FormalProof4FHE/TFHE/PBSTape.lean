module

public import FormalProof4FHE.TFHE.PBSCausality

@[expose] public section

/-!
# Independent errors

Use an input law and a finite product of row laws. Observations measurable in all
coordinates except one are independent of that coordinate. Quantized
words form a countable space, so an arbitrary deterministic computation
on them is measurable.
-/

open MeasureTheory ProbabilityTheory

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words

noncomputable section

variable {ι α : Type*} [MeasurableSpace α]

/-- A measurable computation that is unchanged by varying coordinate k
is independent of the draw at k in the product law. -/
theorem independent_coord [Fintype ι] (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (k : ι) {f : (ι → ℝ) → α} (hf : Measurable f)
    (he : ∀ x y, SameExcept x y k → f x = f y) :
    IndepFun f (fun x => x k) (Measure.pi ν) := by
  classical
  have hi : iIndepFun (fun (i : ι) (x : ι → ℝ) => x i) (Measure.pi ν) :=
    iIndepFun_pi (μ := ν) (X := fun _ => id) (fun _ => aemeasurable_id)
  let s := {i | i ≠ k}
  let t : Set ι := {k}
  have hd : Disjoint s t := by simp [s, t]
  let fill : (s → ℝ) → ι → ℝ := fun x i => if h : i ∈ s then x ⟨i,h⟩ else 0
  have hm : Measurable fill := by
    apply Measurable.of_eval
    intro i
    by_cases h : i ∈ s
    · simpa only [fill, h, dite_true] using (measurable_pi_apply (X := fun _ : s => ℝ) ⟨i,h⟩)
    · simp only [fill, h, dite_false]
      exact measurable_const
  have h := hi.indepFun_set s t hd (fun i => measurable_pi_apply i)
  have hc := h.comp (hf.comp hm) (measurable_pi_apply (X := fun _ : t => ℝ) ⟨k,rfl⟩)
  apply hc.congr _ (Filter.EventuallyEq.rfl)
  refine Filter.Eventually.of_forall fun x => he _ _ ?_
  intro j hj
  have hjs : j ∈ s := hj
  simp only [fill, hjs, dite_true]

theorem integerPart_measurable : Measurable integerPart := by
  have h : Measurable (fun x : ℝ => (⌊|x|⌋₊ : ℤ)) :=
    (measurable_of_countable (fun i : ℕ => (i:ℤ))).comp (show Measurable (fun x : ℝ => |x|) by fun_prop).nat_floor
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) h.neg h

theorem sampleWord_measurable (b : ℕ) : Measurable (sampleWord b) := by
  have h : Measurable (fun x : ℝ => (integerPart x : ℝ)) :=
    (measurable_of_countable (fun i : ℤ => (i:ℝ))).comp integerPart_measurable
  exact (measurable_of_countable (fun i : ℤ => i % (2:ℤ)^b)).comp
    (integerPart_measurable.comp ((measurable_id.sub h).mul_const _))

variable {p : Params}

/-- One primitive draw per input, switching candidate and ring-row coefficient. -/
abbrev Tape (p : Params) := Slot p → ℝ

/-- The two row distributions have independent draws. The input law
is specified separately, so derived gate inputs remain available. -/
structure RowLaws (p : Params) where
  ks : ErrorLaw p.lowBits p.keySD
  br : ErrorLaw 32 p.bkSD

def RowLaws.normal (p : Params) : RowLaws p := ⟨.normal _ _, .normal _ _⟩

def coordinateLaw (p : Params) (ν : Measure ℝ) (rows : RowLaws p) (k : Slot p) : Measure ℝ :=
  match k with
  | none => ν
  | some (.inl _) => rows.ks.measure
  | some (.inr _) => rows.br.measure

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

instance coordinateLaw_prob (p : Params) (rows : RowLaws p) (k : Slot p) :
    IsProbabilityMeasure (coordinateLaw p ν rows k) := by
  unfold coordinateLaw
  split <;> infer_instance

def samplingLaw (p : Params) (ν : Measure ℝ) (rows : RowLaws p) : Measure (Tape p) := Measure.pi (coordinateLaw p ν rows)

instance samplingLaw_prob (p : Params) (rows : RowLaws p) :
    IsProbabilityMeasure (samplingLaw p ν rows) := by
  unfold samplingLaw
  infer_instance

abbrev lawWith (p : Params) (ν : Measure ℝ) := samplingLaw p ν (.normal p)

abbrev idealLaw (p : Params) := lawWith p (gaussianReal 0 (sqProxy p.bkSD))

theorem drawLaw (rows : RowLaws p) (k : Slot p) : HasLaw (fun x => x k) (coordinateLaw p ν rows k) (samplingLaw p ν rows) :=
  ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval (coordinateLaw p ν rows) k).map_eq⟩

def precision (p : Params) (k : Slot p) : ℕ :=
  match k with
  | some (.inl _) => p.lowBits
  | _ => 32

def words (x : Tape p) : Errors p := fun k => sampleWord (precision p k) (x k)

theorem words_measurable (p : Params) : Measurable (words (p := p)) :=
  Measurable.of_eval fun k => (sampleWord_measurable _).comp (measurable_pi_apply k)

theorem words_compute (f : Errors p → α) : Measurable (fun x : Tape p => f (words x)) :=
  (measurable_of_countable f).comp (words_measurable p)

theorem SameExcept.words_eq {x y : Tape p} {k : Slot p} (h : SameExcept x y k) :
    SameExcept (words x) (words y) k :=
  fun j hj => congrArg _ (h j hj)

theorem result_measurable (s : Setup p) (f : Backend p) (bit : Bool) :
    Measurable (fun x : Tape p => s.result f bit (words x)) :=
  words_compute (s.result f bit)

variable [MeasurableSpace ι]

/-- Select one coefficient at each step. The lookup index is fixed by
the masks. The signed weight may depend on previous samples. -/
def fromTape (rows : RowLaws p) (count bits : ℕ) (B σ : ℝ) (e : ErrorLaw bits σ)
    (initial : Tape p → ℝ)
    (slot : ℕ → ι → Slot p) (pick : ℕ → ι) (weight : ℕ → Tape p → ℝ)
    (h0 : Measurable initial)
    (hw : ∀ k, Measurable (weight k)) (small : ∀ k < count, ∀ x, |weight k x| ≤ B)
    (hl : ∀ k < count, ∀ j, coordinateLaw p ν rows (slot k j) = e.measure)
    (hne : ∀ k < count, ∀ j i, i < k → slot i (pick i) ≠ slot k j)
    (base : ∀ k < count, ∀ j x y, SameExcept x y (slot k j) → initial x = initial y)
    (prior : ∀ k < count, ∀ j x y, SameExcept x y (slot k j) →
      ∀ i ≤ k, weight i x = weight i y) :
    SampleTable (samplingLaw p ν rows) ι count bits B σ initial := by
  let tbl := fun i j (x : Tape p) => x (slot i j)
  let obs := rowObservation bits initial tbl weight (fun i _ => pick i)
  have hm (k : ℕ) : Measurable (obs k) := by
    refine Measurable.prodMk (h0.add ?_) ((hw k).prodMk measurable_const)
    exact (Finset.range k).measurable_fun_sum fun i _ =>
      (hw i).mul ((quantize_measurable bits).comp (measurable_pi_apply (slot i (pick i))))
  refine {
    source := e
    table := tbl
    pick := fun i _ => pick i
    weight := weight
    small := small
    measurable := fun i _ j => measurable_pi_apply (slot i j)
    observed := fun k _ => hm k
    law := fun k hk j => by rw [← hl k hk j]; exact drawLaw rows _
    independent := ?_
  }
  intro k hk j
  apply independent_coord (coordinateLaw p ν rows) (slot k j) (hm k)
  intro x y h
  have hw' := prior k hk j x y h
  simp only [obs, rowObservation, rowSum, tbl, base k hk j x y h, hw' k le_rfl]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [hw' i hi'.le, h _ (hne k hk j i hi')]

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words
