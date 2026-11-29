module
public import FormalProof4FHE.HasteBoots.ColumnOpening
@[expose] public section

/-! Joint consistency for two fresh uniform column vectors. The second coded
response may be chosen probabilistically after seeing the first vector.
The first response and common raw word precede both vectors. Native oracle
freshness, actual response finishing and application falsity remain separate. -/
namespace FormalProof4FHE.HasteBoots.AdaptiveTwoOpeningColumns
open ProbabilityTheory OracleComp
noncomputable section
variable {Position Symbol : Type} [Fintype Position] [DecidableEq Position] [DecidableEq Symbol]

def experiment (C : Set (Position → Symbol)) (raw first : Position → Symbol)
    (firstQueries secondQueries : ℕ) [SampleableType (Fin firstQueries → Position)]
    [SampleableType (Fin secondQueries → Position)]
    (respond : (Fin firstQueries → Position) → ProbComp (Position → Symbol)) : ProbComp Prop := do
  let firstDraw ← $ᵗ (Fin firstQueries → Position)
  let second ← respond firstDraw
  let secondDraw ← $ᵗ (Fin secondQueries → Position)
  pure (ColumnOpening.Agrees raw first firstDraw ∧ second ∈ C ∧ second ≠ first ∧
    ColumnOpening.Agrees raw second secondDraw)

omit [DecidableEq Position] in
theorem distance (C : Set (Position → Symbol)) (raw first second : Position → Symbol)
    (codedFirst : first ∈ C) (codedSecond : second ∈ C) (different : second ≠ first) :
    Code.minDist C - hammingDist raw first ≤ hammingDist raw second := by
  have lower := Code.minDist_le_dist codedFirst codedSecond different.symm
  have upper := hammingDist_triangle first raw second
  rw [hammingDist_comm first raw] at upper
  omega

omit [DecidableEq Position] in
open scoped Classical in
/-- A cancelling combination of the actual row-weighted words leaves a
coded residual whose support is contained in the two disagreement sets. -/
theorem weighted_distance {F Row First Second : Type} [Field F]
    [Fintype Row] [Fintype First] [Fintype Second]
    [AddCommGroup Symbol] [Module F Symbol]
    (C : Submodule F (Position → Symbol))
    (raw : Row → Position → Symbol)
    (firstWeight : First → Row → F) (secondWeight : Second → Row → F)
    (first : First → Position → Symbol) (second : Second → Position → Symbol)
    (firstCoded : ∀ i, first i ∈ C) (secondCoded : ∀ i, second i ∈ C)
    (a : First → F) (b : Second → F)
    (cancel : (∑ i, a i • (∑ r, firstWeight i r • raw r)) =
      (∑ i, b i • (∑ r, secondWeight i r • raw r)))
    (different : (∑ i, a i • first i) ≠ (∑ i, b i • second i)) :
    Code.minDist (C : Set (Position → Symbol)) ≤
      (Finset.univ.filter (fun j =>
        (∃ i, (∑ r, firstWeight i r • raw r j) ≠ first i j) ∨
        (∃ i, (∑ r, secondWeight i r • raw r j) ≠ second i j))).card := by
  classical
  have hc₁ : (∑ i, a i • first i) ∈ C :=
    C.sum_mem fun i _ => C.smul_mem _ (firstCoded i)
  have hc₂ : (∑ i, b i • second i) ∈ C :=
    C.sum_mem fun i _ => C.smul_mem _ (secondCoded i)
  refine (Code.minDist_le_dist hc₁ hc₂ different).trans (Finset.card_le_card ?_)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  by_contra! agrees
  have atColumn := congrFun cancel j
  simp only [Finset.sum_apply, Pi.smul_apply] at atColumn hj
  simp only [agrees.1, agrees.2] at atColumn
  exact hj atColumn

omit [Fintype Position] [DecidableEq Position] [DecidableEq Symbol] in
/-- If all dependencies of the stacked weights hold for the coded responses,
one coded source matrix realizes every response. -/
theorem exists_coded_source {F Row Check : Type} [Field F]
    [Fintype Row] [Fintype Check] [AddCommGroup Symbol] [Module F Symbol]
    (C : Submodule F (Position → Symbol)) (weight : Check → Row → F)
    (response : Check → C)
    (consistent : ∀ a : Check → F, (∑ i, a i • weight i) = 0 →
      (∑ i, a i • response i) = 0) :
    ∃ source : Row → C, ∀ i, (∑ r, weight i r • source r) = response i := by
  classical
  let combine {M : Type} [AddCommMonoid M] [Module F M]
      (v : Check → M) : (Check → F) →ₗ[F] M :=
    LinearMap.lsum F (fun _ : Check => F) F (fun i => (LinearMap.id (R := F)).smulRight (v i))
  have apply_combine {M : Type} [AddCommMonoid M] [Module F M]
      (v : Check → M) (a : Check → F) : combine v a = ∑ i, a i • v i := by
    simp [combine, LinearMap.sum_apply]
  let w := combine weight
  let y := combine response
  have ker : LinearMap.ker w ≤ LinearMap.ker y := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    exact (apply_combine response a).trans (consistent a ((apply_combine weight a).symm.trans ha))
  let onRange := (w.ker.liftQ y ker).comp w.quotKerEquivRange.symm.toLinearMap
  obtain ⟨extend, hextend⟩ := onRange.exists_extend
  have agreesOnWeights (a : Check → F) : extend (w a) = y a := by
    have h := LinearMap.congr_fun hextend (w.quotKerEquivRange (Submodule.Quotient.mk a))
    simpa [onRange] using h
  have single {M : Type} [AddCommMonoid M] [Module F M] (v : Check → M) (i : Check) :
      combine v (Pi.single i 1) = v i := by
    simp [combine]
  refine ⟨fun r => extend (Pi.single r 1), fun i => ?_⟩
  have expansion : (∑ r, weight i r • Pi.single r (1 : F)) = weight i := by
    ext r
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have h := agreesOnWeights (Pi.single i 1)
  change extend (combine weight (Pi.single i 1)) = combine response (Pi.single i 1) at h
  rw [single, single] at h
  rw [← expansion] at h
  simpa only [map_sum, map_smul] using h

section WeightSpan
variable {F Row Check M : Type} [Field F] [Fintype Row] [AddCommGroup M] [Module F M]

open scoped Classical in
private def responseMap (source : Row → M) : (Row → F) →ₗ[F] M :=
  LinearMap.lsum F (fun _ : Row => F) F (fun i => (LinearMap.id (R := F)).smulRight (source i))

private theorem responseMap_apply (source : Row → M) (w : Row → F) :
    responseMap source w = ∑ i, w i • source i := by
  simp [responseMap, LinearMap.sum_apply]

/-- Earlier row equations determine every response in their weight span. -/
theorem response_eq_of_mem_span (weight : Check → Row → F) (w : Row → F)
    (span : w ∈ Submodule.span F (Set.range weight)) (first second : Row → M)
    (agrees : ∀ i, (∑ r, weight i r • first r) = ∑ r, weight i r • second r) :
    (∑ r, w r • first r) = ∑ r, w r • second r := by
  let diff : (Row → F) →ₗ[F] M := responseMap first - responseMap second
  have vanishes : Submodule.span F (Set.range weight) ≤ LinearMap.ker diff := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    simp only [diff, LinearMap.sub_apply, responseMap_apply, agrees i, sub_self]
  have atWeight := LinearMap.mem_ker.mp (vanishes span)
  exact sub_eq_zero.mp (by simpa only [diff, LinearMap.sub_apply, responseMap_apply] using atWeight)

/-- Outside the span, the previous equations by themselves leave the later
linear response unrestricted, even with every row in the same code module. -/
theorem exists_response_of_notMem_span (weight : Check → Row → F) (w : Row → F)
    (outside : w ∉ Submodule.span F (Set.range weight)) (source : Row → M) (target : M) :
    ∃ other : Row → M,
      (∀ i, (∑ r, weight i r • other r) = ∑ r, weight i r • source r) ∧
      (∑ r, w r • other r) = target := by
  classical
  let p := Submodule.span F (Set.range weight)
  obtain ⟨adjust, zero, atWeight⟩ := LinearMap.exists_extend_of_notMem (0 : p →ₗ[F] M) outside
    (target - ∑ r, w r • source r)
  have delta (q : Row → F) : (∑ r, q r • adjust (Pi.single r (1 : F))) = adjust q := by
    have expansion : (∑ r, q r • Pi.single r (1 : F)) = q := by
      ext r
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]
    calc
      _ = adjust (∑ r, q r • Pi.single r (1 : F)) := by simp only [map_sum, map_smul]
      _ = _ := congrArg adjust expansion
  refine ⟨fun r => source r + adjust (Pi.single r (1 : F)), ?_, ?_⟩
  · intro i
    have member : weight i ∈ p := Submodule.subset_span ⟨i, rfl⟩
    have gone : adjust (weight i) = 0 := LinearMap.congr_fun zero ⟨weight i, member⟩
    simp only [smul_add, Finset.sum_add_distrib, delta, gone, add_zero]
  · simp only [smul_add, Finset.sum_add_distrib, delta, atWeight]
    abel

end WeightSpan

omit [DecidableEq Position] in
open scoped Classical in
/-- Count the columns on which at least one weighted check fails. -/
def disagreementColumns {F Row Check : Type} [Field F] [Fintype Row]
    [AddCommGroup Symbol] [Module F Symbol]
    (C : Submodule F (Position → Symbol)) (raw : Row → Position → Symbol)
    (weight : Check → Row → F) (response : Check → C) : Finset Position :=
  Finset.univ.filter fun j => ∃ i, (∑ r, weight i r • raw r j) ≠ (response i).val j

omit [DecidableEq Position] in
open scoped Classical in
/-- Stacked checks either admit a common coded source or jointly disagree
with the raw source on at least the minimum distance of the code. -/
theorem coded_source_or_distance {F Row Check : Type} [Field F]
    [Fintype Row] [Fintype Check] [AddCommGroup Symbol] [Module F Symbol]
    (C : Submodule F (Position → Symbol)) (raw : Row → Position → Symbol)
    (weight : Check → Row → F) (response : Check → C) :
    (∃ source : Row → C, ∀ i, (∑ r, weight i r • source r) = response i) ∨
      Code.minDist (C : Set (Position → Symbol)) ≤
        (disagreementColumns C raw weight response).card := by
  classical
  by_cases consistent : ∀ a : Check → F, (∑ i, a i • weight i) = 0 →
      (∑ i, a i • response i) = 0
  · exact Or.inl (exists_coded_source C weight response consistent)
  push Not at consistent
  obtain ⟨a, hweight, hresponse⟩ := consistent
  let residual : C := ∑ i, a i • response i
  have nonzero : (residual : Position → Symbol) ≠ 0 := by
    intro h
    exact hresponse (Subtype.ext h)
  refine Or.inr ((Code.minDist_le_dist residual.property C.zero_mem nonzero).trans
    (Finset.card_le_card ?_))
  intro j hj
  simp only [disagreementColumns, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  by_contra! agrees
  apply hj
  change C.subtype residual j = 0
  simp only [residual, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    Submodule.subtype_apply]
  simp_rw [← agrees]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have zeroWeight (r : Row) : (∑ i, a i * weight i r) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hweight r
  simp [zeroWeight]

/-- There is no union over second responses or independence assumption about
their choice. Only the two explicit later column samplers are independent. -/
theorem product_bound (C : Set (Position → Symbol)) (raw first : Position → Symbol)
    (codedFirst : first ∈ C) (firstQueries secondQueries : ℕ)
    [SampleableType (Fin firstQueries → Position)] [SampleableType (Fin secondQueries → Position)]
    (respond : (Fin firstQueries → Position) → ProbComp (Position → Symbol)) :
    Pr{let accepted ← experiment C raw first firstQueries secondQueries respond}[accepted] ≤
      ColumnOpening.missBound Position firstQueries (hammingDist raw first) *
      ColumnOpening.missBound Position secondQueries (Code.minDist C-hammingDist raw first) := by
  classical
  let continuation (firstDraw : Fin firstQueries → Position) : ProbComp Prop := do
    let second ← respond firstDraw
    let secondDraw ← $ᵗ (Fin secondQueries → Position)
    pure (ColumnOpening.Agrees raw first firstDraw ∧ second ∈ C ∧ second ≠ first ∧
      ColumnOpening.Agrees raw second secondDraw)
  let risk := ColumnOpening.missBound Position secondQueries (Code.minDist C-hammingDist raw first)
  have inner (firstDraw : Fin firstQueries → Position) (second : Position → Symbol) :
      Pr{let secondDraw ← $ᵗ (Fin secondQueries → Position)}[
        ColumnOpening.Agrees raw first firstDraw ∧ second ∈ C ∧ second ≠ first ∧
          ColumnOpening.Agrees raw second secondDraw] ≤ risk := by
    by_cases valid : second ∈ C ∧ second ≠ first
    · exact (prEvent_mono _ _ _ (fun _ accepted => accepted.2.2.2)).trans
        (ColumnOpening.probability_le raw second secondQueries _ (distance C raw first second codedFirst valid.1 valid.2))
    · have zero := prEvent_eq_zero_of_forall_not ($ᵗ (Fin secondQueries → Position))
        (fun secondDraw => ColumnOpening.Agrees raw first firstDraw ∧ second ∈ C ∧ second ≠ first ∧
          ColumnOpening.Agrees raw second secondDraw) (fun _ accepted => valid ⟨accepted.2.1,accepted.2.2.1⟩)
      rw [zero]
      exact zero_le
  have inside (firstDraw : Fin firstQueries → Position) :
      Pr{let accepted ← continuation firstDraw}[accepted] ≤ risk := by
    have bound := prEvent_bind_le_of_forall_le (respond firstDraw)
      (fun second => do
        let secondDraw ← $ᵗ (Fin secondQueries → Position)
        pure (ColumnOpening.Agrees raw first firstDraw ∧ second ∈ C ∧ second ≠ first ∧
          ColumnOpening.Agrees raw second secondDraw))
      (fun accepted => accepted) (fun second => by simpa only [prEvent_norm] using inner firstDraw second)
    simpa only [continuation,prEvent_norm] using bound
  have outside (firstDraw : Fin firstQueries → Position)
      (missed : ¬ColumnOpening.Agrees raw first firstDraw) :
      Pr{let accepted ← continuation firstDraw}[accepted] = 0 := by
    simp [continuation,missed,prEvent_norm]
  have multiplied := prEvent_bind_le_prEvent_mul_of_forall_le ($ᵗ (Fin firstQueries → Position)) continuation
    (ColumnOpening.Agrees raw first) (fun accepted => accepted)
    (fun firstDraw _ => by simpa only [prEvent_norm] using inside firstDraw)
    (fun firstDraw missed => by simpa only [prEvent_norm] using outside firstDraw missed)
  rw [ColumnOpening.probability_eq] at multiplied
  simpa only [experiment,continuation,risk,ColumnOpening.missBound,prEvent_norm] using multiplied

omit [DecidableEq Symbol] in
/-- The two phases can each batch many checks on their shared columns.
The second phase may choose its entire disagreement set after the first draw. -/
theorem disagreement_product_bound (firstBad : Finset Position)
    (distance firstQueries secondQueries : ℕ)
    [SampleableType (Fin firstQueries → Position)]
    [SampleableType (Fin secondQueries → Position)]
    (respond : (Fin firstQueries → Position) → ProbComp (Finset Position × Bool))
    (coverage : ∀ draw result, result ∈ support (respond draw) → result.2 = true →
      distance ≤ (firstBad ∪ result.1).card) :
    Pr{let firstDraw ← $ᵗ (Fin firstQueries → Position)
       let result ← respond firstDraw
       let secondDraw ← $ᵗ (Fin secondQueries → Position)}[
      (∀ i, firstDraw i ∉ firstBad) ∧ result.2 = true ∧
        ∀ i, secondDraw i ∉ result.1] ≤
      ColumnOpening.missBound Position firstQueries firstBad.card *
        ColumnOpening.missBound Position secondQueries (distance - firstBad.card) := by
  classical
  have misses (bad : Finset Position) (count delta : ℕ)
      [SampleableType (Fin count → Position)] (le : delta ≤ bad.card) :
      Pr{let draw ← $ᵗ (Fin count → Position)}[∀ i, draw i ∉ bad] ≤
        ColumnOpening.missBound Position count delta := by
    have card : hammingDist (fun j : Position => decide (j ∈ bad)) (fun _ => false) = bad.card := by
      simp [hammingDist]
    have event : ColumnOpening.Agrees (fun j => decide (j ∈ bad)) (fun _ => false)
        (queries := count) = (fun draw => ∀ i, draw i ∉ bad) := by
      funext draw
      apply propext
      simp [ColumnOpening.Agrees]
    simpa only [event, ColumnOpening.missBound] using
      ColumnOpening.probability_le (fun j => decide (j ∈ bad)) (fun _ => false) count delta
        (card ▸ le)
  let risk := ColumnOpening.missBound Position secondQueries (distance - firstBad.card)
  let continuation (draw : Fin firstQueries → Position) : ProbComp Prop := do
    let result ← respond draw
    let second ← $ᵗ (Fin secondQueries → Position)
    pure ((∀ i, draw i ∉ firstBad) ∧ result.2 = true ∧ ∀ i, second i ∉ result.1)
  have inside (draw : Fin firstQueries → Position) :
      Pr{let accept ← continuation draw}[accept] ≤ risk := by
    suffices bound : ∀ result ∈ support (respond draw),
        Pr{let second ← $ᵗ (Fin secondQueries → Position)}[
          (∀ i, draw i ∉ firstBad) ∧ result.2 = true ∧ ∀ i, second i ∉ result.1] ≤ risk by
      simpa only [continuation, prEvent_norm] using
        prEvent_bind_le_of_forall_le_of_support (respond draw) (fun result => do
          let second ← $ᵗ (Fin secondQueries → Position)
          pure ((∀ i, draw i ∉ firstBad) ∧ result.2 = true ∧ ∀ i, second i ∉ result.1))
          (fun accept : Prop => accept) (fun result supported => by
            simpa only [prEvent_norm] using bound result supported)
    intro result supported
    by_cases valid : result.2 = true
    · have cards := (coverage draw result supported valid).trans (Finset.card_union_le _ _)
      simpa only [prEvent_norm] using
        (prEvent_mono _ _ _ (fun _ accepted => accepted.2.2)).trans
          (misses result.1 secondQueries _ (by omega))
    · simp [prEvent_norm, valid]
  have outside (draw : Fin firstQueries → Position) (hit : ¬ ∀ i, draw i ∉ firstBad) :
      Pr{let accept ← continuation draw}[accept] = 0 := by
    simp [continuation, prEvent_norm, hit]
  have bound := prEvent_bind_le_prEvent_mul_of_forall_le ($ᵗ (Fin firstQueries → Position))
    continuation (fun draw => ∀ i, draw i ∉ firstBad) (fun accept => accept)
    (fun draw _ => by simpa only [prEvent_norm] using inside draw)
    (fun draw hit => by simpa only [prEvent_norm] using outside draw hit)
  simpa only [continuation, prEvent_norm, risk] using
    bound.trans (mul_le_mul' (misses firstBad firstQueries _ le_rfl) le_rfl)

/-- The two response families share a coded source or their disagreement
sets cover at least one minimum-distance support. -/
theorem paired_source_or_distance {F Row First Second : Type} [Field F]
    [Fintype Row] [Fintype First] [Fintype Second] [AddCommGroup Symbol] [Module F Symbol]
    (C : Submodule F (Position → Symbol)) (raw : Row → Position → Symbol)
    (firstWeight : First → Row → F) (first : First → C)
    (secondWeight : Second → Row → F) (second : Second → C) :
    (∃ source : Row → C,
      (∀ i, (∑ r, firstWeight i r • source r) = first i) ∧
      (∀ i, (∑ r, secondWeight i r • source r) = second i)) ∨
    Code.minDist (C : Set (Position → Symbol)) ≤
      (disagreementColumns C raw firstWeight first ∪
        disagreementColumns C raw secondWeight second).card := by
  classical
  rcases coded_source_or_distance C raw (Sum.elim firstWeight secondWeight)
      (Sum.elim first second) with compatible | far
  · obtain ⟨source, equations⟩ := compatible
    exact Or.inl ⟨source, fun i => equations (.inl i), fun i => equations (.inr i)⟩
  · right
    have union : disagreementColumns C raw (Sum.elim firstWeight secondWeight)
          (Sum.elim first second) =
          disagreementColumns C raw firstWeight first ∪ disagreementColumns C raw secondWeight second := by
      ext j
      simp [disagreementColumns, Sum.exists]
    rw [← union]
    exact far

omit [DecidableEq Position] in
open scoped Classical in
/-- A fresh-draw probability bound for the concrete incompatibility event
of two families of coded responses. The second family includes its weights,
so neither the two batches nor the weighted words need be identical. -/
theorem weighted_product_bound {F Row First Second : Type} [Field F]
    [Fintype Row] [Fintype First] [Fintype Second] [AddCommGroup Symbol] [Module F Symbol]
    (C : Submodule F (Position → Symbol)) (raw : Row → Position → Symbol)
    (firstWeight : First → Row → F) (first : First → C)
    (firstQueries secondQueries : ℕ)
    [SampleableType (Fin firstQueries → Position)] [SampleableType (Fin secondQueries → Position)]
    (respond : (Fin firstQueries → Position) → ProbComp ((Second → Row → F) × (Second → C))) :
    Pr{let draw₁ ← $ᵗ (Fin firstQueries → Position)
       let second ← respond draw₁
       let draw₂ ← $ᵗ (Fin secondQueries → Position)}[
      (∀ i, draw₁ i ∉ disagreementColumns C raw firstWeight first) ∧
      (¬ ∃ source : Row → C,
        (∀ i, (∑ r, firstWeight i r • source r) = first i) ∧
        (∀ i, (∑ r, second.1 i r • source r) = second.2 i)) ∧
      (∀ i, draw₂ i ∉ disagreementColumns C raw second.1 second.2)] ≤
      ColumnOpening.missBound Position firstQueries (disagreementColumns C raw firstWeight first).card *
        ColumnOpening.missBound Position secondQueries
          (Code.minDist (C : Set (Position → Symbol)) -
            (disagreementColumns C raw firstWeight first).card) := by
  classical
  let mark (second : (Second → Row → F) × (Second → C)) : Finset Position × Bool :=
    (disagreementColumns C raw second.1 second.2,
      decide (¬ ∃ source : Row → C,
        (∀ i, (∑ r, firstWeight i r • source r) = first i) ∧
        (∀ i, (∑ r, second.1 i r • source r) = second.2 i)))
  have cover (draw : Fin firstQueries → Position) (result : Finset Position × Bool)
      (member : result ∈ support (mark <$> respond draw)) (marked : result.2 = true) :
      Code.minDist (C : Set (Position → Symbol)) ≤
        (disagreementColumns C raw firstWeight first ∪ result.1).card := by
    rw [support_map, Set.mem_image] at member
    obtain ⟨second, _, rfl⟩ := member
    have absent := of_decide_eq_true marked
    rcases paired_source_or_distance C raw firstWeight first second.1 second.2 with compatible | far
    · exact (absent compatible).elim
    · exact far
  simpa only [mark, decide_eq_true_eq, prEvent_norm] using
    disagreement_product_bound (disagreementColumns C raw firstWeight first)
      (Code.minDist (C : Set (Position → Symbol))) firstQueries secondQueries
      (fun draw => mark <$> respond draw) cover

end
end FormalProof4FHE.HasteBoots.AdaptiveTwoOpeningColumns
