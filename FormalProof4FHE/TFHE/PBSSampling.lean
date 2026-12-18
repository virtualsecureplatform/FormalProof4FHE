module

public import FormalProof4FHE.TFHE.PBSGaussian

@[expose] public section

/-!
# Selecting a row from a fresh table

A switching digit can determine both a table index and a sign. The raw
samples in distinct candidate entries need not be independent of one
another. Each candidate must be independent of the observation used to
select and weight it, including the preceding partial sum.
-/

open ProbabilityTheory MeasureTheory

namespace FormalProof4FHE.TFHE.PBSCheck.Tail

noncomputable section

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Independence from an observation preserves the draw's law given that
observation. Both kernels disintegrate the same joint law. -/
theorem conditionalLaw {α : Type*} [mα : MeasurableSpace α]
    {Y : Ω → α} {X : Ω → ℝ} (hy : Measurable Y) (hx : Measurable X)
    (indep : IndepFun Y X μ) :
    ∀ᵐ ω ∂(μ.trim hy.comap_le),
      HasLaw X (μ.map X) (condExpKernel μ (mα.comap Y) ω) := by
  let s := mα.comap Y
  let _ : MeasurableSpace Ω := mΩ
  have hs : s ≤ mΩ := hy.comap_le
  have hi : @IndepFun Ω Ω ℝ mΩ s _ id X μ := by
    change Indep (s.comap id) _ μ
    rw [MeasurableSpace.comap_id]
    exact indep
  have hid := measurable_id'' hs
  let a := (@condExpKernel Ω mΩ _ μ _ s).map X
  let ν := μ.map X
  let b := @Kernel.const Ω ℝ s _ ν
  have ha := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (μ := μ) hid hx (κ := a) (by
      unfold a
      rw [← trim_eq_map hs, Measure.compProd_map hx, compProd_trim_condExpKernel hs]
      exact (Measure.map_map (@measurable_id Ω s |>.prodMap hx) (hid.prodMk measurable_id)).symm)
  have hb := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (μ := μ) hid hx (κ := b) (by
      unfold b
      rw [Measure.compProd_const]
      exact hi.map_prod_eq_prod_map_map (@Measurable.aemeasurable Ω Ω mΩ s id μ hid) hx.aemeasurable)
  have h := ha.symm.trans hb
  rw [← trim_eq_map hs] at h
  filter_upwards [h] with ω hω
  refine ⟨hx.aemeasurable, ?_⟩
  simpa only [a, b, Kernel.map_apply _ hx, Kernel.const_apply] using hω

theorem law_of_conditional (hm : m ≤ mΩ)
    {X : Ω → ℝ} {ν : Measure ℝ} (hx : Measurable X)
    (h : ∀ᵐ ω ∂(μ.trim hm), HasLaw X ν (condExpKernel μ m ω)) :
    HasLaw X ν μ := by
  refine ⟨hx.aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hx hs, ← condExpKernel_comp_trim (μ := μ) hm,
    Measure.bind_apply (hx hs) (Kernel.aemeasurable _)]
  calc
    _ = ∫⁻ _ω, ν s ∂μ.trim hm := by
      apply lintegral_congr_ae
      filter_upwards [h] with ω hω
      rw [← Measure.map_apply hx hs, hω.map_eq]
    _ = _ := by simp [trim_measurableSet_eq hm MeasurableSet.univ]

variable {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

/-- A predictable lookup preserves the common law, conditionally as well
as marginally. The observation can also contain unrelated information. -/
theorem selectedLaw {α : Type*} [mα : MeasurableSpace α] {Y : Ω → α}
    {pick : Ω → ι} {raw : ι → Ω → ℝ} {ν : Measure ℝ}
    (hy : Measurable Y) (hp : Measurable[mα.comap Y] pick)
    (hx : ∀ j, Measurable (raw j)) (hl : ∀ j, HasLaw (raw j) ν μ)
    (hi : ∀ j, IndepFun Y (raw j) μ) :
    HasLaw (fun ω => raw (pick ω) ω) ν μ ∧
    ∀ᵐ ω ∂(μ.trim hy.comap_le), HasLaw (fun y => raw (pick y) y) ν
      (condExpKernel μ (mα.comap Y) ω) := by
  have he : ∀ᵐ ω ∂(μ.trim hy.comap_le), ∀ j,
      HasLaw (raw j) ν (condExpKernel μ (mα.comap Y) ω) := by
    apply ae_all_iff.mpr
    intro j
    have h := conditionalLaw hy (hx j) (hi j)
    rwa [(hl j).map_eq] at h
  have hc : ∀ᵐ ω ∂(μ.trim hy.comap_le), HasLaw (fun y => raw (pick y) y) ν
      (condExpKernel μ (mα.comap Y) ω) := by
    filter_upwards [he, history_fixed (μ := μ) hy.comap_le hp] with ω hω hf
    exact (hω (pick ω)).congr (hf.mono fun y h => by simp only [h])
  have hprod : Measurable (fun z : Ω × ι => raw z.2 z.1) :=
    measurable_from_prod_countable_left hx
  exact ⟨law_of_conditional hy.comap_le
    (hprod.comp (measurable_id.prodMk (hp.mono hy.comap_le le_rfl))) hc, hc⟩

/-- The only observations needed before selecting one candidate error are
the running weighted sum, the upcoming signed weight and the row index. -/
def rowObservation (bits : ℕ) (initial : Ω → ℝ) (table : ℕ → ι → Ω → ℝ)
    (weight : ℕ → Ω → ℝ) (pick : ℕ → Ω → ι) (i : ℕ) (ω : Ω) : ℝ × ℝ × ι :=
  (rowSum initial weight (fun j y => quantize bits (table j (pick j y) y)) i ω,
    weight i ω, pick i ω)

/-- For switching, the index selects the absolute digit's table entry.
The zero digit may use any entry with zero weight. For an external product
it can be the coefficient of the row polynomial read at the current index. -/
structure SampleTable (μ : Measure Ω) (ι : Type*) [MeasurableSpace ι]
    (count bits : ℕ) (B σ : ℝ) (initial : Ω → ℝ) where
  source : ErrorLaw bits σ
  table : ℕ → ι → Ω → ℝ
  pick : ℕ → Ω → ι
  weight : ℕ → Ω → ℝ
  small : ∀ i < count, ∀ ω, |weight i ω| ≤ B
  measurable : ∀ i < count, ∀ j, Measurable (table i j)
  observed : ∀ i < count, Measurable (rowObservation bits initial table weight pick i)
  law : ∀ i < count, ∀ j, HasLaw (table i j) source.measure μ
  independent : ∀ i < count, ∀ j,
    IndepFun (rowObservation bits initial table weight pick i) (table i j) μ

def SampleTable.toRows {count bits : ℕ} {B σ : ℝ} {initial : Ω → ℝ}
    (t : SampleTable μ ι count bits B σ initial) : SampleRows μ count bits B σ initial := by
  have visible (i : ℕ) : Measurable[MeasurableSpace.comap
      (rowObservation bits initial t.table t.weight t.pick i) inferInstance]
      (rowObservation bits initial t.table t.weight t.pick i) := Measurable.of_comap_le le_rfl
  have law (i : ℕ) (hi : i < count) :=
    selectedLaw (t.observed i hi) (visible i).snd.snd
      (t.measurable i hi) (t.law i hi) (t.independent i hi)
  exact {
    source := t.source
    raw := fun i ω => t.table i (t.pick i ω) ω
    weight := t.weight
    small := t.small
    law := fun i hi => (law i hi).1
    fresh := fun i hi => ⟨_, (t.observed i hi).comap_le, (visible i).fst,
      (visible i).snd.fst, (law i hi).2⟩
  }

/-- An alternative interface for a fresh signed-table switch and a binary
blind rotation. Enumerate external-product errors by their raw polynomial
coefficient, putting the shifted digit and wrap sign in the weight. There
is then just one candidate per external-product entry. -/
structure TableModel (p : Params) (u : ℕ) (μ : Measure Ω) where
  input : Ω → ℝ
  law : HasLaw input (gaussianReal 0 (sqProxy p.bkSD)) μ
  ks : SampleTable μ (Fin (halfStep p.ksBits)) (ksTerms p) p.lowBits 1 p.keySD
    (quantize 32 ∘ input)
  br : SampleTable μ Unit (brTerms p) 32 (maxDigit p) p.bkSD (fun _ => 0)
  iks : Ω → SwitchData p
  addr : Ω → AddressData p
  rotation : Ω → RotationData p u

def TableModel.toFresh {p : Params} {u : ℕ} (m : TableModel p u μ) :
    FreshModel p u μ where
  input := m.input
  law := m.law
  ks := m.ks.toRows
  br := m.br.toRows
  iks := m.iks
  addr := m.addr
  rotation := m.rotation

end
end FormalProof4FHE.TFHE.PBSCheck.Tail
