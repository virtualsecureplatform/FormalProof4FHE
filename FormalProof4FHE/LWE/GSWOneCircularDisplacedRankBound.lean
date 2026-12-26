import FormalProof4FHE.LWE.GSWOneCircularDisplacedRankAverage
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotCriterion

/-! # Security from the rank of translated stored views -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.DisplacedRank

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Small Mixture)
open StoredParity.Circuit
open NativeHints (response)
open NativeFixedBody (test patch)
open NativeBlock (Apart Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open IntervalDepth (costAt residue translate collect comparison)
open Tangent.Clique.Direct.Reorder.Block (cubic)
open DisplacedBlocks (Covered Priced)

/-! ## Restricting the translated acceptance matrix to a secret block -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "Cost" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))
open NativeBlock (loss row)
open Restriction (join)
open DisplacedBlocks (inside outside shift split_shift phase)
local notation "Obs" => HelperEntropy.Observation k
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "Wires" => HelperEntropy.signals k
local notation "S" => StoredParity.Circuit.wires k

/-- Each column is the full acceptance function after a binary sum
of simultaneous shifts. All bodies, including public bodies, are fixed. -/
noncomputable def table (T : Cells) (f : ViewObserver k) (b : Body) : Matrix Mask Ks ℝ :=
  Matrix.of fun A t ↦ response k f (A + inside k T t) b

noncomputable def query (T : Cells) (p : Pos) (f : ViewObserver k) (b : Body) (t : Ks) :
    Check := NativeResize.query k (test k p b b f) (shift k T t,0)

theorem query_row (T : Cells) (p : Pos) (f : ViewObserver k) (b : Body) (s t : Ks)
    (h : Apart T s t) (X : Obs) :
    row k (query k T p f b t) X =
      table k T f b (X.1 + patch k p (b-X.2) + outside k T s) t := by
  rcases X with ⟨A,z⟩
  simp only [query,NativeBlock.row,NativeResize.query,Prod.mk_add_mk,add_zero,NativeFixedBody.test_save]
  rw [add_right_comm A (shift k T t),split_shift k T s t h,← add_assoc]
  rfl

theorem query_rank {d : ℕ} (T : Cells) (p : Pos) (f : ViewObserver k) (b : Body)
    (s : Ks) (w : Bits d → Ks) (hw : ∀ t, Apart T s (w t)) :
    (Matrix.of fun X i ↦ row k (query k T p f b (w i)) X).rank ≤ (table k T f b).rank := by
  let g := fun X : Obs ↦ X.1 + patch k p (b-X.2) + outside k T s
  have he : (Matrix.of fun X i ↦ row k (query k T p f b (w i)) X) =
      (table k T f b).submatrix g w := by
    ext X i
    exact query_row k T p f b s _ (hw i) X
  rw [he]
  exact Matrix.rank_submatrix_le _ g w

variable (χ : ProbComp (ZMod (modulus k)))

theorem cost_eq (T : Cells) (p : Pos) (f : ViewObserver k) (b : Body) (s : Ks) :
    costAt k χ p f Q (fun _ ↦ Equiv.refl _) b s = loss k χ (query k T p f b s) s := by
  rw [costAt,Equiv.refl_apply,add_sub_cancel_right,← phase k T s,
    ← add_zero (binaryEmbed s ᵥ* (-shift k T s))]
  simp only [loss,query,NativeResize.query_fair,NativeFixedBody.ideal_eq,residue,
    ← translate,neg_neg]

theorem per_body (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k χ d (Cost P) 1 δ) (hδ : 0 ≤ δ)
    (p : Pos) (f : ViewObserver k) (hf : Mixture S f (P.eval k)) (b : Body)
    (T : Cells) (ht : d ≤ T.card) :
    (𝔼 s, costAt k χ p f Q (fun _ ↦ Equiv.refl _) b s) ≤
      Real.sqrt ((table k T f b).rank * δ) := by
  simp_rw [cost_eq k χ T]
  have hg (s) : Mixture Wires (query k T p f b s) (Cost P) :=
    NativeResize.query_gate k _ _ (NativeFixedBody.gates k P _ hf p b _) _
  rw [NativeBlock.cell_mean (fun _ ↦ T) (fun _ _ _ ↦ rfl)]
  refine Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_
  rw [NativeBlock.average_cell ht s (fun t ↦ loss k χ (query k T p f b t) t)]
  refine Finset.expect_le Finset.univ_nonempty fun y _ ↦ ?_
  let e := Interaction.layout ht
  let u := NativeBlock.exterior ht s y
  let w := fun a : Bits d ↦ join e Bool (a,u)
  have ha := ranked k χ hp e u (fun a ↦ query k T p f b (w a)) (fun _ ↦ hg _)
  have hr := query_rank k T p f b s w (fun a ↦ NativeBlock.cell_kept ht s a y)
  exact Real.le_sqrt_of_sq_le (ha.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) hδ))

end

/-! ## Uniform bodies with exceptional ranks -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "Cost" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))

local notation "S" => StoredParity.Circuit.wires k
local notation "Flow" => Bits (dimension k) → Equiv.Perm (Correction.Affine.Body k)
variable (χ : ProbComp (ZMod (modulus k)))

/-- Under a uniform body, how often is every sufficiently large block above the rank cutoff? -/
def Fits (d m : ℕ) (f : ViewObserver k) (b : Body) :=
  ∃ T : Cells, d ≤ T.card ∧ (table k T f b).rank ≤ m

noncomputable def bad (d m : ℕ) (f : ViewObserver k) (b : Body) : ℝ :=
  if Fits k d m f b then 0 else 1

noncomputable def rare (d m : ℕ) (f : ViewObserver k) : ℝ :=
  𝔼 b, bad k d m f b

theorem unit_zero (p : Pos) (f : ViewObserver k) (b : Body) (s : Ks) :
    costAt k χ p f (fun _ ↦ 0) (fun _ ↦ Equiv.refl _) b s ≤ 1 := by
  have h := NativeBlock.loss_unit k χ (NativeResize.query k (test k p b b f) (-(0:Mask),0)) s
  simp only [NativeBlock.loss,NativeResize.query_fair,NativeFixedBody.ideal_eq,translate,
    vecMul_zero,zero_add] at h
  simpa only [costAt,residue,Equiv.refl_apply,add_sub_cancel_right] using h

theorem zero_cover {d : ℕ} (f : ViewObserver k) (b : Body) (T : Cells)
    (ht : d ≤ T.card) : Covered k d 1 f (fun _ ↦ 0) b :=
  ⟨fun _ ↦ T,fun _ ↦ 0,fun _ _ _ ↦ rfl,fun _ ↦ ht,fun _ ↦ by simp,
    fun _ ↦ ⟨{0},by simp,fun _ _ ↦ ⟨0,Finset.mem_singleton_self _,fun _ ↦ rfl⟩⟩⟩

theorem pair_bound (P : Polynomial ℕ) {d m : ℕ} {δ : ℝ}
    (hp : Price k χ d (Cost P) 1 δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (hf : Mixture S f (P.eval k)) (p : Pos) (b : Body) :
    (𝔼 s, costAt k χ p f Q (fun _ ↦ Equiv.refl _) b s) +
    (𝔼 s, costAt k χ p f (fun _ ↦ 0) (fun _ ↦ Equiv.refl _) b s) ≤
      Real.sqrt (m * δ) + δ + 2 * bad k d m f b := by
  unfold bad
  split
  next h =>
    obtain ⟨T,ht,hm⟩ := h
    rw [mul_zero,add_zero]
    refine add_le_add ((per_body k χ P hp hδ p f hf b T ht).trans ?_) ?_
    · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hδ)
    exact DisplacedBlocks.per_body k χ P hp hδ p f (NativeTag.onMasks k f hf) _ b
      (zero_cover k f b T ht)
  have ha := Finset.expect_le Finset.univ_nonempty (fun s _ ↦
    (cost_eq k χ ∅ p f b s).le.trans (NativeBlock.loss_unit k χ _ s))
  have he := Finset.expect_le Finset.univ_nonempty (fun s _ ↦ unit_zero k χ p f b s)
  refine (add_le_add ha he).trans ?_
  linarith only [hδ,Real.sqrt_nonneg (m * δ)]

theorem bound (P : Polynomial ℕ) {d m : ℕ} {δ : ℝ}
    (hp : Price k χ d (Cost P) 1 δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (hf : Mixture S f (P.eval k)) :
    advantage (native k) N (publicSamples k) χ f ≤
      (N:ℝ) * (Real.sqrt (m * δ) + δ + 2 * rare k d m f) := by
  let B : Flow := fun _ ↦ Equiv.refl _
  refine (comparison k χ f).trans ((add_le_add (collect k χ f Q B)
    (collect k χ f (fun _ ↦ 0) B)).trans ?_)
  rw [← Finset.sum_add_distrib]
  have h (p : Pos) (_ : p ∈ Finset.univ) :
      (𝔼 b, 𝔼 s, costAt k χ p f Q B b s) +
      (𝔼 b, 𝔼 s, costAt k χ p f (fun _ ↦ 0) B b s) ≤
        Real.sqrt (m * δ) + δ + 2 * rare k d m f := by
    rw [← Finset.expect_add_distrib]
    refine (Finset.expect_le_expect fun b _ ↦ pair_bound k χ P (m := m) hp hδ f hf p b).trans ?_
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,← Finset.mul_expect]
    exact le_rfl
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum h

end

/-! ## Negligible advantage with rare exceptional bodies -/

section

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
  (root_small)
open Tangent.Clique.Direct.Reorder.Block (fits)
open DisplacedBlocks (native_price interval_price)

/-- A body can choose the block nonuniformly. The exceptional measure
is taken on ordinary uniform bodies, independently of the encryption coins. -/
def Admits (D : ℕ → ℕ) (f : ∀ i, ViewObserver i) :=
  ∃ J : Polynomial ℕ, negligible (fun i ↦ ENNReal.ofReal (rare i (D i) (J.eval i) (f i)))

theorem secure {χ : ∀ i, ProbComp (ZMod (modulus i))} {D : ℕ → ℕ}
    (hp : Priced χ D) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (h : Admits D f) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (χ i) (f i))) := by
  obtain ⟨J,hJ⟩ := h
  obtain ⟨ε,hε,he⟩ := hp (queryPoly (NativeFixedBody.budget P)) 1
  have hr := root_small (scaled J hε)
  have hm := scaled size (negligible_ofReal_add (negligible_ofReal_add hr hε) (scaled 2 hJ))
  refine negligible_of_eventuallyLE ?_ hm
  filter_upwards [he] with i hi
  simp only [size_eq,Polynomial.eval_ofNat,Nat.cast_ofNat,Polynomial.eval_one] at hi ⊢
  exact ENNReal.ofReal_le_ofReal (bound i (χ i) P hi.2 hi.1 (f i) (hf i))

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (h : Admits (fun i ↦ dimension (atRoot i)) f) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) :=
  secure (native_price dimension (fun _ ↦ le_rfl) hl) P f hf h

theorem smaller (hl : Hard cubic) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (h : Admits (fun i ↦ cubic (atRoot i)) f) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) :=
  secure (native_price cubic fits hl) P f hf h

theorem interval (hl : Hard dimension) :
    ∃ D : ℕ → ℕ, IntervalDepth.Valid D ∧
      ∀ (P : Polynomial ℕ) (f : ∀ i, ViewObserver i),
        Small f P → Admits D f →
        negligible (fun i ↦ ENNReal.ofReal
          (advantage (native i) (dimension i) (publicSamples i) (IntervalCover.noise i) (f i))) := by
  obtain ⟨D,hD⟩ := IntervalDepth.growing hl
  exact ⟨D,hD,secure (interval_price hD)⟩

end

/-! ## Different summaries for different mask matrices -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Cells" => Finset (Fin (dimension k))

open DisplacedBlocks (inside Patterns)

theorem factor {I : Type} [Fintype I] (T : Cells) (f : ViewObserver k) (b : Body)
    (X : Mask → I → ℝ) (Y : I → Ks → ℝ)
    (h : ∀ A s, response k f (A + inside k T s) b = ∑ i, X A i * Y i s) :
    (table k T f b).rank ≤ Fintype.card I := by
  have he : table k T f b = Matrix.of X * Matrix.of Y := by
    ext A s
    exact h A s
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

theorem of_patterns {m : ℕ} (T : Cells) (f : ViewObserver k) (b : Body)
    (h : Patterns k m f b T) : (table k T f b).rank ≤ m := by
  obtain ⟨L,hL,hl⟩ := h
  choose r hr he using hl
  let a : Ks → L := fun s ↦ ⟨r s, hr s⟩
  let X := fun (A : Mask) (i : L) ↦ response k f (A + i.val) b
  let Y := fun (i : L) (s : Ks) ↦ if i = a s then (1:ℝ) else 0
  refine (factor k T f b X Y ?_).trans (by simpa using hL)
  intro A s
  simpa [X,Y,a] using he s A

/-- Each original mask may choose a different summary of the shift bits.
Only the total number of pairs of summaries and their values is counted. -/
theorem routed {I J : Type} [Fintype I] [Fintype J] (T : Cells) (f : ViewObserver k)
    (b : Body) (select : Mask → I) (read : I → Ks → J) (g : Mask → J → ℝ)
    (h : ∀ A s, response k f (A + inside k T s) b = g A (read (select A) s)) :
    (table k T f b).rank ≤ Fintype.card I * Fintype.card J := by
  let X := fun (A : Mask) (u : I × J) ↦ if u.1 = select A then g A u.2 else 0
  let Y := fun (u : I × J) (s : Ks) ↦ if u.2 = read u.1 s then (1:ℝ) else 0
  refine (factor k T f b X Y ?_).trans_eq (Fintype.card_prod _ _)
  intro A s
  simp [h,Fintype.sum_prod_type,X,Y]

end

end FormalProof4FHE.LWE.GSWOneCircular.DisplacedRank
