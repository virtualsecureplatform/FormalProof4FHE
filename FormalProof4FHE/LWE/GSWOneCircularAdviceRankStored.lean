import FormalProof4FHE.LWE.GSWOneCircularAdviceRankBound

/-! # Exponential rank for blocks selected by the public bodies -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.AdviceRank

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard Mixture)
open StoredParity.Circuit
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank observe_blank)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open HelperEntropy (remaining)
open NativeSpan (mass weighted applyRow matrix_kernel entry center)
open Extrapolate (score)
open BoundedMoment

/-! ## Changing the row map by a column label -/

section

variable {I X Y L : Type} [Fintype I] [Fintype L] [Finite Y]

/-- The row map can depend on a label of the column. The resulting
column space lies in a sum of at most one copy per label. -/
theorem reindex (A : Matrix Y I ℝ) (B : Matrix X I ℝ) (z : I → L) (g : L → X → Y)
    (h : ∀ x i, B x i = A (g (z i) x) i) :
    B.rank ≤ Fintype.card L * A.rank := by
  let V := Submodule.span ℝ (Set.range A.col)
  let P : (L → V) →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun v x ↦ ∑ l, (v l).val (g l x)
      map_add' := fun u v ↦ by ext x; simp [Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by ext x; simp [Finset.mul_sum] }
  have he : Submodule.span ℝ (Set.range B.col) ≤ LinearMap.range P := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    let v : V := ⟨A.col i,Submodule.subset_span ⟨i,rfl⟩⟩
    refine ⟨fun l ↦ if l = z i then v else 0,?_⟩
    ext x
    change (∑ l, (if l = z i then v else (0:V)).val (g l x)) = B x i
    rw [Finset.sum_eq_single (z i),ite_eq_left rfl,h]
    · rfl
    · intro l _ hl
      rw [ite_eq_right hl]
      rfl
    · simp
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono he).trans (P.finrank_range_le.trans ?_)
  simp [Module.finrank_pi_fintype,V]

end

/-! ## Charging one copy per exterior assignment -/

section

open NativeFixedBody (test patch)
open NativeShift (shifted shifted_gates shift_ideal)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open IntervalDepth (costAt residue translate collect comparison)
open DisplacedBlocks (outside shift)
open GSWMixedStoredView

variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "Obs" => HelperEntropy.Observation k
local notation "classK" => Bits (dimension k) → ViewObserver k
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "free" => blank k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "offer" => ViewObserver k
local notation "quota" => NativeHints.budget k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "Cost" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))

noncomputable def read (T : Cells) (p : Pos) (f : offer) (b : Body) : classK :=
  fun s ↦ shifted k (test k p b b f) (shift k T s,0)

theorem read_rank (T : Cells) (p : Pos) (f : offer) (b : Body) :
    (table k (read k T p f b)).rank ≤
      2^(N - T.card) * (DisplacedRank.table k T f b).rank := by
  let g := fun l (X : Obs) ↦ X.1 + patch k p (b-X.2) +
    outside k T (NativeHints.restore k T l)
  have he : Fintype.card (NativeHints.Label k T) = 2^(N - T.card) := by
    simp only [NativeHints.Label,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
      Finset.card_compl,Fintype.card_fin]
  rw [← he]
  refine reindex _ _ (NativeHints.record k T) g ?_
  intro X s
  have ha : NativeBlock.Apart T (NativeHints.restore k T (NativeHints.record k T s)) s :=
    fun _ hi ↦ (NativeHints.outside k T s hi).symm
  have h := DisplacedRank.query_row k T p f b _ s ha X
  simp only [table,of_apply,read,shifted,unpack,readView_storeTranscript]
  exact h

theorem read_gates (P : Polynomial ℕ) (T : Cells) (p : Pos) (f : offer)
    (hf : Mixture S f (P.eval k)) (b : Body) (s : K) :
    Mixture S (read k T p f b s) (Cost P) :=
  shifted_gates k _ _ (NativeFixedBody.gates k P f hf p b b) _

theorem cost (D : offer) (Z : Obs) (s : K) :
    NativeBlock.loss k (fresh k) (NativeResize.query k D Z) s =
      |observe k (shifted k D Z) s free - score idealView (shifted k D Z)| := by
  rw [NativeBlock.loss,NativeResize.query_fair,shift_ideal,observe_blank]
  have he : liftObserver (native k) N (publicSamples k) (shifted k D Z) =
      NativeResize.query k D Z := by
    funext X
    simp only [liftObserver,shifted,unpack,readView_storeTranscript,NativeResize.query]
  rw [he]

theorem read_cost (T : Cells) (p : Pos) (f : offer) (b : Body) :
    (𝔼 s, costAt k (fresh k) p f Q (fun _ ↦ Equiv.refl _) b s) =
      gap k (read k T p f b) := by
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [DisplacedRank.cost_eq k _ T]
  exact cost k _ _ _

theorem constant (D : offer) : (table k (fun _ ↦ D)).rank ≤ quota := by
  let A : Matrix Obs Unit ℝ := Matrix.of fun X _ ↦ Pr[= true | D (save X)].toReal
  change (A.submatrix id (fun _ : K ↦ ())).rank ≤ quota
  refine (Matrix.rank_submatrix_le _ _ _).trans ((Matrix.rank_le_card_width A).trans ?_)
  rw [Fintype.card_unit]
  unfold NativeHints.budget
  exact Nat.one_le_pow _ _ (by decide)

theorem zero_bound (P : Polynomial ℕ) {ε : ℝ} (ha : Bound k (Cost P) ε)
    (p : Pos) (f : offer) (hf : Mixture S f (P.eval k)) (b : Body) :
    (𝔼 s, costAt k (fresh k) p f (fun _ ↦ 0) (fun _ ↦ Equiv.refl _) b s) ≤ ε := by
  let D := test k p b b f
  let Z : Obs := (-(0:Mask),0)
  have hd : Mixture S (shifted k D Z) (Cost P) :=
    shifted_gates k _ _ (NativeFixedBody.gates k P f hf p b b) _
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) (ha _ (fun _ ↦ hd) (constant k _))
  intro s _
  rw [← cost]
  simp only [NativeBlock.loss,NativeResize.query_fair,NativeFixedBody.ideal_eq,D,Z,translate,
    vecMul_zero,zero_add,costAt,residue,Equiv.refl_apply,sub_self]

end

/-! ## Exponential rank for blocks chosen after seeing the bodies -/

section

open NativeFixedBody (test patch)
open NativeShift (shifted shifted_gates shift_ideal)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open IntervalDepth (costAt residue translate collect comparison)
open DisplacedBlocks (outside shift)
open GSWMixedStoredView

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "offer" => ViewObserver k
local notation "quota" => NativeHints.budget k
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "Cost" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))
local notation "Flow" => Bits (dimension k) → Equiv.Perm (Correction.Affine.Body k)

def Fits (f : offer) (b : Body) :=
  ∃ T : Cells, 2^(N - T.card) * (DisplacedRank.table k T f b).rank ≤ quota

noncomputable def bad (f : offer) (b : Body) : ℝ := if Fits k f b then 0 else 1

noncomputable def rare (f : offer) := 𝔼 b, bad k f b

theorem real_bound (P : Polynomial ℕ) {ε : ℝ} (ha : Bound k (Cost P) ε) (he : 0 ≤ ε)
    (p : Pos) (f : offer) (hf : Mixture S f (P.eval k)) (b : Body) :
    (𝔼 s, costAt k (fresh k) p f Q (fun _ ↦ Equiv.refl _) b s) ≤ ε + bad k f b := by
  unfold bad
  split
  next h =>
    obtain ⟨T,ht⟩ := h
    rw [add_zero,read_cost k T]
    exact ha _ (read_gates k P T p f hf b) ((read_rank k T p f b).trans ht)
  refine le_trans ?_ (le_add_of_nonneg_left he)
  exact Finset.expect_le Finset.univ_nonempty fun s _ ↦
    (DisplacedRank.cost_eq k (fresh k) ∅ p f b s).le.trans (NativeBlock.loss_unit k _ _ _)

theorem bound (P : Polynomial ℕ) {ε : ℝ} (ha : Bound k (Cost P) ε) (he : 0 ≤ ε)
    (f : offer) (hf : Mixture S f (P.eval k)) :
    advantage (native k) N (publicSamples k) (fresh k) f ≤
      (N:ℝ) * (ε + rare k f + ε) := by
  let B : Flow := fun _ ↦ Equiv.refl _
  refine (comparison k (fresh k) f).trans ((add_le_add (collect k (fresh k) f Q B)
    (collect k (fresh k) f (fun _ ↦ 0) B)).trans ?_)
  rw [← Finset.sum_add_distrib]
  have h (p : Pos) (_ : p ∈ Finset.univ) :
      (𝔼 b, 𝔼 s, costAt k (fresh k) p f Q B b s) +
      (𝔼 b, 𝔼 s, costAt k (fresh k) p f (fun _ ↦ 0) B b s) ≤ ε + rare k f + ε := by
    refine add_le_add ?_ (Finset.expect_le Finset.univ_nonempty fun b _ ↦ zero_bound k P ha p f hf b)
    refine (Finset.expect_le_expect fun b _ ↦ real_bound k P ha he p f hf b).trans ?_
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
    exact le_rfl
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum h

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (h : negligible (fun i ↦ ENNReal.ofReal (rare i (f i)))) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  obtain ⟨ε,hε,he⟩ := security hl (queryPoly (NativeFixedBody.budget P))
  refine negligible_of_eventuallyLE ?_ (scaled size
    (negligible_ofReal_add (negligible_ofReal_add hε h) hε))
  filter_upwards [he] with i hi
  rw [size_eq]
  exact ENNReal.ofReal_le_ofReal (bound i P hi.2 hi.1 (f i) (hf i))

end

end FormalProof4FHE.LWE.GSWOneCircular.AdviceRank
