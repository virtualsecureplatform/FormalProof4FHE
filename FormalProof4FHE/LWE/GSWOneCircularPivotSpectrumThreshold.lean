import FormalProof4FHE.LWE.GSWOneCircularPivotSpectrumViews

/-! # Orientation summaries chosen after inspecting parts of the normalized key -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PivotSpectrum
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open NativeSpan (mass applyRow matrix_kernel weighted)
open WalshProduct (energy factor signal)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open NativeWindow (prepare sample)
open OrientationResidual (residual)
open OrientationBudget (rounds ratio)

/-! ## Factoring a response matrix through a question and answer -/

section

variable {n : ℕ}
local notation "K" => Bits n
local notation "Mat" => Matrix (Bits n) (Bits n) ℝ

variable {R L : Type} [Fintype R] [Fintype L]

/-- A row chooses one question. The column supplies its answer, and
the entire row input may be used again in evaluating that answer. -/
theorem query_rank (A : Mat) (ask : K → R) (answer : R → K → L)
    (readout : K → L → ℝ) (h : ∀ b t, A b t = readout b (answer (ask b) t)) :
    A.rank ≤ Fintype.card R * Fintype.card L := by
  let P : Matrix K (R × L) ℝ :=
    Matrix.of fun b p ↦ if ask b = p.1 then readout b p.2 else 0
  let Q : Matrix (R × L) K ℝ :=
    Matrix.of fun p t ↦ if answer p.1 t = p.2 then 1 else 0
  have he : A = P * Q := by
    ext b t
    rw [h,Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [P,Q,Matrix.of_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
  rw [he,← Fintype.card_prod]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

theorem factor_rank (A : Mat) (ask : K → R) (feature : K → K → L)
    (he : ∀ b c, ask b = ask c → feature b = feature c)
    (h : ∀ b t u, feature b t = feature b u → A b t = A b u) :
    A.rank ≤ Fintype.card R * Fintype.card L := by
  let response : R → K → L :=
    Function.extend ask feature (fun _ ↦ feature (fun _ ↦ false))
  let readout := fun b ↦ Function.extend (feature b) (A b) (fun _ ↦ 0)
  apply query_rank A ask response readout
  intro b t
  have hz : response (ask b) = feature b := by
    unfold response Function.extend
    split
    next hh => exact he _ _ hh.choose_spec
    next hh => exact (hh ⟨b,rfl⟩).elim
  rw [hz]
  unfold readout Function.extend
  split
  next hh => exact h b _ _ hh.choose_spec.symm
  next hh => exact (hh ⟨t,rfl⟩).elim

end

/-! ## Selecting a summary of the orientations using the normalized key -/

section

open StoredParity.Circuit.Correction.Worst.Padding (dim_formula)
open ProjectionCells (response)
open ProjectionSize (low)
open HelperEntropy (exchange)
open NativeOrientation (act)
open NativeBias (pay)

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "Obs" => HelperEntropy.Observation k

open NativePivot (place write)
open NativeOrientation (select pivot normal)
open NativeShift (owner)
open NativeBias (pattern)
open Tangent.Clique.Direct.Complement (flipRaw negateRows indicator flag)
open GSWQuadraticPreimageGSW

variable {V L : Type}

/-- Equality of all public samples and the selected controls. -/
def ReadsSame (I : Finset (Fin N)) (Y Z : Obs) : Prop :=
  ∀ c, (∀ i, owner k c = some i → i ∈ I) → column k Y c = column k Z c

/-- One can choose I separately for each set of possible normalized
views. The answer function may use the whole set as well. -/
def Chosen (h : ℕ) (data : Obs → V) : Prop :=
  ∀ X, ∃ I : Finset (Fin N), I.card ≤ h ∧
    ∀ Y ∈ views k X, ∀ Z ∈ views k X, ReadsSame k I Y Z → data Y = data Z

theorem invariant (f : Set Obs → V) : Chosen k 0 (fun Y ↦ f (views k Y)) := by
  intro X
  refine ⟨∅,le_rfl,?_⟩
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _
  simp only [same_views]

theorem chosen (pick : Set Obs → Finset (Fin N)) {h : ℕ}
    (hs : ∀ X, (pick (views k X)).card ≤ h) (data : Obs → V)
    (he : ∀ Y Z, views k Y = views k Z →
      ReadsSame k (pick (views k Y)) Y Z → data Y = data Z) : Chosen k h data := by
  intro X
  refine ⟨_,hs X,?_⟩
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hh
  exact he _ _ ((same_views k a X).trans (same_views k b X).symm)
    (by rw [same_views]; exact hh)

def Uses (F : Family) (feature : Obs → Ks → L) : Prop :=
  ∀ Y t u, feature Y t = feature Y u → pay k F Y t = pay k F Y u

theorem rank_le [Fintype L] {h : ℕ} (F : Family) (feature : Obs → Ks → L)
    (hc : Chosen k h feature) (hf : Uses k F feature) (X : Obs) :
    (table k F X).rank ≤ 2^h * Fintype.card L := by
  obtain ⟨I,hi,he⟩ := hc X
  let ask : Ks → (↥I → Bool) := fun b i ↦ b i.val
  have hs : Fintype.card (↥I → Bool) ≤ 2^h := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) hi
  refine le_trans ?_ (Nat.mul_le_mul_right _ hs)
  apply factor_rank _ ask (fun b ↦ feature (prepare k b X))
  · intro b c hbc
    refine he _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ ?_
    intro j hj
    apply prepared_column
    exact fun i hh ↦ congrFun hbc ⟨i,hj i hh⟩
  exact fun b t u ht ↦ hf _ _ _ ht

theorem via [Fintype L] {h : ℕ} (F : Family) (data : Obs → V) (answer : V → Ks → L)
    (hc : Chosen k h data) (hf : Uses k F (fun Y ↦ answer (data Y)))
    (hr : 2^h * Fintype.card L ≤ 2^(N/2)) : Local k F := by
  have ht : Chosen k h (fun Y ↦ answer (data Y)) := by
    intro X
    obtain ⟨I,hi,he⟩ := hc X
    exact ⟨I,hi,fun Y hy Z hz hh ↦ congrArg answer (he Y hy Z hz hh)⟩
  exact fun X ↦ (rank_le k F _ ht hf X).trans hr

end

/-! ## Arbitrary real thresholds on orientations with view-dependent weights -/

section

open StoredParity.Circuit.Correction.Worst.Padding (dim_formula)
open ProjectionCells (response)
open ProjectionSize (low)
open HelperEntropy (exchange)
open NativeOrientation (act)
open NativeBias (pay)

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "Obs" => HelperEntropy.Observation k

abbrev Weight (k : ℕ) := (Fin (dimension k) → ℝ) × ℝ

noncomputable def threshold (w : Weight k) (t : Ks) : Bool :=
  decide (w.2 ≤ ∑ i, if t i then w.1 i else 0)

/-- The real coefficients and threshold need no precision bound. -/
def ReadsThreshold (F : Family) : Prop :=
  ∃ (h : ℕ) (weights : Obs → Weight k), h+1 ≤ N/2 ∧ Chosen k h weights ∧
    Uses k F (fun Y ↦ threshold k (weights Y))

theorem threshold_local (F : Family) (hx : ReadsThreshold k F) : Local k F := by
  obtain ⟨h,w,hh,hc,hf⟩ := hx
  apply via k F w (threshold k) hc hf
  rw [Fintype.card_bool,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) hh

theorem thresholds (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (hs : ∀ᶠ i in atTop, ReadsThreshold i (restored i (f i))) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply original d hd hl P f hf
  filter_upwards [hs] with i hi
  exact threshold_local i _ hi

def Summarizes (F : Family) : Prop :=
  ∃ (h r : ℕ) (φ : Obs → Ks → Bits r), h+r ≤ N/2 ∧ Chosen k h φ ∧ Uses k F φ

theorem summaries (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (hs : ∀ᶠ i in atTop, Summarizes i (restored i (f i))) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply original d hd hl P f hf
  filter_upwards [hs] with i hi
  obtain ⟨h,r,φ,hr,hc,hu⟩ := hi
  intro X
  apply (rank_le i _ φ hc hu X).trans
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_add]
  exact Nat.pow_le_pow_right (by decide) hr

end

end FormalProof4FHE.LWE.GSWOneCircular.PivotSpectrum
