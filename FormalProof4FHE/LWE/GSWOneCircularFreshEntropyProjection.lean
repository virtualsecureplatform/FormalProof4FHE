import FormalProof4FHE.LWE.GSWOneCircularRowColumnEstimate

/-! # A weighted Walsh bound for any binary secret distribution -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FreshEntropy
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RowColumn (rate change branch compressed)
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (sum_expect abs_mean)

/-! ## Collision probability of an arbitrary source of binary secrets -/

section

variable {S J X : Type} [Fintype S] [Fintype J] [Fintype X]

omit [Fintype X] in
theorem selected (μ : S → ℝ) (a : S → J) (T : J → S → ℝ)
    (h : ∀ i, (∑ s, (T i s)^2) ≤ 1) :
    (∑ s, μ s * |T (a s) s|) ≤ Real.sqrt ((∑ s, μ s ^ 2) * Fintype.card J) := by
  apply Real.le_sqrt_of_sq_le
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simp only [sq_abs]
  calc
    _ ≤ ∑ s, ∑ i, (T i s)^2 :=
      Finset.sum_le_sum fun s _ ↦ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (a s))
    _ = ∑ i, ∑ s, (T i s)^2 := Finset.sum_comm
    _ ≤ ∑ _ : J, (1:ℝ) := Finset.sum_le_sum fun i _ ↦ h i
    _ = _ := by simp

omit [Fintype J] in
theorem convex (μ : S → ℝ) (hμ : ∀ s, 0 ≤ μ s) (P : ProbComp X) (F : X → S → ℝ)
    {δ : ℝ} (h : ∀ x ∈ support P, (∑ s, μ s * |F x s|) ≤ δ) :
    (∑ s, μ s * |expectation P (fun x ↦ F x s)|) ≤ δ := by
  refine (Finset.sum_le_sum (fun s _ ↦
    mul_le_mul_of_nonneg_left (abs_mean _ _) (hμ s))).trans ?_
  simp_rw [← expectation_const_mul]
  rw [← sum_expect P (fun x s ↦ μ s * |F x s|)]
  exact (Mini.Remix.Roll.Wet.supported P h).trans_eq (expectation_const P δ)

end

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k

local notation "RingK" => ZMod (modulus k)

local notation "Col" => Fin (count k)
local notation "sample" => BinaryAux.draw k

local notation "Weights" => Bits (dimension k) → ℝ

noncomputable def root (d : ℕ) (μ : Weights) :=
  Real.sqrt ((∑ s, μ s ^ 2) * (((N+1)^d : ℕ):ℝ))

noncomputable def charge (d : ℕ) (μ : Weights) (ε : ℝ) :=
  (∑ s, μ s) * ε + root k d μ

theorem unit (D : offer) (c : Col) (j : ℕ) (z X : Obs) :
    (∑ s : Ks, (probe s (fun x ↦ test k D (X + z + change k c j x 0)))^2) ≤ 1 := by
  rw [NativeDiagonal.parseval]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ _ : Ks, (1:ℝ)^2 := Finset.sum_le_sum fun x _ ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (RowColumn.unit k D c j (fun _ ↦ z) X
        (fun _ ↦ false) x) _
    _ = _ := by simp

theorem weighted {A B L : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype L]
    (P : ProbComp (A → B)) (v : A → ℝ) (g : A → B → ℝ)
    (μ : A → ℝ) (hμ : ∀ s, 0 ≤ μ s)
    (h : ∀ X, (∑ s, g s X ^ 2) ≤ 1)
    (hp : ∀ X ∈ support P, ∃ (a : A → L) (b : L → B), ∀ s, X s = b (a s))
    (he : ∀ s, v s = expectation P (fun X ↦ g s (X s))) :
    (∑ s, μ s * |v s|) ≤ Real.sqrt ((∑ s, μ s ^ 2) * Fintype.card L) := by
  simp_rw [he]
  refine convex μ hμ P (fun X s ↦ g s (X s)) ?_
  intro X hX
  obtain ⟨a,b,hb⟩ := hp X hX
  simp only [hb]
  exact selected μ a (fun i s ↦ g s (b i)) (fun _ ↦ h _)

theorem model (d : ℕ) (D : offer) (c : Col) (j : ℕ) (z : Obs) (y : RingK)
    (μ : Weights) (hμ : ∀ s, 0 ≤ μ s) :
    (∑ s, μ s * |probe s (fun x ↦ compressed k d D c j s z x y)|) ≤ root k d μ := by
  let g := fun (s : Ks) (X : Obs) ↦
    probe s (panel k D c j (fun _ ↦ z) (X + (0,Pi.single c y)) s)
  rw [root,← BinaryAux.image_card]
  refine weighted (L := BinaryAux.Image k d) (sample d)
    (fun s ↦ probe s (fun x ↦ compressed k d D c j s z x y)) g μ hμ ?_
    (BinaryAux.draw_short k d) ?_
  · intro X
    have ht := unit k D c j z (X + (0,Pi.single c y))
    dsimp [g,RowColumn.panel]
    exact ht
  intro s
  exact RowColumn.model k d D c j s (fun _ ↦ z) y

end

/-! ## Weighted Walsh coefficients for a single response column -/

section

variable {A B : Type} [Fintype A] [Fintype B] {μ : A → ℝ}

theorem mean [Nonempty B] (hμ : ∀ s, 0 ≤ μ s) (F : A → B → ℝ) {δ : ℝ}
    (h : ∀ x, (∑ s, μ s * |F s x|) ≤ δ) :
    (∑ s, μ s * |𝔼 x, F s x|) ≤ δ := by
  refine (Finset.sum_le_sum (fun s _ ↦
    mul_le_mul_of_nonneg_left (Finset.abs_expect_le _ _) (hμ s))).trans ?_
  simp only [Finset.mul_expect]
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_le Finset.univ_nonempty fun x _ ↦ h x

omit [Fintype B] in
theorem triangle (hμ : ∀ s, 0 ≤ μ s) (f g : A → ℝ) {δ θ : ℝ}
    (hf : (∑ s, μ s * |f s|) ≤ δ) (hg : (∑ s, μ s * |g s|) ≤ θ) :
    (∑ s, μ s * |f s - g s|) ≤ δ + θ := by
  refine le_trans ?_ (add_le_add hf hg)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (hμ s)

omit [Fintype B] in
theorem total (hμ : ∀ s, 0 ≤ μ s) (T : Finset B) (F : A → B → ℝ) {δ : ℝ}
    (h : ∀ x ∈ T, (∑ s, μ s * |F s x|) ≤ δ) :
    (∑ s, μ s * |∑ x ∈ T, F s x|) ≤ T.card * δ := by
  refine (Finset.sum_le_sum (fun s _ ↦
    mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hμ s))).trans ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum h

end

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k

local notation "RingK" => ZMod (modulus k)

local notation "Col" => Fin (count k)

local notation "Weights" => Bits (dimension k) → ℝ

theorem coefficient (d : ℕ) (D : offer) (c : Col) (j : ℕ) (z : Obs) (y : RingK)
    {ε : ℝ} (hc : SourceRank.Close k d D ε) (μ : Weights) (hμ : ∀ s, 0 ≤ μ s) :
    (∑ s, μ s * |probe s (fun x ↦ branch k D c j s z x y)|) ≤ charge k d μ ε := by
  rw [charge,Finset.sum_mul]
  refine le_trans ?_ (add_le_add le_rfl (model k d D c j z y μ hμ))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (RowColumn.continuity k s _ _ fun _ ↦ hc s _) (hμ s)

theorem digit (d : ℕ) (D : offer) (c : Col) (j : ℕ) (z : Obs)
    {ε : ℝ} (hc : SourceRank.Close k d D ε) (μ : Weights) (hμ : ∀ s, 0 ≤ μ s) :
    (∑ s, μ s * |layer k j (rate k D c s z) 0|) ≤ charge k d μ ε + charge k d μ ε := by
  let G := fun (u : ℕ) (s : Ks) ↦
    probe s (fun x ↦ avg k u (branch k D c j s z x) 0)
  have h (u : ℕ) : (∑ s, μ s * |G u s|) ≤ charge k d μ ε := by
    simp only [G,RowColumn.probe_avg]
    exact mean hμ (fun s (a : RingK) ↦ probe s (fun x ↦ branch k D c j s z x (2^u*a)))
      (fun a ↦ coefficient k d D c j z (2^u*a) hc μ hμ)
  have he (s : Ks) : layer k j (rate k D c s z) 0 = G (j+1) s - G j s := by
    rw [← RowColumn.exact_slice]
    exact NativeDiagonal.probe_linear s _ _
  simp_rw [he]
  exact triangle hμ _ _ (h _) (h _)

end

end FormalProof4FHE.LWE.GSWOneCircular.FreshEntropy
