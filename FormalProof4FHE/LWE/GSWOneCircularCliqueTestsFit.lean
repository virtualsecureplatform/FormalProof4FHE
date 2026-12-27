import FormalProof4FHE.LWE.GSWOneCircularCliqueRangeSecurity

/-! # Polynomial approximations on an individual fresh transcript -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CliqueTests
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
open FreshEntropy (Source of_cap advice reserve error)
open NativeHints (Label as_message restore)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank toZero zero_bound)
open PrecisionGates (twoWidths twoWidths_fits)
open NativeShort (dist dif mem_dif)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)
open FreshSphere (order bits flip flip_eq spare)
open FreshSphere renaming radius → halfSize
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Products LinearPart product gadgetBlock signal_product at_level at_public)
open SparseClique (supports shift profile leaf changeGap few tokens)
open CliqueRange (depth)
open Interaction (Groups)

/-! ## Averaging polynomial approximations with different errors for every draw -/

section

def Fit (r b : ℕ) (f : ℕ → ℝ) (δ : ℝ) : Prop := ∃ P : Polynomial ℝ, P.natDegree < r ∧
  ∀ j ≤ b, |f j - P.eval (j : ℝ)| ≤ δ

section
open Polynomial
variable {r b : ℕ} {A : Type} [Fintype A]

theorem blend (hr : 0 < r) (f : A → ℕ → ℝ) (δ w : A → ℝ)
    (hf : ∀ x, Fit r b (f x) (δ x)) (hw : ∀ x, 0 ≤ w x) :
    Fit r b (fun j ↦ ∑ x, w x * f x j) (∑ x, w x * δ x) := by
  unfold Fit at hf
  choose P hd hp using hf
  refine ⟨∑ x, C (w x) * P x,?_,fun j hj ↦ ?_⟩
  · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := r-1) ?_) (by omega)
    intro x _
    exact (natDegree_C_mul_le _ _).trans (by have := hd x; omega)
  rw [eval_finsetSum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [eval_C_mul,← mul_sub,abs_mul,abs_of_nonneg (hw x)]
  exact mul_le_mul_of_nonneg_left (hp x j hj) (hw x)

theorem mean (hr : 0 < r) (f : A → ℕ → ℝ) (δ : A → ℝ)
    (hf : ∀ x, Fit r b (f x) (δ x)) :
    Fit r b (fun j ↦ 𝔼 x, f x j) (𝔼 x, δ x) := by
  have h := blend hr f δ (fun _ ↦ (Fintype.card A:ℝ)⁻¹) hf (by intros; positivity)
  simpa only [← div_eq_inv_mul,← Finset.sum_div,← Fintype.expect_eq_sum_div_card] using h

theorem draw (hr : 0 < r) (P : ProbComp A) (f : A → ℕ → ℝ) (δ : A → ℝ)
    (hf : ∀ x, Fit r b (f x) (δ x)) :
    Fit r b (fun j ↦ expectation P fun x ↦ f x j) (expectation P δ) :=
  blend hr f δ (fun x ↦ Pr[= x | P].toReal) hf (fun _ ↦ ENNReal.toReal_nonneg)

omit [Fintype A] in
theorem center {f : ℕ → ℝ} {δ : ℝ} (h : Fit r b f δ) (c σ : ℝ) (hs : |σ| = 1) :
    Fit r b (fun j ↦ σ * (f j - c)) δ := by
  obtain ⟨P,hd,hp⟩ := h
  refine ⟨C σ * (P - C c),?_,fun j hj ↦ ?_⟩
  · refine lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (natDegree_sub_le _ _)) ?_
    simpa using hd
  rw [eval_C_mul,eval_sub,eval_C,← mul_sub,abs_mul,hs,one_mul,sub_sub_sub_cancel_right]
  exact hp j hj

omit [Fintype A] in
theorem project {f : ℕ → ℝ} {δ ε : ℝ} (h : Fit r b f δ) (d : ℕ)
    (hd : d*r^2 ≤ b) (hb : ∀ j, d ≤ j → j ≤ b → |f j| ≤ ε) :
    |f 0| ≤ δ + (2*r:ℝ) * (δ+ε) := by
  obtain ⟨P,hp,hq⟩ := h
  have hz := hq 0 (Nat.zero_le _)
  rw [Nat.cast_zero] at hz
  refine (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub (f 0) (P.eval 0))).trans ?_
  refine add_le_add hz (Extrapolate.origin_bound d P hp _ ?_)
  intro j hj ht
  have hu := ht.trans hd
  refine (sub_le_iff_le_add.mp
    (abs_sub_abs_le_abs_sub (P.eval (j : ℝ)) (f j))).trans (add_le_add ?_ (hb _ hj hu))
  rw [abs_sub_comm]
  exact hq _ hu

end

end

/-! ## Separate approximation on every unmodified draw of the full fresh key -/

section
variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "Signs" => Finset (Fin (dimension k)) → Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Bags" => supports (dimension k)

local notation "Obs" => HelperEntropy.Observation k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)

local notation "Take" => Bits (dimension k) → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "Loss" => Bits (dimension k) → HelperEntropy.Observation k → ℝ
local notation "FitK" => Fit (CliqueRange.depth k) (FreshSphere.radius k * CliqueRange.depth k^2)

def raw (s : Ks) : ProbComp Obs :=
  (fun X ↦ X + (0,sig s)) <$> Tangent.Twin.fixed (fresh k) (count k) s

noncomputable def value (D : offer) (a : Signs) (X : Obs) (U : Rows) :=
  test k D (X + (0,-SparseClique.shift k (a U) U))

noncomputable def radial (D : offer) (a : Signs) (X : Obs) (j : ℕ) :=
  𝔼 U ∈ Bags (2*j), value k D a X U

noncomputable def scoreAt (s : Ks) (D : offer) (a : Signs) (j : ℕ) :=
  𝔼 U ∈ Bags (2*j), observeBody k D s (sig s - SparseClique.shift k (a U) U)

theorem fixed (s : Ks) (D : offer) (a : Signs) (U : Rows) :
    expectation (raw k s) (fun X ↦ value k D a X U) =
      observeBody k D s (sig s - SparseClique.shift k (a U) U) := by
  rw [raw,expectation_map]
  rw [observeBody,score,PartialSearch.event,NativeHints.translated,expectation_map]
  simp only [value,test,add_assoc,Prod.mk_add_mk,add_zero,sub_eq_add_neg]

theorem score_eq (s : Ks) (D : offer) (a : Signs) (j : ℕ) :
    scoreAt k s D a j = expectation (raw k s) (fun X ↦ radial k D a X j) := by
  simp only [scoreAt,← fixed,radial,expectation,Finset.expect_sum_comm,Finset.mul_expect]

theorem zero (s : Ks) (D : offer) (a : Signs) : scoreAt k s D a 0 = observe k D s s := by
  have hx : SparseClique.shift k (a ∅) ∅ = 0 := by
    rw [SparseClique.shift]
    suffices SparseClique.cross k (SparseClique.direction (modulus k) (a ∅) ∅) = 0 by
      rw [this,Matrix.mulVec_zero]
    funext p
    rcases p with ⟨i,j⟩
    cases j using Fin.cases <;> simp [SparseClique.cross,SparseClique.direction]
  simp [scoreAt,supports,hx,NativeHints.genuine_body]

def Reads (D : offer) (a : Take) (δ : Loss) :=
  ∀ s X, FitK (radial k D (a s) X) (δ s X)

noncomputable def bill (δ : Loss) := 𝔼 s, expectation (raw k s) (δ s)

noncomputable def orient (D : offer) (s : Ks) :=
  if observe k D s (blank k) ≤ observe k D s s then (1:ℝ) else -1

noncomputable def total (D : offer) (a : Take) (j : ℕ) :=
  𝔼 s, orient k D s * (scoreAt k s D (a s) j - observe k D s (blank k))

theorem sign_abs (D : offer) (s : Ks) : |orient k D s| = 1 := by
  unfold orient
  split <;> simp

theorem total_fit (D : offer) (a : Take) (δ : Loss) (hr : 0 < depth k) (ha : Reads k D a δ) :
    FitK (total k D a) (bill k δ) := by
  refine mean hr (fun s j ↦ orient k D s *
    (scoreAt k s D (a s) j - observe k D s (blank k)))
    (fun s ↦ expectation (raw k s) (δ s)) ?_
  intro s
  have hh := draw hr (raw k s) (radial k D (a s)) (δ s) (ha s)
  simp_rw [← score_eq] at hh
  exact center hh _ _ (sign_abs k D s)

end

end FormalProof4FHE.LWE.GSWOneCircular.CliqueTests
