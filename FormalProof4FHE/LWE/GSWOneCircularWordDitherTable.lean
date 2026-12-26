import FormalProof4FHE.LWE.GSWOneCircularWordDitherMass

/-! # Averaging over the words selected for a response comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WordDither

open Finset
open WordRectangle (Form)

/-! ## Averaging over active entries in a mask column -/

section

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open BoundedMoment
open Extrapolate (score)
open NativeBias (uniform_average iid_average independentMean)
open LeftoverHash (binarySubsetSum)
open NativePublic (run bump)
open NativeParity (accept)
open HelperEntropy (exchange)
open NativeWord (bottom base perturbed table table_eq column same_mean Accurate)

variable {n m u q : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Sel" => Fin u ↪ Fin n
local notation "Rows" => Fin u → ZMod q
local notation "Tickets" => Bits u
local notation "IID" => ProbComp.sampleIID m
variable [NeZero q]

/-- Putting any subset of the selected words into the mask does not
alter the mean after correcting the reported sum. -/
theorem run_table (χ : ProbComp Q) (s : K) (j : Pos) (e : Sel)
    (hs : ∀ i, s (e i) = true) (F : Test) (x : Tickets) (T : Rows) (z : Q) :
    (𝔼 A, expectation (IID χ) fun v ↦
      table s e j F A v T (binarySubsetSum T x + z) x) = run χ s (bump j z) F := by
  simp only [table_eq s e hs,run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (Equiv.addRight (column e j T x)) _ _ fun _ ↦ rfl

theorem base_eq (χ : ProbComp Q) (s : K) (j : Pos) (e : Sel)
    (hs : ∀ i, s (e i) = true) (F : Test) :
    base χ s j e F = 𝔼 z, run χ s (bump j z) F := by
  simp only [base,independentMean,exchange]
  rw [Finset.expect_comm]
  refine same_mean fun x ↦ ?_
  rw [Finset.expect_comm]
  refine same_mean fun T ↦ ?_
  rw [Finset.expect_comm]
  apply Fintype.expect_equiv (Equiv.addLeft (binarySubsetSum T x)).symm
  intro z
  simpa [sub_eq_add_neg,add_comm] using run_table χ s j e hs F x T (z - binarySubsetSum T x)

noncomputable def raw (s : K) (j : Pos) (e : Sel) (F : Test) (A : Mask) (v : Body)
    (z : Q) (T : Rows) := table s e j F A v T z (fun _ ↦ true)

theorem shift_eq (χ : ProbComp Q) (s : K) (j : Pos) (e : Sel)
    (hs : ∀ i, s (e i) = true) (F : Test) (z : Q) (T : Rows) :
    (𝔼 A, expectation (IID χ) fun v ↦ raw s j e F A v ((∑ i, T i)+z) T) =
      run χ s (bump j z) F := by
  simpa only [raw,binarySubsetSum,ite_true] using
    run_table χ s j e hs F (fun _ ↦ true) T z

end

/-! ## Character estimates under the original mask and noise averages -/

section

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open BoundedMoment
open Extrapolate (score)
open NativeBias (uniform_average iid_average independentMean)
open LeftoverHash (binarySubsetSum)
open NativePublic (run bump)
open NativeParity (accept)
open HelperEntropy (exchange)
open NativeWord (bottom base perturbed table table_eq column same_mean Accurate)

variable {n m u q b a : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Sel" => Fin u ↪ Fin n
local notation "Rows" => Fin u → ZMod q
local notation "IID" => ProbComp.sampleIID m
variable [NeZero q]

theorem averaged (χ : ProbComp Q) (s : K) (j : Pos) (e : Sel)
    (hs : ∀ i, s (e i) = true) (F : Test) (D : Q → Q) :
    (𝔼 A, expectation (IID χ) fun v ↦ 𝔼 T : Rows, 𝔼 a, 𝔼 b,
      raw s j e F A v ((∑ i, T i) + (D a - D b)) T) =
      𝔼 a, 𝔼 b, run χ s (bump j (D a - D b)) F := by
  simp only [exchange]
  rw [Finset.expect_comm]
  refine same_mean fun T ↦ ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ ↦ shift_eq χ s j e hs F _ T

theorem uniform (χ : ProbComp Q) (s : K) (j : Pos) (e : Sel)
    (hs : ∀ i, s (e i) = true) (F : Test) :
    (𝔼 A, expectation (IID χ) fun v ↦ 𝔼 T, 𝔼 z, raw s j e F A v z T) =
      base χ s j e F := by
  rw [base_eq χ s j e hs]
  simp only [exchange]
  rw [Finset.expect_comm]
  refine same_mean fun T ↦ ?_
  rw [Finset.expect_comm]
  apply Fintype.expect_equiv (Equiv.addLeft (∑ i, T i)).symm
  intro z
  simpa [sub_eq_add_neg,add_comm] using shift_eq χ s j e hs F (z - ∑ i, T i) T

theorem transfer (χ : ProbComp Q) (s : K) (j : Pos) (e : Sel)
    (hs : ∀ i, s (e i) = true) (F : Test) (D : Q → Q) {δ : ℝ}
    (hd : ∀ A v, |gap D (raw s j e F A v)| ≤ δ) :
    |(𝔼 a, 𝔼 b, run χ s (bump j (D a - D b)) F) - base χ s j e F| ≤ δ := by
  rw [← averaged χ s j e hs F,← uniform χ s j e hs F]
  refine uniform_average _ _ fun A ↦ iid_average _ _ _ fun v _ ↦ ?_
  rw [← Finset.expect_sub_distrib]
  exact hd A v

end

end FormalProof4FHE.LWE.GSWOneCircular.WordDither
