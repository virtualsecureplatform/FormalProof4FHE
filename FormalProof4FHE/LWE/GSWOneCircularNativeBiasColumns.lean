import FormalProof4FHE.LWE.GSWOneCircularNativeBiasDither

/-! # Binary LWE hybrids over columns sharing one public matrix -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBias
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

open BoundedMoment FiniteProduct
open Amplify (swapE pure_flag)
open PartialSearch (event)
variable {m n d r u v q : ℕ} [NeZero v]
local notation "V" => ZMod v
local notation "Public" => Matrix (Fin d) (Fin r) V
local notation "Seeds" => Fin m → Bits d × (Fin r → V) × (Fin r → V)
local notation "Raw" => BatchTranscript V d r
local notation "Cols" => Fin m → Fin r → V

theorem refresh {X : Type} [Fintype X] (P : ProbComp X)
    (j : Fin m) (F : (Fin m → X) → ℝ) :
    expectation (ProbComp.sampleIID m P) F =
      expectation (ProbComp.sampleIID m P) fun x ↦
        expectation P fun b ↦ F (Function.update x j b) := by
  let U := fun (b : X) (i : Fin m) (a : X) ↦ if i = j then b else a
  have h (b : X) : evalDist ((fun x i ↦ U b i (x i)) <$> ProbComp.sampleIID m P) =
      evalDist (Fin.mOfFn m (fun i ↦ if i = j then pure b else P)) := by
    rw [ProbComp.sampleIID,map_fin_mOfFn]
    apply evalDist_fin_mOfFn_congr
    intro i
    by_cases he : i = j
    · simp only [U,he,ite_true,OracleComp.evalDist_map_const,evalDist_pure]
    · simp only [U,ite_eq_right he,id_map']
  have he := expectation_congr_evalDist (evalDist_pull_coordinate m (fun _ ↦ P) j) F
  rw [Span.bind_E] at he
  rw [swapE]
  refine he.symm.trans ?_
  congr 1
  funext b
  rw [← expectation_congr_evalDist (h b),map_eq_bind_pure_comp,Span.bind_E]
  simp only [Function.comp_apply,expectation_pure]
  congr 1
  funext x
  congr 1
  funext i
  by_cases hh : i = j <;> simp [U,hh]

def coins (d r : ℕ) (η : ProbComp V) : ProbComp (Bits d × (Fin r → V) × (Fin r → V)) := do
  let h ← $ᵗ Bits d
  let e ← ProbComp.sampleIID r η
  let z ← $ᵗ (Fin r → V)
  return (h,e,z)

theorem filler (η : ProbComp V) (F : (Cols) → ℝ) :
    (expectation (ProbComp.sampleIID m (coins d r η)) fun x ↦ F (fun j ↦ (x j).2.2)) =
      𝔼 y, F y := by
  let g := fun (_ : Fin m) (s : Bits d × (Fin r → V) × (Fin r → V)) ↦ s.2.2
  have h : evalDist ((fun x j ↦ g j (x j)) <$> ProbComp.sampleIID m (coins d r η)) =
      evalDist ($ᵗ (Fin m → Fin r → V)) := by
    rw [ProbComp.sampleIID,map_fin_mOfFn,← evalDist_sampleIID_uniform]
    apply evalDist_fin_mOfFn_congr
    intro i
    simp [coins,g,monad_norm]
  simpa only [map_eq_bind_pure_comp,Function.comp_def,Span.bind_E,expectation_pure,g,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card] using
      expectation_congr_evalDist h F

def row (A : Public) (a : Bits d × (Fin r → V) × (Fin r → V)) :=
  binaryEmbed a.1 ᵥ* A + a.2.1

theorem challenge (η : ProbComp V) (F : Raw → Bool) :
    |(𝔼 A, expectation (coins d r η) fun a ↦ flag (F (A,row A a) = true)) -
       𝔼 A, expectation (coins d r η) fun a ↦ flag (F (A,a.2.2) = true)| =
    LearningWithErrors.realAdvantage (binary d r η) (fun x ↦ pure (F x)) := by
  rw [advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage]
  simp only [LearningWithErrors.realExperiment,LearningWithErrors.randomExperiment,
    LearningWithErrors.distr,LearningWithErrors.uniformDistr,binary,embeddedBatchProblem,coins,
    bind_assoc,event,pure_flag,Span.bind_E,expectation_pure,expectation_const,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,row]

/-! ## A hybrid over binary secret columns with one common public matrix -/

def replace (j : Fin m) (x : Seeds) (Y : Raw) : Cols := fun l ↦
  if l = j then Y.2 else if l.val < j.val then row Y.1 (x l) else (x l).2.2

def columns (i : ℕ) (x : Seeds) (A : Public) : Cols := fun j ↦
  if j.val < i then row A (x j) else (x j).2.2

omit [NeZero v] in
theorem replace_real (j : Fin m) (x : Seeds) (A : Public) (a) :
    columns (j.val + 1) (Function.update x j a) A = replace j x (A,row A a) := by
  funext l
  by_cases h : l = j
  · simp [columns,replace,h]
  have ht : l.val ≠ j.val := fun he ↦ h (Fin.ext he)
  simp [columns,replace,h,show l.val < j.val + 1 ↔ l.val < j.val by omega]

omit [NeZero v] in
theorem replace_random (j : Fin m) (x : Seeds) (A : Public) (a) :
    columns j.val (Function.update x j a) A = replace j x (A,a.2.2) := by
  funext l
  by_cases h : l = j <;> simp [columns,replace,h]

noncomputable def columnScore (d r : ℕ) (η : ProbComp V) (F : (Fin m → Fin r → V) → Bool) (i : ℕ) :=
  expectation (ProbComp.sampleIID m (coins d r η)) fun x ↦
    𝔼 A, flag (F (columns i x A) = true)

theorem step_bound (η : ProbComp V) (F : (Cols) → Bool) (j : Fin m) {δ : ℝ}
    (hd : ∀ x : Seeds, LearningWithErrors.realAdvantage (binary d r η)
      (fun Y ↦ pure (F (replace j x Y))) ≤ δ) :
    |columnScore d r η F (j.val+1) - columnScore d r η F j.val| ≤ δ := by
  unfold columnScore
  rw [refresh _ j, refresh _ j (fun x ↦ 𝔼 A, flag (F (columns j.val x A) = true))]
  refine (abs_average _ _ _).trans ((Span.mono_E _ (g := fun _ ↦ δ) ?_).trans_eq
    (expectation_const _ _))
  intro x
  rw [exchange,exchange]
  simp only [replace_real,replace_random]
  exact (challenge η (fun Y ↦ F (replace j x Y))).le.trans (hd x)

theorem transposed (η : ProbComp V) (F : (Cols) → Bool) {δ : ℝ}
    (hd : ∀ (j : Fin m) (x : Seeds), LearningWithErrors.realAdvantage (binary d r η)
      (fun Y ↦ pure (F (replace j x Y))) ≤ δ) :
    |(𝔼 y, flag (F y = true)) - expectation (ProbComp.sampleIID m (coins d r η))
      (fun x ↦ 𝔼 A, flag (F (fun j ↦ row A (x j)) = true))| ≤ m * δ := by
  let f := columnScore d r η F
  have h (i : ℕ) (hi : i ≤ m) : |f 0 - f i| ≤ i * δ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      refine (abs_sub_le (f 0) (f i) _).trans (add_le_add (ih (by omega)) ?_)
      rw [abs_sub_comm]
      exact step_bound η F ⟨i,hi⟩ (hd ⟨i,hi⟩)
  have h0 (x : Seeds) (A : Public) : columns 0 x A = (fun j ↦ (x j).2.2) := by
    funext j; simp [columns]
  have hm (x : Seeds) (A : Public) : columns m x A = (fun j ↦ row A (x j)) := by
    funext j; simp [columns]
  have he := h m le_rfl
  simp only [f,columnScore,h0,hm,Finset.expect_const Finset.univ_nonempty] at he
  rw [filler (d := d) η (fun y ↦ flag (F y = true))] at he
  exact he

/-! ## Restricting columns to the required number of samples -/

section

local notation "Tmat" => Fin n → Fin d → V
local notation "Wmat" => Matrix (Fin n) (Fin m) V
variable (ι : Fin n ↪ Fin r)

def window (Y : Cols) : Wmat :=
  Matrix.of fun i j ↦ Y j (ι i)

theorem window_law (F : Wmat → ℝ) :
    (𝔼 Y, F (window ι Y)) = 𝔼 A, F A := by
  have he (B : Wmat) : (𝔼 Y, F (window ι Y + B)) = 𝔼 Y, F (window ι Y) := by
    let U : Cols := fun j ↦ Function.extend ι (fun i ↦ B i j) (fun _ ↦ 0)
    apply Fintype.expect_equiv (Equiv.addRight U)
    intro Y
    congr 1
    ext i j
    simp [window,U,ι.injective.extend_apply]
  calc
    _ = 𝔼 B : Wmat, 𝔼 Y, F (window ι Y + B) := by
      simp [he]
    _ = _ := by
      rw [Finset.expect_comm]
      have hu (Y : Cols) : (𝔼 B, F (window ι Y + B)) = 𝔼 B, F B :=
        Fintype.expect_equiv (Equiv.addLeft _) _ _ fun _ ↦ rfl
      simp [hu]

def table (A : Public) : Tmat := fun i j ↦ A j (ι i)

theorem table_law (F : (Tmat) → ℝ) :
    (𝔼 A : Public, F (table ι A)) = 𝔼 T, F T := by
  have hw := window_law ι (fun A : Matrix (Fin n) (Fin d) V ↦ F (Matrix.of.symm A))
  exact (Fintype.expect_equiv Matrix.of.symm _ _ (fun _ ↦ rfl)).trans
    (hw.trans (Fintype.expect_equiv Matrix.of.symm _ _ (fun _ ↦ rfl)))

def choices (x : Seeds) : Recycle.Coins d m := fun j ↦ (x j).1
def errors (x : Seeds) : Wmat := window ι (fun j ↦ (x j).2.1)
def shortMask (x : Seeds) (T : Tmat) : Wmat :=
  Recycle.rows (Recycle.mix (Recycle.rows.symm (Matrix.of T)) (choices x)) + errors ι x

omit [NeZero v] in
theorem window_eq (x : Seeds) (A : Public) :
    window ι (fun j ↦ row A (x j)) = shortMask ι x (table ι A) := by
  ext i j
  change (binaryEmbed (x j).1 ᵥ* A) (ι i) + (x j).2.1 (ι i) =
    ((∑ l, if (x j).1 l then (fun i ↦ A l (ι i)) else 0) i) + (x j).2.1 (ι i)
  simp only [vecMul,dotProduct,Finset.sum_apply,ite_apply,Pi.zero_apply,binaryEmbed]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by cases (x j).1 l <;> simp

theorem mask_bound (η : ProbComp V) (F : Wmat → Bool) {δ : ℝ}
    (hd : ∀ (j : Fin m) (x : Seeds), LearningWithErrors.realAdvantage (binary d r η)
      (fun Y ↦ pure (F (window ι (replace j x Y)))) ≤ δ) :
    |(𝔼 A, flag (F A = true)) - expectation (ProbComp.sampleIID m (coins d r η))
      (fun x ↦ 𝔼 T, flag (F (shortMask ι x T) = true))| ≤ m * δ := by
  have h := transposed η (fun Y ↦ F (window ι Y)) hd
  have ht (x : Seeds) := table_law ι (fun T ↦ flag (F (shortMask ι x T) = true))
  simp only [window_eq,ht,
    window_law ι (fun A ↦ flag (F A = true))] at h
  exact h

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeBias
