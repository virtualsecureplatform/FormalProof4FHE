import FormalProof4FHE.LWE.GSWOneCircularPhaseBudgetEstimate

/-! # An exact four-phase test for all positive digit levels -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FourProbe
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open DigitSlice (layer avg)
open RowColumn (change)
open PairBalance (test)
open FreshEntropy (before)
open OuterLWE (value)
open PhaseClipping (part)
open scoped ComplexConjugate
open StoredParity.Circuit.Correction

/-! ## Extracting a response layer with a quarter turn -/

section
variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "R" => ZMod (modulus k)
local notation "Rot" => Fin (dimension k) → Fin 4

noncomputable def pair (j : ℕ) (F : R → ℝ) (z : R) : ℂ :=
  ⟨layer k (j+1) F z,- layer k (j+1) F (z+2^j)⟩

theorem quarter (j : ℕ) (F : R → ℝ) (z : R) :
    Complex.I * pair k j F (z-2^j) = pair k j F z := by
  have h := DigitSlice.anti k (j+1) F (z-2^j)
  rw [show z-2^j+2^(j+1) = z+2^j by ring] at h
  apply Complex.ext <;> simp [pair]
  linarith

theorem times (j : ℕ) (F : R → ℝ) (z : R) (a : ℕ) :
    Complex.I^a * pair k j F (z - 2^j*a) = pair k j F z := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.cast_succ,mul_add,mul_one,← sub_sub,pow_succ,mul_assoc,quarter,ih]

noncomputable def height (s : Ks) (x : Rot) : ℕ := ∑ i, if s i then (x i).val else 0

noncomputable def wave (s : Ks) (x : Rot) := Complex.I ^ height k s x

theorem product (s : Ks) (x : Rot) :
    wave k s x = ∏ i, (if s i then PhaseClipping.phase (x i) else 1) := by
  unfold wave height
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases s i <;> simp [PhaseClipping.phase]

theorem norm_wave (s : Ks) (x : Rot) : ‖wave k s x‖ = 1 := by simp [wave]

theorem bounded (l : Bool) (s : Ks) (x : Rot) : |part l (wave k s x)| ≤ 1 :=
  (PhaseClipping.component _ _).trans (norm_wave k s x).le

theorem rotate (j : ℕ) (F : R → ℝ) (s : Ks) (x : Rot) :
    let b := (0:R)-2^j*(height k s x:R)
    part true (wave k s x) * layer k (j+1) F b +
      part false (wave k s x) * layer k (j+1) F (b + 2^j) = layer k (j+1) F 0 := by
  dsimp only
  have he := congrArg Complex.re (times k j F 0 (height k s x))
  simpa [wave,part,pair,Complex.mul_re] using he

end

/-! ## The exact column identity for noninitial layers -/

section
variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "R" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "Rot" => Fin (dimension k) → Fin 4
local notation "V" => Fin (dimension k) → ZMod (modulus k)

variable (χ : ProbComp (ZMod (modulus k)))

noncomputable def add (c : Col) (j : ℕ) (x : Rot) (y : R) : Obs :=
  (DigitSlice.maskAt k c ((2:R)^j • (fun i ↦ ((x i).val:R))),Pi.single c y)

noncomputable def view (D : offer) (c : Col) (j : ℕ) (s : Ks) (z : Obs)
    (x : Rot) (y : R) := value k χ D s (z + add k c j x y)

theorem picked (s : Ks) (x : Rot) :
    (binaryEmbed s ⬝ᵥ (fun i ↦ ((x i).val:R))) = (height k s x:R) := by
  rw [height,dotProduct,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hs : s i <;> simp [binaryEmbed,hs]

theorem move (D : offer) (c : Col) (j : ℕ) (s : Ks) (z : Obs) (x : Rot) (y : R) :
    view k χ D c j s z x y =
      ProjectedBatch.rate k χ D c s z (y - 2^j*(height k s x:R)) := by
  let a : V := (2:R)^j • (fun i ↦ ((x i).val:R))
  let B := DigitSlice.maskAt k c a
  have hh : Pi.single c y - binaryEmbed s ᵥ* B =
      Pi.single c (y - 2^j*(height k s x:R)) := by
    have he := DigitSlice.addAt_offset k s c a y
    rw [show binaryEmbed s ⬝ᵥ a = 2^j*(height k s x:R) by
      rw [show a = (2:R)^j • (fun i ↦ ((x i).val:R)) from rfl,dotProduct_smul,
        picked,smul_eq_mul]] at he
    exact he
  rw [view,ProjectedBatch.rate,OuterLWE.eval,OuterLWE.eval]
  refine Fintype.expect_equiv (Equiv.addRight B) _ _ fun A ↦ ?_
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  apply congrArg (test k D)
  change (A,binaryEmbed s ᵥ* A + e) + (z + (B,Pi.single c y)) =
    (A+B,binaryEmbed s ᵥ* (A+B) + e) + (z + (0,_))
  rw [← hh,vecMul_add]
  apply Prod.ext
  · simp only [Prod.fst_add,add_zero]
    abel
  simp only [Prod.snd_add]
  abel

noncomputable def read (s : Ks) (l : Bool) (f : Rot → ℝ) :=
  𝔼 x, part l (wave k s x) * f x

theorem exact_slice (D : offer) (c : Col) (j : ℕ) (s : Ks) (z : Obs) :
    layer k (j+1) (ProjectedBatch.rate k χ D c s z) 0 =
      read k s true (fun x ↦ layer k (j+1) (view k χ D c j s z x) 0) +
      read k s false (fun x ↦ layer k (j+1) (view k χ D c j s z x) (2^j)) := by
  unfold read
  rw [← Finset.expect_add_distrib]
  symm
  refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
  intro x _
  have hh (y : R) : layer k (j+1) (view k χ D c j s z x) y =
      layer k (j+1) (ProjectedBatch.rate k χ D c s z) (y-2^j*(height k s x:R)) := by
    simp only [layer,avg,move,sub_add_eq_add_sub]
  simp only [hh]
  have he := rotate k j (ProjectedBatch.rate k χ D c s z) s x
  simpa only [sub_add_eq_add_sub,zero_add] using he

end

/-! ## Averaging over selections before taking absolute values -/

section
variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "R" => ZMod (modulus k)
local notation "Rot" => Fin (dimension k) → Fin 4

variable (χ : ProbComp (ZMod (modulus k)))

theorem mean (s : Ks) (l : Bool) (j : ℕ) (F : Rot → R → ℝ) (z : R) :
    read k s l (fun x ↦ avg k j (F x) z) =
      𝔼 t : R, read k s l (fun x ↦ F x (z + 2^j*t)) := by
  simp only [read, avg,Finset.mul_expect]
  rw [Finset.expect_comm]

theorem difference (s : Ks) (l : Bool) (f g : Rot → ℝ) :
    read k s l (fun x ↦ f x - g x) = read k s l f - read k s l g := by
  simp only [read,mul_sub,Finset.expect_sub_distrib]

theorem continuity (s : Ks) (l : Bool) (f g : Rot → ℝ) {δ : ℝ}
    (h : ∀ x, |f x - g x| ≤ δ) :
    |read k s l f - read k s l g| ≤ δ := by
  rw [← difference,read]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (bounded k l s x)).trans (h x)

variable {S : Type} [Fintype S] (key : S → Bits (dimension k))
    (F : S → ViewObserver k) (c : Fin (count k)) (j : ℕ)
    (Z : S → HelperEntropy.Observation k) {δ : ℝ}

def Probes (δ : ℝ) :=
  ∀ l (y : R), |𝔼 u, read k (key u) l (fun x ↦ view k χ (F u) c j (key u) (Z u) x y)| ≤ δ

theorem sampled (h : Probes k χ key F c j Z δ) (l : Bool) (z : R) (a : ℕ) :
    |𝔼 u, read k (key u) l (fun x ↦ avg k a (view k χ (F u) c j (key u) (Z u) x) z)| ≤ δ := by
  simp_rw [mean]
  rw [Finset.expect_comm]
  exact (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun t _ ↦ h l (z + 2^a*t))

theorem weighted (h : Probes k χ key F c j Z δ) (l : Bool) (z : R) :
    |𝔼 u, read k (key u) l
      (fun x ↦ layer k (j+1) (view k χ (F u) c j (key u) (Z u) x) z)| ≤ δ+δ := by
  simp only [layer,difference,Finset.expect_sub_distrib]
  exact (abs_sub _ _).trans (add_le_add (sampled k χ key F c j Z h l z _)
    (sampled k χ key F c j Z h l z _))

theorem digit (h : Probes k χ key F c j Z δ) :
    |𝔼 u, layer k (j+1) (ProjectedBatch.rate k χ (F u) c (key u) (Z u)) 0| ≤
      (δ+δ)+(δ+δ) := by
  simp only [exact_slice,Finset.expect_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (weighted k χ key F c j Z h true _)
    (weighted k χ key F c j Z h false _))

end

end FormalProof4FHE.LWE.GSWOneCircular.FourProbe
