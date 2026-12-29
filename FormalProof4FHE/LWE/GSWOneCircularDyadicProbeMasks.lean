import FormalProof4FHE.LWE.GSWOneCircularDyadicProbeDescent

/-! # Higher phase probes for one stored response -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DyadicProbe
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open DigitSlice (layer avg)
open PairBalance (test)
open FreshEntropy (before)
open OuterLWE (value)
open StoredParity.Circuit.Correction
open IntervalCover (noise)
open Extrapolate (score)

/-! ## Moving the mask of one stored column -/

section

variable (k r : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "R" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "Rot" => Fin (dimension k) → Fin (2^(r+1))
local notation "V" => Fin (dimension k) → ZMod (modulus k)

noncomputable def height (s : Ks) (x : Rot) : ℕ := ∑ i, if s i then (x i).val else 0

variable (ω : ℂ)

noncomputable def wave (s : Ks) (x : Rot) := ω ^ height k r s x

theorem product (s : Ks) (x : Rot) :
    wave k r ω s x = ∏ i, (if s i then phase r ω (x i) else 1) := by
  unfold wave height
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases s i <;> simp [phase]

theorem norm_wave (hw : Root r ω) (s : Ks) (x : Rot) : ‖wave k r ω s x‖ = 1 := by simp [wave,hw.unit]

variable (χ : ProbComp (ZMod (modulus k)))

noncomputable def add (c : Col) (j : ℕ) (x : Rot) (y : R) : Obs :=
  (DigitSlice.maskAt k c ((2:R)^j • (fun i ↦ ((x i).val:R))),Pi.single c y)

noncomputable def view (D : offer) (c : Col) (j : ℕ) (s : Ks) (z : Obs)
    (x : Rot) (y : R) := value k χ D s (z + add k r c j x y)

theorem picked (s : Ks) (x : Rot) :
    (binaryEmbed s ⬝ᵥ (fun i ↦ ((x i).val:R))) = (height k r s x:R) := by
  rw [height,dotProduct,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hs : s i <;> simp [binaryEmbed,hs]

theorem move (D : offer) (c : Col) (j : ℕ) (s : Ks) (z : Obs) (x : Rot) (y : R) :
    view k r χ D c j s z x y =
      ProjectedBatch.rate k χ D c s z (y - 2^j*(height k r s x:R)) := by
  let a : V := (2:R)^j • (fun i ↦ ((x i).val:R))
  let B := DigitSlice.maskAt k c a
  have hh : Pi.single c y - binaryEmbed s ᵥ* B =
      Pi.single c (y - 2^j*(height k r s x:R)) := by
    have he := DigitSlice.addAt_offset k s c a y
    rw [show binaryEmbed s ⬝ᵥ a = 2^j*(height k r s x:R) by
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

noncomputable def read (s : Ks) (f : Rot → ℝ) :=
  𝔼 x, wave k r ω s x * (f x:ℂ)

theorem continuity (hw : Root r ω) (s : Ks) (f g : Rot → ℝ) {δ : ℝ}
    (h : ∀ x, |f x - g x| ≤ δ) :
    ‖read k r ω s f - read k r ω s g‖ ≤ δ := by
  rw [read,read,← Finset.expect_sub_distrib]
  refine (PhasePacking.norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_)
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,norm_wave k r ω hw,one_mul,
    Complex.norm_real,Real.norm_eq_abs]
  exact h x

theorem difference (s : Ks) (f g : Rot → ℝ) :
    read k r ω s (fun x ↦ f x - g x) = read k r ω s f - read k r ω s g := by
  simp only [read,Complex.ofReal_sub,mul_sub,Finset.expect_sub_distrib]

theorem mean (s : Ks) (j : ℕ) (F : Rot → R → ℝ) (z : R) :
    read k r ω s (fun x ↦ avg k j (F x) z) =
      𝔼 t : R, read k r ω s (fun x ↦ F x (z + 2^j*t)) := by
  simp only [read,avg,Complex.ofReal_expect,Finset.mul_expect]
  rw [Finset.expect_comm]

end

/-! ## Recovering each sufficiently high digit -/

section

variable (k r : ℕ)
local notation "R" => ZMod (modulus k)
local notation "µ" => noise k

variable {S : Type} [Fintype S] (key : S → Bits (dimension k))
    (F : S → ViewObserver k) (c : Fin (count k)) (j : ℕ)
    (Z : S → HelperEntropy.Observation k) {δ : ℝ}

def Probes (δ : ℝ) :=
  ∀ ω, Root r ω → ∀ y : R,
    ‖𝔼 u, read k r ω (key u) (fun x ↦ view k r µ (F u) c j (key u) (Z u) x y)‖ ≤ δ

theorem sampled (h : Probes k r key F c j Z δ) {ω : ℂ} (hw : Root r ω)
    (z : R) (a : ℕ) :
    ‖𝔼 u, read k r ω (key u) (fun x ↦ avg k a (view k r µ (F u) c j (key u) (Z u) x) z)‖ ≤
    δ := by
  simp_rw [mean]
  rw [Finset.expect_comm]
  exact (PhasePacking.norm_average _).trans
    (Finset.expect_le Finset.univ_nonempty fun t _ ↦ h ω hw (z + 2^a*t))

theorem weighted (h : Probes k r key F c j Z δ) {ω : ℂ} (hw : Root r ω) (z : R) :
    ‖𝔼 u, read k r ω (key u)
      (fun x ↦ layer k (j+r) (view k r µ (F u) c j (key u) (Z u) x) z)‖ ≤ δ+δ := by
  simp only [layer,difference,Finset.expect_sub_distrib]
  exact (norm_sub_le _ _).trans (add_le_add (sampled k r key F c j Z h hw z _)
    (sampled k r key F c j Z h hw z _))

theorem digit (h : Probes k r key F c j Z δ) :
    |𝔼 u, layer k (j+r) (ProjectedBatch.rate k µ (F u) c (key u) (Z u)) 0| ≤
      2^r * (δ+δ) := by
  let G := fun u ↦ ProjectedBatch.rate k µ (F u) c (key u) (Z u)
  let P := fun u y ↦ (layer k (j+r) (G u) y : ℂ)
  let m := fun u ↦ height k r (key u)
  have ha (u : S) (y : R) : P u (y+2^j*2^r) = -P u y := by
    unfold P
    rw [← pow_add,DigitSlice.anti,Complex.ofReal_neg]
  have ht : Tested P m r (2^j:R) (δ+δ) := by
    intro ω hw y
    have he (u : S) (x) :
        (layer k (j+r) (view k r µ (F u) c j (key u) (Z u) x) y:ℂ) =
          P u (y-2^j*(m u x:R)) := by
      simp only [layer,avg,move,P,m,G,sub_add_eq_add_sub]
    have hp := weighted k r key F c j Z h hw y
    simp only [read,he] at hp
    exact hp
  have he := extract ha ht 0
  simp only [P,← Complex.ofReal_expect,Complex.norm_real,Real.norm_eq_abs] at he
  exact he

end

end FormalProof4FHE.LWE.GSWOneCircular.DyadicProbe
