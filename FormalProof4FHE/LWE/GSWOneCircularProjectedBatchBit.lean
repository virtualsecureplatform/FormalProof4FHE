import FormalProof4FHE.LWE.GSWOneCircularOuterLWEProjection

/-! # Projected energy at one bit for any fresh error distribution -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProjectedBatch
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open NativeDiagonal (probe)
open DigitSlice (layer avg addAt)
open RowColumn (panel change)
open PairBalance (test)
open FreshEntropy (before)
open NativeMeasure (countAt)
open LocalReserve (average total triangle convex)
open OuterLWE (value predicted Close)
open ProjectionTest (Energy)

/-! ## A bit of one translated response with arbitrary fresh noise -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "RingK" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "Obs" => HelperEntropy.Observation k
local notation "V" => Fin (dimension k) → ZMod (modulus k)
variable (χ : ProbComp (ZMod (modulus k)))

noncomputable def rate (D : offer) (c : Col) (s : Ks) (z : Obs) (y : RingK) :=
  value k χ D s (z + (0,Pi.single c y))

noncomputable def branch (D : offer) (c : Col) (j : ℕ) (s : Ks) (z : Obs)
    (x : Ks) (y : RingK) :=
  value k χ D s (z + change k c j x y)

theorem move (D : offer) (c : Col) (j : ℕ) (s : Ks) (z : Obs) (x : Ks) (y : RingK) :
    branch k χ D c j s z x y = rate k χ D c s z (y - 2^j*(countAt x s:RingK)) := by
  let a : V := (2:RingK)^j • (binaryEmbed x : V)
  let B := DigitSlice.maskAt k c a
  have hh : Pi.single c y - binaryEmbed s ᵥ* B =
      Pi.single c (y - 2^j*(countAt x s:RingK)) := by
    have he := DigitSlice.addAt_offset k s c a y
    rw [show binaryEmbed s ⬝ᵥ a = 2^j*(countAt x s:RingK) by
      rw [show a = (2:RingK)^j • (binaryEmbed x : V) from rfl,dotProduct_smul,
        DigitSlice.picked,smul_eq_mul]] at he
    exact he
  rw [branch,rate,OuterLWE.eval,OuterLWE.eval]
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

theorem exact_slice (D : offer) (c : Col) (j : ℕ) (s : Ks) (z : Obs) :
    probe s (fun x ↦ layer k j (branch k χ D c j s z x) 0) =
      layer k j (rate k χ D c s z) 0 := by
  unfold NativeDiagonal.probe
  refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
  intro x _
  have hh : layer k j (branch k χ D c j s z x) 0 =
      layer k j (rate k χ D c s z) (0-2^j*(countAt x s:RingK)) := by
    simp only [layer,avg,move,zero_add,sub_add_eq_add_sub]
  dsimp only
  rw [hh,DigitSlice.anti_nat,DigitSlice.wave,← mul_assoc,← sq,← pow_mul,
    Nat.mul_comm (countAt x s) 2,pow_mul]
  norm_num

end

/-! ## The projected energy bound for each response bit -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "RingK" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Batch" => Bits (dimension k) → HelperEntropy.Observation k
variable (χ : ProbComp (ZMod (modulus k)))

theorem model (μ : ProbComp (Batch)) (D : offer) (c : Col) (j : ℕ) (s : Ks) (Z : Ks → Obs) (y : RingK) :
    probe s (fun x ↦ predicted k μ D s (Z s + change k c j x y)) =
      expectation μ (fun f ↦ probe s (panel k D c j Z (f s + (0,Pi.single c y)) s)) := by
  have ht (X : Obs) (x : Ks) :
      X + (Z s + change k c j x y) =
        X + (0,Pi.single c y) + Z s + change k c j x 0 := by
    simp only [change,addAt,Pi.single_zero]
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> abel
  simp only [NativeDiagonal.probe,OuterLWE.predicted,panel,ht]
  simp only [expectation,Finset.mul_sum,Finset.expect_sum_comm,Finset.mul_expect]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  exact Finset.expect_congr rfl fun x _ ↦ mul_left_comm _ _ _

variable {S J : Type} [Fintype S] [Nonempty S] (key : S → Bits (dimension k)) (tag : S → J)

theorem coefficient {d : ℕ} {β : ℝ} (h : Energy k key tag d β) (D : offer)
    (c : Col) (j : ℕ) (z : J → Obs) (y : RingK)
    {ε : ℝ} (hc : Close k χ D d ε) :
    (𝔼 x, |probe (key x)
      (fun a ↦ branch k χ D c j (key x) (z (tag x)) a y)|) ≤ ε + β := by
  obtain ⟨μ,hm,ha⟩ := hc
  let g := fun (a : J) (s : Ks) (X : Obs) ↦
    probe s (panel k D c j (fun _ ↦ z a) (X + (0,Pi.single c y)) s)
  have hb : (𝔼 x, |expectation μ (fun X ↦ g (tag x) (key x) (X (key x)))|) ≤ β := by
    refine convex μ (fun X x ↦ g (tag x) (key x) (X (key x))) ?_
    intro X hX
    obtain ⟨C,b,hv⟩ := hm X hX
    simp only [hv]
    refine h C (fun a t s ↦ g a s (b t)) ?_
    intro a t
    have ht := FreshEntropy.unit k D c j (z a) (b t + (0,Pi.single c y))
    dsimp [g,RowColumn.panel]
    exact ht
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [← Finset.expect_const (ι := S) Finset.univ_nonempty ε,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  unfold g
  rw [← model k μ D c j (key x) (fun _ ↦ z (tag x)) y]
  exact RowColumn.continuity k (key x) _ _ fun _ ↦ ha (key x) _

end

end FormalProof4FHE.LWE.GSWOneCircular.ProjectedBatch
