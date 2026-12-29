import FormalProof4FHE.LWE.GSWOneCircularProjectedBatchBit

/-! # Security under fixed and labeled translations of the joint batch -/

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

/-! ## Averaging the responses of an arbitrary fresh batch -/

section

variable (k : ℕ)
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "RingK" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
variable (χ : ProbComp (ZMod (modulus k)))

theorem averaged (D : offer) (s : Ks) (z : Obs) :
    (𝔼 v : Y, value k χ D s (z + (0,v))) = score idealView D := by
  simp_rw [OuterLWE.eval]
  rw [FreshEntropy.uniform,Finset.expect_comm]
  refine Fintype.expect_equiv (Equiv.addRight z.1) _ _ fun A ↦ ?_
  have h (F : Y → Y → ℝ) : (expectation (ProbComp.sampleIID M χ) (fun e ↦ 𝔼 w, F e w)) =
      𝔼 w, expectation (ProbComp.sampleIID M χ) (fun e ↦ F e w) := by
    simp only [expectation,Finset.expect_sum_comm,← Finset.mul_expect]
  rw [← h]
  conv_rhs =>
    rw [← expectation_const (ProbComp.sampleIID M χ) (𝔼 y, test k D (_,y))]
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  refine Fintype.expect_equiv (Equiv.addLeft (binaryEmbed s ᵥ* A + e + z.2)) _ _ fun v ↦ ?_
  simp only [Equiv.coe_addLeft,Equiv.coe_addRight]
  apply congrArg (test k D)
  apply Prod.ext <;> simp [add_assoc]

noncomputable def atStep (D : offer) (z : Obs) (s : Ks) (a : ℕ) :=
  𝔼 v : Y, value k χ D s (z + (0,before k a v))

theorem begin_eq (D : offer) (z : Obs) (s : Ks) :
    atStep k χ D z s 0 = value k χ D s z := by
  have he (v : Y) : before k 0 v = 0 := by funext c; simp [before]
  simp only [atStep,he,show (0,0) = (0:Obs) from rfl,add_zero,Finset.expect_const Finset.univ_nonempty]

theorem end_eq (D : offer) (z : Obs) (s : Ks) :
    atStep k χ D z s M = score idealView D := by
  have he (v : Y) : before k M v = v := by funext c; simp [before]
  simp only [atStep,he,averaged]

theorem next (D : offer) (z : Obs) (s : Ks) (c : Col) :
    atStep k χ D z s (c.val+1) =
      𝔼 v, avg k 0 (rate k χ D c s (z + (0,before k c.val v))) 0 := by
  have ht (u : RingK) : atStep k χ D z s (c.val+1) =
      𝔼 v, rate k χ D c s (z + (0,before k c.val v)) (v c + u) := by
    symm
    refine Fintype.expect_equiv (Equiv.addRight (Pi.single c u : Y)) _ _ fun v ↦ ?_
    simp only [rate,Equiv.coe_addRight,FreshEntropy.insert,add_assoc,Prod.mk_add_mk,add_zero]
  rw [← Finset.expect_const (s := (Finset.univ : Finset RingK)) Finset.univ_nonempty
    (atStep k χ D z s (c.val+1))]
  refine (Finset.expect_congr rfl fun u _ ↦ ht u).trans ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun v _ ↦ ?_
  simp only [avg,pow_zero,one_mul,zero_add]
  exact Fintype.expect_equiv (Equiv.addLeft (v c)) _ _ fun _ ↦ rfl

end

/-! ## Conditional security of the full batch with an arbitrary fixed translation -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "RingK" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
variable (χ : ProbComp (ZMod (modulus k)))

variable {S J : Type} [Fintype S] [Nonempty S] (key : S → Bits (dimension k)) (tag : S → J)
variable {d : ℕ} {β : ℝ} (h : Energy k key tag d β) (D : ViewObserver k)
  {ε : ℝ} (hc : Close k χ D d ε)
include h hc

theorem digit (c : Col) (j : ℕ) (z : J → Obs) :
    (𝔼 x, |layer k j (rate k χ D c (key x) (z (tag x))) 0|) ≤
      (ε+β) + (ε+β) := by
  let G := fun (u : ℕ) (x : S) ↦
    probe (key x) (fun a ↦ avg k u (branch k χ D c j (key x) (z (tag x)) a) 0)
  have hb (u : ℕ) : (𝔼 x, |G u x|) ≤ ε+β := by
    simp only [G,RowColumn.probe_avg]
    exact average (fun x (b : RingK) ↦ probe (key x)
      (fun a ↦ branch k χ D c j (key x) (z (tag x)) a (2^u*b)))
      (fun b ↦ coefficient k χ key tag h D c j z (2^u*b) hc)
  have he (x : S) : layer k j (rate k χ D c (key x) (z (tag x))) 0 =
      G (j+1) x - G j x := by
    rw [← exact_slice]
    exact NativeDiagonal.probe_linear (key x) _ _
  simp_rw [he]
  exact triangle _ _ (hb _) (hb _)

theorem column (z : J → Obs) (c : Col) :
    (𝔼 x, |atStep k χ D (z (tag x)) (key x) c.val -
      atStep k χ D (z (tag x)) (key x) (c.val+1)|) ≤
      W * ((ε+β) + (ε+β)) := by
  let Z (v : Y) (a : J) := z a + (0,before k c.val v)
  let F (v : Y) (x : S) := rate k χ D c (key x) (Z v (tag x))
  have he (x : S) : atStep k χ D (z (tag x)) (key x) c.val -
      atStep k χ D (z (tag x)) (key x) (c.val+1) =
        𝔼 v, ∑ j ∈ Finset.Ico 0 W, layer k j (F v x) 0 := by
    rw [next]
    simp_rw [← DigitSlice.telescope k (F _ x) 0 (Nat.zero_le W)]
    rw [Finset.expect_sub_distrib]
    simp only [F,Z,atStep,rate,Pi.single_zero,show (0,0) = (0:Obs) from rfl,add_zero]
  simp_rw [he]
  refine average (fun x v ↦ ∑ j ∈ Finset.Ico 0 W, layer k j (F v x) 0) ?_
  intro v
  have ht := total (Finset.Ico 0 W) (fun x j ↦ layer k j (F v x) 0)
    (fun j _ ↦ digit k χ key tag h D hc c j (Z v))
  rw [Nat.card_Ico,Nat.sub_zero] at ht
  exact ht

theorem translated_bound (z : J → Obs) :
    (𝔼 x, |value k χ D (key x) (z (tag x)) - score idealView D|) ≤
      FreshEntropy.loss k * (ε+β) := by
  let a := (W:ℝ) * ((ε+β) + (ε+β))
  let f (x : S) := atStep k χ D (z (tag x)) (key x)
  have ht : ∀ j ≤ count k, (𝔼 x, |f x 0 - f x j|) ≤ (j:ℝ) * a := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      refine le_trans ?_ (add_le_add (ih (Nat.le_of_succ_le hj))
        (column k χ key tag h D hc z ⟨j,hj⟩))
      rw [← Finset.expect_add_distrib]
      exact Finset.expect_le_expect fun x _ ↦ abs_sub_le _ (f x j) _
  have hs := ht _ le_rfl
  simp only [f,begin_eq,end_eq] at hs
  refine hs.trans (le_of_eq ?_)
  unfold a FreshEntropy.loss
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.ProjectedBatch
