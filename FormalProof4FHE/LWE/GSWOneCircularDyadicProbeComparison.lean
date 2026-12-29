import FormalProof4FHE.LWE.GSWOneCircularDyadicProbeMasks

/-! # The complete stored comparison for arbitrary dyadic precision -/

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

section

variable (k r : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Y" => Affine.Body k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "µ" => noise k
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))

theorem steps (F : ViewObserver k) (s : Bits (dimension k)) (z : Obs)
    (c : Col) (y : R) (a : ℕ) :
    let f := ProjectedBatch.rate k µ F c s z
    |f (y+a) - f y| ≤ a*toll := by
  intro f
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.cast_succ,Nat.cast_succ,← add_assoc,add_mul,one_mul,add_comm (_ * toll)]
    exact (abs_sub_le _ (f (y+a)) _).trans (add_le_add (FourProbe.bump k F s z c _) ih)

theorem low (F : ViewObserver k) (s : Bits (dimension k)) (z : Obs) (c : Col)
    {j : ℕ} (hj : j ≤ r) :
    |layer k j (ProjectedBatch.rate k µ F c s z) 0| ≤ 2^r*toll := by
  let f := ProjectedBatch.rate k µ F c s z
  have h : |avg k (j+1) f (2^j) - avg k (j+1) f 0| ≤ 2^r*toll := by
    unfold avg
    rw [← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
    intro y _
    rw [zero_add,add_comm]
    have he := steps k F s z c (2^(j+1)*y) (2^j)
    simp only [Nat.cast_pow,Nat.cast_ofNat] at he
    exact he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
      (by unfold IntervalBits.loss Reduction.loss; positivity))
  have hu := DigitSlice.two_parts k j f 0
  rw [zero_add] at hu
  change |avg k (j+1) f 0 - avg k j f 0| ≤ 2^r*toll
  have hn := (abs_nonneg _).trans h
  rw [abs_le] at h ⊢
  constructor <;> linarith

variable {S : Type} [Fintype S] [Nonempty S] (key : S → Bits (dimension k))
    (F : S → ViewObserver k)

def Bound (δ : ℝ) :=
  ∀ c j z, Probes k r key F c j (fun _ ↦ z) δ

variable {δ : ℝ} (hh : Bound k r key F δ) (hd : 0 ≤ δ)

include hh hd in
theorem component (z : Obs) (c : Col) (j : ℕ) :
    |𝔼 u, layer k j (ProjectedBatch.rate k µ (F u) c (key u) z) 0| ≤
      2^r * FourProbe.one k δ := by
  unfold FourProbe.one
  rcases le_total j r with hj|hj
  · refine (Finset.abs_expect_le _ _).trans ?_
    refine (Finset.expect_le Finset.univ_nonempty fun u _ ↦ low k r (F u) (key u) z c hj).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  rw [← Nat.sub_add_cancel hj]
  have ht : 0 ≤ toll := by unfold IntervalBits.loss Reduction.loss; positivity
  exact (digit k r key F c (j-r) _ (hh c _ z)).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

include hh hd in
theorem column (z : Obs) (c : Col) :
    |(𝔼 u, ProjectedBatch.atStep k µ (F u) z (key u) c.val) -
      𝔼 u, ProjectedBatch.atStep k µ (F u) z (key u) (c.val+1)| ≤ W * (2^r * FourProbe.one k δ) := by
  let Z (v : Y) : Obs := z + (0,before k c.val v)
  let G (v : Y) (u : S) := ProjectedBatch.rate k µ (F u) c (key u) (Z v)
  have he (u : S) : ProjectedBatch.atStep k µ (F u) z (key u) c.val -
      ProjectedBatch.atStep k µ (F u) z (key u) (c.val+1) =
      𝔼 v, ∑ j ∈ Finset.Ico 0 W, layer k j (G v u) 0 := by
    rw [ProjectedBatch.next]
    simp_rw [← DigitSlice.telescope k (G _ u) 0 (Nat.zero_le W)]
    rw [Finset.expect_sub_distrib]
    simp only [G,Z,ProjectedBatch.atStep,ProjectedBatch.rate,Pi.single_zero,
      show (0,0) = (0:Obs) from rfl,add_zero]
  rw [← Finset.expect_sub_distrib]
  simp_rw [he]
  rw [Finset.expect_comm]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun v _ ↦ ?_)
  rw [Finset.expect_sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Nat.card_Ico,Nat.sub_zero, Finset.sum_const, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.Ico 0 W) fun j _ ↦ component k r key F hh hd (Z v) c j

include hh hd in
theorem compare (z : Obs) :
    |𝔼 u, (value k µ (F u) (key u) z -
      score (GSWOneCircular.ideal g N pub) (F u))| ≤ 2^r * FourProbe.cost k δ := by
  let A (t : ℕ) := 𝔼 u, ProjectedBatch.atStep k µ (F u) z (key u) t
  have ht (t : ℕ) (h : t ≤ count k) : |A 0 - A t| ≤ t * (W * (2^r * FourProbe.one k δ)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (abs_sub_le _ (A t) _).trans (add_le_add (ih (Nat.le_of_succ_le h))
        (column k r key F hh hd z ⟨t,h⟩))
  have he := ht (count k) le_rfl
  simp only [A,ProjectedBatch.begin_eq,ProjectedBatch.end_eq] at he
  rw [Finset.expect_sub_distrib]
  refine he.trans_eq ?_
  unfold FourProbe.cost
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.DyadicProbe
