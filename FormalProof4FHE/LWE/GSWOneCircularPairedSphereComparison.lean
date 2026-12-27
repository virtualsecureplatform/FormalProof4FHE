import FormalProof4FHE.LWE.GSWOneCircularMiddleSphereSigned

/-! # Paired binary LWE on the middle layer of a block -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedSphere

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Reorder.Block (cubic fits)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshSphere (sphere flip_eq flip_inv)
open FreshSphere renaming flip → turn
open NativeShort (dif mem_dif)
open NativeBlock (Price)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open BoundedMoment
open MiddleSphere (BlockBound layers)
open NativeExtend (medium overhead deviation lift_bound)
open NativeResize (liftTest)
open NativeCoupled (Test TwoSides Accurate sample intermediate uniform
  first second samples length_eq polynomial)

/-! ## Arbitrarily many polynomial samples on a Hamming layer -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "L" => (dimension k+1)*count k
local notation "Wires" => batch (modulus k) (dimension k) ((dimension k+1)*count k) (width k)
local notation "One" => BatchTranscript (ZMod (modulus k)) (dimension k)
  ((dimension k+1)*count k) → ProbComp Bool

variable {d r m : ℕ} {δ : ℝ}

local notation "View" => BatchTranscript (ZMod (modulus k)) (dimension k) m → ProbComp Bool
local notation "SignalsAt" => batch (modulus k) (dimension k) m (width k)

theorem cube (f : View) (P A : Polynomial ℕ) (hm : m ≤ A.eval k)
    (hf : Mixture SignalsAt f (P.eval k))
    (hp : Price k (narrow k) d ((NativeExtend.overhead A P).eval k) 1 δ) :
    BlockBound d (deviation k f) ((NativeExtend.loss k A + NativeExtend.hashCost k A) +
      (δ + NativeExtend.hashCost k A)) := by
  intro s T ht
  let G := liftTest (v := modulus k) (r := M) 1 (medium k) f
  have hg := NativeExtend.compile k (le_refl N) A P hm hf
  have h : (𝔼 t, NativeExtend.minor k f (Interaction.replace T s t)) ≤ δ := by
    rw [NativeBlock.average_cell ht s (NativeExtend.minor k f)]
    refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_
    exact hp (Interaction.layout ht) (NativeBlock.exterior ht s b)
      Unit (by simp) (fun _ ↦ ()) (fun _ ↦ G) (fun _ ↦ hg)
  refine (Finset.expect_le_expect (fun t _ ↦ lift_bound k (le_refl N) A hm f
    (Interaction.replace T s t))).trans ?_
  simp only [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add le_rfl (add_le_add h le_rfl)

def Range (n d j : ℕ) := d ≤ 2*j ∧ d ≤ 2*(n-j) ∧ j ≤ n

def SphereBound (d r : ℕ) (γ : ℝ) :=
  ∀ (f : One), Mixture Wires f r → ∀ (c : Ks) (j : ℕ), Range N d j →
    (𝔼 s ∈ sphere c j, deviation k f s) ≤ γ

end

theorem ordinary (dims : ℕ → ℕ) (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ γ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (γ i)) ∧
      ∀ i, SphereBound i (dims i) (P.eval i) (γ i) := by
  obtain ⟨δ,hδ,h⟩ := NativeBlock.pricing dims hl (NativeExtend.overhead samples P) 1
  let cost (i : ℕ) := (NativeExtend.loss i samples + NativeExtend.hashCost i samples) +
    (max (δ i) 0 + NativeExtend.hashCost i samples)
  have hc : negligible (fun i ↦ ENNReal.ofReal (cost i)) :=
    negligible_ofReal_add
      (negligible_ofReal_add (NativeExtend.loss_small samples) (NativeExtend.hash_small samples))
      (negligible_ofReal_add (by simpa using hδ) (NativeExtend.hash_small samples))
  refine ⟨fun i ↦ ((dimension i:ℝ)+1) * cost i,?_,?_⟩
  · simpa only [Polynomial.eval_add,Polynomial.eval_one,size_eq,Nat.cast_add,Nat.cast_one]
      using scaled (size+1) hc
  intro i F hf c j hj
  have hh : 0 ≤ cost i := by
    unfold cost NativeExtend.loss NativeExtend.hashCost Reduction.loss
    positivity
  refine layers c _ (fun _ ↦ abs_nonneg _) hh
    (cube i F P samples (length_eq i).ge hf ?_) hj.1 hj.2.1 hj.2.2
  have hp := h i
  rw [Polynomial.eval_one] at hp
  intro e b L _ hn z f hg
  exact (hp e b L hn z f hg).trans (le_max_left _ _)

/-! ## Averages over correlated public masks -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (abs_mean)

theorem mean_average {X Y : Type} [Fintype Y] [Nonempty Y] (T : Finset X)
    (F G : X → Y → ℝ) {δ : ℝ} (h : ∀ y, (𝔼 x ∈ T, |F x y-G x y|) ≤ δ) :
    (𝔼 x ∈ T, |(𝔼 y, F x y) - 𝔼 y, G x y|) ≤ δ := by
  simp only [← Finset.expect_sub_distrib]
  refine (Finset.expect_le_expect fun x _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun y _ ↦ h y

theorem weighted {X Y : Type} [Fintype Y] (T : Finset X) (p : ProbComp Y)
    (F G : X → Y → ℝ) {δ : ℝ} (h : ∀ y, (𝔼 x ∈ T, |F x y-G x y|) ≤ δ) :
    (𝔼 x ∈ T, |expectation p (F x) - expectation p (G x)|) ≤ δ := by
  simp only [← SquaredBias.expectation_sub]
  refine (Finset.expect_le_expect fun x _ ↦ abs_mean _ _).trans ?_
  refine le_trans ?_ (expectation_const p δ).le
  simp only [expectation,Finset.expect_sum_comm,← Finset.mul_expect]
  exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (h y) (by positivity)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Wires" => batch (modulus k) (dimension k) ((dimension k+1)*count k) (width k)
local notation "One" => BatchTranscript (ZMod (modulus k)) (dimension k)
  ((dimension k+1)*count k) → ProbComp Bool
local notation "Law" => sample (medium k)
local notation "Mid" => intermediate (medium k)

variable {b d j : ℕ} {δ : ℝ} {E : NativeTranspose.Interior k} {D : Test k}

theorem first_step (h : SphereBound k d b δ) (hc : TwoSides k E D b)
    (c t : Ks) (hj : Range N d j) :
    (𝔼 s ∈ sphere c j, |Law E D s t - Mid E D t|) ≤ δ := by
  simp only [NativeCoupled.sample_eq,NativeCoupled.intermediate_first]
  refine mean_average _ _ _ fun B ↦ ?_
  refine weighted _ _ _ _ fun f ↦ ?_
  exact h _ (hc.1 B t f) c j hj

theorem second_general (T : Finset Ks)
    (h : ∀ F : One, Mixture Wires F b → (𝔼 t ∈ T, deviation k F t) ≤ δ)
    (hc : TwoSides k E D b) :
    (𝔼 t ∈ T, |Mid E D t - uniform E D|) ≤ δ := by
  simp only [NativeCoupled.intermediate_second,NativeCoupled.uniform_eq]
  refine mean_average _ _ _ fun A ↦ ?_
  exact mean_average _ _ _ fun v ↦ h _ (hc.2 A v)

end

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedSphere
