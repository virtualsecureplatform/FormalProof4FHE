import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitFrequent

/-! # Bounded linear relations and approximation on the sampled array -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

local notation "μ" => path (direction k) (duration.eval k)
variable (i : Fin (dimension k)) (idx : ∀ j, Fin (dimension j)) (O : ∀ j, ViewObserver j)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)

variable (m : ℕ)
local notation "Arr" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable (r : ℕ)
local notation "X" => Sample k
local notation "Y" => Edges k
local notation "𝒯" => target k
local notation "LeftFn" => Sample k → Edges k → Fin r → ℝ
local notation "RightFn" => Edges k → Fin r → ℝ

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (f : Guess k) (S : Finset (Fin (dimension k)))


theorem relation_bounded {α : Type} [Fintype α] (v : Fin m → α → ℝ)
    (h : Fintype.card α < m) :
    ∃ (a : Fin m) (c : Fin m → ℝ), c a = 1 ∧ (∀ b, |c b| ≤ 1) ∧
      ∀ t, ∑ b, c b * v b t = 0 := by
  have hn : ¬LinearIndependent ℝ v := by
    intro hi
    have he := hi.fintype_card_le_finrank
    rw [Fintype.card_fin,Module.finrank_pi] at he
    exact h.not_ge he
  obtain ⟨g,he,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |g j|) ⟨i,Finset.mem_univ _⟩
  have hp := (abs_pos.mpr hi).trans_le (ha i (Finset.mem_univ _))
  refine ⟨a,fun j ↦ g j / g a,div_self (abs_pos.mp hp),?_,?_⟩
  · intro b
    rw [abs_div,div_le_iff₀ hp,one_mul]
    exact ha _ (Finset.mem_univ _)
  intro t
  have hu := congrFun he t
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hu
  simp only [div_mul_eq_mul_div,← Finset.sum_div,hu,zero_div]

theorem prod_error {α : Type} (s : Finset α) (p q : α → ℝ)
    (hp : ∀ j, |p j| ≤ 1) (hq : ∀ j, |q j| ≤ 1) :
    |(∏ j ∈ s, p j) - ∏ j ∈ s, q j| ≤ ∑ j ∈ s, |p j - q j| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hv : |∏ j ∈ s, p j| ≤ 1 := by
      rw [Finset.abs_prod]
      simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀ (s := s)
        (fun j _ ↦ abs_nonneg (p j)) (fun j _ ↦ hp j)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi,
      show p i * (∏ j ∈ s, p j) - q i * ∏ j ∈ s, q j =
        (p i - q i) * (∏ j ∈ s, p j) + q i * ((∏ j ∈ s, p j) - ∏ j ∈ s, q j) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hv)
      ((mul_le_of_le_one_left (abs_nonneg _) (hq i)).trans ih)

theorem predict_linear {α : Type} [Fintype α] (z : Arr) (ε : ℝ)
    (u : X → Fin m → α → ℝ) (v : Fin m → α → ℝ)
    (hr : Fintype.card α < m)
    (he : ∀ a b, (expectation 𝒯 fun x ↦ |response k m f S z x a b - u x a ⬝ᵥ v b|) ≤ ε) :
    Predictable k m f S (m * ε) z := by
  obtain ⟨a,c,hc,hn,ht⟩ := relation_bounded m v hr
  refine ⟨a,c,hc,hn,?_⟩
  let e := fun (x : X) b ↦ |response k m f S z x a b - u x a ⬝ᵥ v b|
  have hd (x : X) : |∑ b, c b * response k m f S z x a b| ≤ ∑ b, e x b := by
    have hu : ∑ b, c b * (u x a ⬝ᵥ v b) = 0 := by
      simp only [dotProduct,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro t _
      simp only [mul_left_comm (c _) (u x a t),← Finset.mul_sum,ht,mul_zero]
    rw [← sub_zero (∑ b, c b * response k m f S z x a b),← hu,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    rw [← mul_sub,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hn b)
  apply (Span.mono_E 𝒯 hd).trans
  rw [sum_expect]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,e] using
    Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ he a b)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
