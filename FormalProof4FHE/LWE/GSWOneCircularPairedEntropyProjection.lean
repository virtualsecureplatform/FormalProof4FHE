import FormalProof4FHE.LWE.GSWOneCircularFreshEntropySecurity
import FormalProof4FHE.LWE.GSWOneCircularPairedConditionalSecurity

/-! # Noisy transposes and binary keys with side information -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedEntropy

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open LeftoverHash (binarySubsetSum)
open Restriction (Masks)
open BoundedMoment
open NativeBias (coins uniform_average)
open PairedCompression (counts translated)
open PairedAverage (profile partialMean sampled profile_unit partial_unit)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Reorder.Block (cubic fits)
open PairedSecurity (innerNoise innerRadius inner_bound price price_eval)
open NativeCoupled (sample uniform)
open NativeExtend (medium)
open NativeHints (deviation)
open FreshEntropy (Source)

/-! ## Weighted selection of paired hash tests -/

section

variable {n : ℕ} {G : Type} [Fintype G] [AddCommGroup G] {J : Type} [Fintype J]
local notation "K" => Bits n
local notation "Test" => (Fin n → G) → G → ℝ

omit [Fintype J] in
theorem square_sum (J₀ : Test) (h : ∀ X v, |J₀ X v| ≤ 1) :
    (∑ s : K, (deviation s J₀)^2) ≤ Fintype.card G := by
  refine (PairedAverage.selection J₀).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ?_)
  refine Finset.expect_le Finset.univ_nonempty fun X _ ↦
    Finset.expect_le Finset.univ_nonempty fun v _ ↦ ?_
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h X v) 2

/-- The choice of test needs a short description only on the support of μ. -/
theorem selected (μ : K → ℝ) (z : K → J) (F : K → (Test))
    (h : ∀ s X v, |F s X v| ≤ 1)
    (hc : ∀ s t, μ s ≠ 0 → μ t ≠ 0 → z s = z t → F s = F t) :
    (∑ s, μ s * |deviation s (F s)|) ≤
      Real.sqrt ((∑ s, μ s ^ 2) * ((Fintype.card J * Fintype.card G : ℕ) : ℝ)) := by
  let pick (j : J) : K := if hi : ∃ s, μ s ≠ 0 ∧ z s = j then hi.choose else fun _ ↦ false
  have same (s : K) : μ s * |deviation s (F s)| = μ s * |deviation s (F (pick (z s)))| := by
    by_cases hs : μ s = 0
    · rw [hs,zero_mul,zero_mul]
    have he : ∃ t, μ t ≠ 0 ∧ z t = z s := ⟨s,hs,rfl⟩
    have ht : μ (pick (z s)) ≠ 0 ∧ z (pick (z s)) = z s := by
      simp only [pick,dite_eq_left he]
      exact he.choose_spec
    rw [hc _ _ hs ht.1 ht.2.symm]
  simp_rw [same]
  apply Real.le_sqrt_of_sq_le
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simp only [sq_abs]
  calc
    _ ≤ ∑ s, ∑ j, (deviation s (F (pick j)))^2 :=
      Finset.sum_le_sum fun s _ ↦ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (z s))
    _ = ∑ j, ∑ s, (deviation s (F (pick j)))^2 := Finset.sum_comm
    _ ≤ ∑ _ : J, (Fintype.card G:ℝ) := Finset.sum_le_sum fun j _ ↦ square_sum _ (h (pick j))
    _ = _ := by simp

end

/-! ## Collision bounds for a projection of the second key -/

section

variable {n d q m : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "V" => Fin d → ZMod q
local notation "Key" => Fin n → Fin d → ZMod q
local notation "Project" => Fin n → Bits d
local notation "Box" => Fin n → Masks q n m
local notation "Wide" => Masks q n ((n+1)*m)
local notation "Long" => Fin ((n+1)*m) → ZMod q
local notation "Reader" => BatchTranscript (ZMod q) n ((n+1)*m) ×
  BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool
local notation "Seeds" => Masks q d ((d+1)*m)
local notation "Thin" => Masks q n ((d+1)*m)
local notation "Base" => Masks q d m
local notation "Second" => Fin n → Bits d × (Long) × (Long)

variable {L : Type} [Fintype L]
open PairedRows (factor errors)
open PairedAverage (point)

omit [NeZero q] [Fintype L] in
/-- A description is required only for the effect of translating the
first response, on the support of the distribution of the second key. -/
def Describes (E : Box) (F : Reader) (μ : K → ℝ) (r : K → K) (z : K → L) :=
  ∀ s t, μ s ≠ 0 → μ t ≠ 0 → z s = z t → translated E F (r s) = translated E F (r t)

omit [NeZero q] [Fintype L] in
theorem same_point (E : Box) (F : Reader) (H : Seeds) (a : Base)
    (Y : Project) (D : Thin) (C : Wide) (s t : K)
    (h : translated E F s = translated E F t)
    (hc : counts Y s = counts Y t) (X : Key) (u : V) :
    point E F H a Y D C s X u = point E F H a Y D C t X u := by
  funext e f
  simp only [point,h,PairedCompression.counts_eq,hc]

def volume (n d q l : ℕ) := l * (n+1)^d * q^d

noncomputable def root (d q l : ℕ) (μ : K → ℝ) :=
  Real.sqrt ((∑ s, μ s ^ 2) * (volume n d q l:ℝ))

theorem partial_estimate (χ η : ProbComp Q) (E : Box) (F : Reader) (y : Second)
    (μ : K → ℝ) (r : K → K) (z : K → L) (hz : Describes E F μ r z) :
    (∑ s, μ s * |deviation s (partialMean χ η E F y (r s))|) ≤
      root d q (Fintype.card L) μ := by
  let label := fun s ↦ (z s,counts (factor y) (r s))
  have he (s t) (hs : μ s ≠ 0) (ht : μ t ≠ 0) (h : label s = label t) :
      partialMean χ η E F y (r s) = partialMean χ η E F y (r t) := by
    funext X u
    have hp := Prod.mk.inj h
    simp only [partialMean,same_point E F _ _ (factor y) _ _ (r s) (r t) (hz s t hs ht hp.1) hp.2]
  refine (selected μ label (fun s ↦ partialMean χ η E F y (r s))
    (fun s ↦ partial_unit χ η E F y (r s)) he).trans_eq ?_
  simp only [root,volume,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem estimate (χ η : ProbComp Q) (E : Box) (F : Reader)
    (μ : K → ℝ) (hμ : ∀ s, 0 ≤ μ s) (r : K → K) (z : K → L) (hz : Describes E F μ r z) :
    (∑ s, μ s * |deviation s (profile d χ η E F (r s))|) ≤ root d q (Fintype.card L) μ := by
  have h := FreshEntropy.convex μ hμ (ProbComp.sampleIID n (coins d ((n+1)*m) χ))
    (fun y s ↦ deviation s (partialMean χ η E F y (r s)))
    (fun y _ ↦ partial_estimate χ η E F y μ r z hz)
  simpa only [profile,deviation,PairedAverage.swap,SquaredBias.expectation_sub] using h

end

/-! ## Exchanging noisy batches and the two public masks -/

section

variable {n d q m : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Box" => Fin n → Masks q n m
local notation "Reader" => BatchTranscript (ZMod q) n ((n+1)*m) ×
  BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool

open NativeCoupled (mirror)

def inverse (E : Box) : Box := fun i ↦ Matrix.of fun j c ↦ - E j i c

omit [NeZero q] in
theorem inverse_eq (E X : Box) : mirror (inverse E) (mirror E X) = X := by
  funext i
  ext j c
  simp [mirror,inverse]

theorem reverse_sample (χ : ProbComp Q) (E : Box) (F : Reader) (s t : K) :
    sample χ E F s t = sample χ (inverse E) (fun p ↦ F p.swap) t s := by
  simp only [sample,HelperEntropy.exchange]
  rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Fintype.expect_equiv (mirror E) _ _ fun X ↦ ?_
  rw [inverse_eq,Finset.expect_comm]
  refine Finset.expect_congr rfl fun a _ ↦ Finset.expect_congr rfl fun b _ ↦ ?_
  simp only [expectation,Finset.mul_sum,Prod.swap_prod_mk]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

omit [NeZero q] in
theorem swap_gates {A : Type} {S : Signals A} {b : ℕ} {F : A × A → ProbComp Bool}
    (h : Mixture (NativeCoupled.joint S) F b) :
    Mixture (NativeCoupled.joint S) (fun p ↦ F p.swap) b := by
  have hb : Builds (NativeCoupled.joint S)
      (pull Prod.swap (NativeCoupled.joint S)) 0 := by
    refine .wires ?_
    simp only [NativeCoupled.joint,pull,Set.image_union,Set.image_image,Function.comp_def]
    rw [Set.union_comm]
    exact Set.Subset.rfl
  have ht := NativeCoupled.compose _ hb h
  rw [zero_add] at ht
  exact ht

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedEntropy
