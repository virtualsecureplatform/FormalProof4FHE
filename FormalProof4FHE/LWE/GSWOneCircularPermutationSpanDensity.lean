import FormalProof4FHE.LWE.GSWOneCircularPermutationSpanSelection

/-! # The subset sum density on an orbit of mask rows -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PermutationSpan
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open LeftoverHash (binarySubsetSum)
open NativeSpan (mass applyRow matrix_kernel)
open NativeBias (correlated independentMean)
open WalshBand (contrast)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open ProjectionCells (response)
open OrientationBudget (rounds ratio)

/-! ## A mean-square bound for the centered subset sum density -/

section

variable {n b : ℕ}
local notation "K" => Bits n

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Data" => (Fin n → G) × G

open NativeHints (deviation)
local notation "C" => (Fintype.card G:ℝ)

/-- Centered density of the joint projection, with respect to a
uniform matrix and an independent uniform target. -/
noncomputable def weight (u : Data) (s : K) : ℝ :=
  (if binarySubsetSum u.1 s = u.2 then C else 0) - 1

theorem split_mean (F : (Data) → ℝ) : (𝔼 u, F u) = 𝔼 T, 𝔼 z, F (T,z) := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.card_prod,
    Nat.cast_mul,← Finset.sum_div]
  field_simp

theorem weight_pair (F : (Data) → ℝ) (s : K) :
    (𝔼 u, weight u s * F u) = deviation s (fun T z ↦ F (T,z)) := by
  rw [split_mean,deviation,← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun T _ ↦ ?_
  simp only [weight,sub_mul,one_mul,Finset.expect_sub_distrib,ite_mul,zero_mul]
  congr 1
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  field_simp

noncomputable def lin (a : K → ℝ) (u : Data) := ∑ s, a s * weight u s

theorem lin_inner (a : K → ℝ) (F : (Data) → ℝ) :
    (𝔼 u, lin a u * F u) = ∑ s, a s * deviation s (fun T z ↦ F (T,z)) := by
  simp only [lin,Finset.sum_mul,mul_assoc,Finset.expect_sum_comm,← Finset.mul_expect,weight_pair]

theorem lin_square (a : K → ℝ) :
    (𝔼 u : Data, lin a u ^ 2) ≤ C * ∑ s, a s ^ 2 := by
  let F : (Data) → ℝ := lin a
  let X := 𝔼 u, F u ^ 2
  have hx : 0 ≤ X := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hx with h|h
  · change X ≤ _
    rw [← h]
    positivity
  let d (s : K) := deviation s (fun T z ↦ F (T,z))
  have he : X = ∑ s, a s * d s := by
    simp only [X,sq,F]
    exact lin_inner a F
  have hd : (∑ s, d s ^ 2) ≤ C * X := by
    unfold X
    rw [split_mean]
    exact PairedAverage.selection (fun T z ↦ F (T,z))
  change X ≤ _
  apply le_of_mul_le_mul_right _ h
  calc
    _ = (∑ s, a s * d s)^2 := by rw [← he,sq]
    _ ≤ _ := (Finset.sum_mul_sq_le_sq_mul_sq _ a d).trans
      ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring))

end

/-! ## Orbit means of products of two centered weights -/

section

variable {n b : ℕ}
local notation "K" => Bits n
local notation "Pairs" => Bits n × Bits n
local notation "labels" => Fin n → Fin b

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Data" => (Fin n → G) × G

variable {L : Fin n → Fin b}

def act (e : moves L) (u : Data) : Data := (u.1 ∘ e.val,u.2)

omit [AddCommGroup G] in
theorem act_mean (e : moves L) (F : (Data) → ℝ) :
    (𝔼 u, F (act e u)) = 𝔼 u, F u := by
  let p := (Equiv.arrowCongr e.val.symm (Equiv.refl G)).prodCongr (Equiv.refl G)
  refine Fintype.expect_equiv p _ _ ?_
  intro u
  rfl

theorem act_weight (e a : moves L) (u : Data) {s t : K} (h : ∀ i, s i = t (e.val i)) :
    weight (act (a*e) u) s = weight (act a u) t := by
  have ht : binarySubsetSum (act (a*e) u).1 s = binarySubsetSum (act a u).1 t := by
    unfold binarySubsetSum
    refine Fintype.sum_equiv e.val _ _ ?_
    intro i
    rw [h i]
    rfl
  rw [weight,weight,ht]
  rfl

noncomputable def pair (L : labels) (p : Pairs) (u : Data) :=
  𝔼 a : moves L, weight (act a u) p.1 * weight (act a u) p.2

theorem pair_eq (p q : Pairs) (he : code L p = code L q) (u : Data) :
    pair L p u = pair L q u := by
  obtain ⟨e,hh⟩ := same_code L p q he
  rw [pair,pair]
  symm
  refine Fintype.expect_equiv (Equiv.mulRight e) _ _ fun a ↦ ?_
  exact congrArg₂ (· * ·) (act_weight e a u (fun i ↦ (hh i).1)).symm
    (act_weight e a u (fun i ↦ (hh i).2)).symm

noncomputable def lookup (L : labels) (u : Data) (c : Code L) :=
  if h : ∃ p, code L p = c then pair L h.choose u else 0

theorem lookup_eq (p : Pairs) (u : Data) : lookup L u (code L p) = pair L p u := by
  have h : ∃ q, code L q = code L p := ⟨p,rfl⟩
  rw [lookup,dite_eq_left h]
  exact pair_eq _ _ h.choose_spec _

end

end FormalProof4FHE.LWE.GSWOneCircular.PermutationSpan
