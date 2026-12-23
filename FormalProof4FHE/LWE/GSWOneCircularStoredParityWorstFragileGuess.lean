import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileSupport

/-! # Paying for agreement on an input-dependent vertex cover -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


def covered (d l : ℕ) (X : Batch k) : Prop :=
  ∃ (T : Finset (Fin M)) (i : Fin (prime k ^ 2)) (U : Finset (Fin N)),
    certifies k f d X T ∧ covers k T i U ∧ U.card ≤ l

theorem guess_bound (U : Finset (Fin N)) (s : Secret k) (P : Secret k → Prop)
    (h : ∀ a, (∀ u ∈ U, a u = s u) → P a) :
    1 ≤ 2^U.card * (𝔼 a, if P a then (1:ℝ) else 0) := by
  let setBits := fun a : Secret k ↦ fun u ↦ if u ∈ U then s u else a u
  let code : Secret k → {a // P a} × (U → Bool) := fun a ↦
    (⟨setBits a,h _ (fun u hu ↦ ite_eq_left hu)⟩,fun u ↦ a u.val)
  have hi : Function.Injective code := by
    intro a b hab
    funext u
    by_cases hu : u ∈ U
    · exact congrFun (congrArg Prod.snd hab) ⟨u,hu⟩
    have he : setBits a u = setBits b u := congrFun (congrArg (fun z ↦ z.1.val) hab) u
    simpa [setBits,hu] using he
  have hc := Fintype.card_le_of_injective code hi
  rw [Fintype.card_prod,Fintype.card_fun (α := ↥U),Fintype.card_coe,Fintype.card_bool,
    Fintype.card_subtype,mul_comm] at hc
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
    mul_one,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast hc

noncomputable def likelihood (d : ℕ) (s : Secret k) (X : Batch k) :=
  𝔼 a, if closeAt k f d a s X then (1:ℝ) else 0

theorem likelihood_nonneg (d : ℕ) (s : Secret k) (X : Batch k) :
    0 ≤ likelihood k f d s X := by
  apply Finset.expect_nonneg
  intro a _
  split <;> norm_num

theorem covered_bound (d l : ℕ) (s : Secret k) (X : Batch k)
    (hf : f (save X) = s) (h : covered k f d l X) :
    1 ≤ 2^l * likelihood k f d s X := by
  obtain ⟨T,i,U,ht,hc,hu⟩ := h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hu) (likelihood_nonneg k f d s X))
  apply guess_bound k U s
  intro a ha
  refine ⟨i,?_⟩
  have hv := ht (revise k (grid k i) a s X) rfl (by
    intro j hj
    simp only [revise,Pi.sub_apply,preserve k T i U hc a s ha j hj,sub_zero])
  rwa [hf] at hv

theorem average_eq (d : ℕ) :
    averageClose k f d = 𝔼 s, expectation (fixedKey s) (likelihood k f d s) := by
  unfold averageClose mass
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  unfold expectation likelihood
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  rw [Finset.mul_expect]

noncomputable def coveredSuccess (d l : ℕ) :=
  mass k (fun s X ↦ f (save X) = s ∧ covered k f d l X)

theorem finite_cover (d l : ℕ) {m : ℕ} (hm : 2^l ≤ m) :
    coveredSuccess k f d l ≤ (m:ℝ) * averageClose k f d := by
  rw [average_eq,Finset.mul_expect]
  apply Finset.expect_le_expect
  intro s _
  rw [← expectation_const_mul]
  apply Span.mono_E
  intro X
  split
  next h =>
    refine (covered_bound k f d l s X h.1 h.2).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (likelihood_nonneg k f d s X)
  exact mul_nonneg (by positivity) (likelihood_nonneg k f d s X)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
