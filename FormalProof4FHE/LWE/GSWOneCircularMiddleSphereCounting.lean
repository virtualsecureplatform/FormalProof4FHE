import FormalProof4FHE.LWE.GSWOneCircularPairedCouplingExamples
import FormalProof4FHE.LWE.GSWOneCircularFreshSphereComparison
import FormalProof4FHE.LWE.GSWOneCircularNativeScaleSecurity

/-! # Averaging on spheres by conditioning a uniform block -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.MiddleSphere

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

/-! ## Uniform flips inside a chosen block -/

section

variable {n : ℕ}
local notation "K" => Bits n
local notation "Rows" => Finset (Fin n)
local notation "Sets" => (Finset.univ : Finset (Fin n))

open Interaction (replace)

theorem twice (s : K) (U : Rows) : turn (turn s U) U = s := by
  funext i
  by_cases h : i ∈ U <;> simp [turn,h]

theorem unchanged (U : Rows) (f : K → ℝ) : (𝔼 t, f (turn t U)) = 𝔼 t, f t :=
  Fintype.expect_equiv (Equiv.mk (fun t ↦ turn t U) (fun t ↦ turn t U)
    (fun t ↦ twice t U) (fun t ↦ twice t U)) _ _ fun _ ↦ rfl

def transfer (T : Rows) (s t : K) (U : Rows) :=
  dif s (replace T s (turn t U))

theorem inside (T : Rows) (s t : K) (U : Rows) : transfer T s t U ⊆ T := by
  intro i hi
  by_contra h
  simp [transfer,mem_dif,replace,h] at hi

theorem back (T : Rows) (s t : K) (U : Rows) (hu : U ⊆ T) :
    transfer T s t (transfer T s t U) = U := by
  ext i
  by_cases h : i ∈ T
  · cases hs : s i <;> cases ht : t i <;> by_cases hi : i ∈ U <;>
      simp [transfer,mem_dif,replace,turn,h,hs,ht,hi]
  have hi : i ∉ U := fun hi ↦ h (hu hi)
  simp [transfer,mem_dif,replace,h,hi]

theorem transfer_mean (T : Rows) (s t : K) (f : K → ℝ) :
    (𝔼 U ∈ T.powerset, f (replace T s (turn t U))) =
      𝔼 U ∈ T.powerset, f (turn s U) := by
  refine Finset.expect_bij' (fun U _ ↦ transfer T s t U) (fun U _ ↦ transfer T s t U)
    (fun U _ ↦ Finset.mem_powerset.mpr (inside T s t U))
    (fun U _ ↦ Finset.mem_powerset.mpr (inside T s t U))
    (fun U h ↦ back T s t U (Finset.mem_powerset.mp h))
    (fun U h ↦ back T s t U (Finset.mem_powerset.mp h)) ?_
  intro U _
  rw [transfer,flip_inv]

theorem block (T : Rows) (s : K) (f : K → ℝ) :
    (𝔼 U ∈ T.powerset, f (turn s U)) = 𝔼 t, f (replace T s t) := by
  calc
    _ = 𝔼 t, 𝔼 U ∈ T.powerset, f (replace T s (turn t U)) := by
      simp only [transfer_mean,Fintype.expect_const]
    _ = _ := by
      rw [Finset.expect_comm]
      simp only [unchanged (f := fun t ↦ f (replace T s t)),
        Finset.expect_const (Finset.powerset_nonempty T)]

theorem shell (s : K) (j : ℕ) (f : K → ℝ) :
    (𝔼 t ∈ sphere s j, f t) = 𝔼 U ∈ (Sets).powersetCard j, f (turn s U) := by
  refine Finset.expect_bij' (fun t _ ↦ dif s t) (fun U _ ↦ turn s U)
    ?_ ?_ (fun t _ ↦ flip_inv s t) (fun U _ ↦ flip_eq s U) (fun t _ ↦ ?_)
  · intro t ht
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp ht).2⟩
  · intro U hU
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [NativeShort.dist,flip_eq]
      exact (Finset.mem_powersetCard.mp hU).2⟩
  rw [flip_inv]

end

/-! ## A uniform block followed by its middle layer -/

section

variable {n : ℕ}
local notation "K" => Bits n
local notation "Rows" => Finset (Fin n)
local notation "Sets" => (Finset.univ : Finset (Fin n))

open Interaction (monomialAt)

theorem inclusion {j m : ℕ} (hm : m ≤ n) (U : Rows) (hu : U ∈ (Sets).powersetCard j) :
    (𝔼 T ∈ (Sets).powersetCard m, monomialAt U T) = (m.choose j:ℝ) / n.choose j := by
  have hh := Interaction.monomial_mean U m hm
  rw [(Finset.mem_powersetCard.mp hu).2] at hh
  rw [Finset.expect_eq_sum_div_card,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  exact hh

theorem incidence {j m : ℕ} (hm : m ≤ n) (g : Rows → ℝ) :
    (𝔼 T ∈ (Sets).powersetCard m, ∑ U ∈ T.powersetCard j, g U) =
      (m.choose j:ℝ) * (𝔼 U ∈ (Sets).powersetCard j, g U) := by
  have h (T : Rows) : (∑ U ∈ T.powersetCard j, g U) =
      ∑ U ∈ (Sets).powersetCard j, g U * monomialAt U T := by
    have he : ((Sets).powersetCard j).filter (· ⊆ T) = T.powersetCard j := by
      ext U
      simp [and_comm]
    simp only [monomialAt,mul_ite,mul_one,mul_zero,← Finset.sum_filter,he]
  simp_rw [h]
  rw [Finset.expect_sum_comm]
  calc
    _ = ∑ U ∈ (Sets).powersetCard j, g U * ((m.choose j:ℝ)/n.choose j) := by
      refine Finset.sum_congr rfl fun U hu ↦ ?_
      rw [← Finset.mul_expect,inclusion hm U hu]
    _ = _ := by
      rw [← Finset.sum_mul,Finset.expect_eq_sum_div_card,Finset.card_powersetCard,
        Finset.card_univ,Fintype.card_fin]
      ring

theorem middle {j : ℕ} (hj : 2*j ≤ n) (s : K) (f : K → ℝ) (hf : ∀ t, 0 ≤ f t)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hb : ∀ T : Rows, T.card = 2*j → (𝔼 t, f (Interaction.replace T s t)) ≤ δ) :
    (𝔼 t ∈ sphere s j, f t) ≤ (n+1:ℝ)*δ := by
  have hx : 0 < ((2*j).choose j:ℝ) := by exact_mod_cast Nat.choose_pos (show j ≤ 2*j by omega)
  apply le_of_mul_le_mul_left _ hx
  rw [shell,← incidence hj (fun U ↦ f (turn s U))]
  have hne : ((Sets).powersetCard (2*j)).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    exact Nat.choose_pos hj
  refine Finset.expect_le hne fun T hT ↦ ?_
  have ht := (Finset.mem_powersetCard.mp hT).2
  have hu := hb T ht
  rw [← block,Finset.expect_eq_sum_div_card,Finset.card_powerset,ht] at hu
  have he : 2^(2*j) ≤ (n+1)*(2*j).choose j := by
    rw [pow_mul,show 2^2 = 4 by decide]
    exact (Nat.four_pow_le_two_mul_add_one_mul_centralBinom j).trans
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ hj))
  have h₀ : T.powersetCard j ⊆ T.powerset :=
    fun _ h ↦ Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
  refine (Finset.sum_le_sum_of_subset_of_nonneg h₀ (fun _ _ _ ↦ hf _)).trans ?_
  refine ((div_le_iff₀ (by positivity)).mp hu).trans ?_
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr he) hδ).trans_eq ?_
  push_cast
  ring

end

/-! ## Layers at either end of the distance interval -/

section

variable {n : ℕ}
local notation "K" => Bits n
local notation "Rows" => Finset (Fin n)

def opposite (s : K) : K := fun i ↦ !(s i)

theorem complement (s t : K) : dif (opposite s) t = (dif s t)ᶜ := by
  ext i
  cases hs : s i <;> cases ht : t i <;> simp [mem_dif,opposite,hs,ht]

theorem opposite_sphere (s : K) (j : ℕ) (hj : j ≤ n) : sphere s j = sphere (opposite s) (n-j) := by
  ext t
  have ht := Finset.card_le_univ (dif s t)
  rw [Fintype.card_fin] at ht
  rw [sphere,sphere,Finset.mem_filter,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,NativeShort.dist,complement,
    Finset.card_compl,Fintype.card_fin]
  omega

def BlockBound (d : ℕ) (f : K → ℝ) (δ : ℝ) :=
  ∀ (s : K) (T : Rows), d ≤ T.card → (𝔼 t, f (Interaction.replace T s t)) ≤ δ

theorem layers {d j : ℕ} (s : K) (f : K → ℝ) (hf : ∀ t, 0 ≤ f t)
    {δ : ℝ} (hδ : 0 ≤ δ) (hb : BlockBound d f δ) (hj : d ≤ 2*j)
    (hu : d ≤ 2*(n-j)) (hr : j ≤ n) :
    (𝔼 t ∈ sphere s j, f t) ≤ (n+1:ℝ)*δ := by
  by_cases h : 2*j ≤ n
  · exact middle h s f hf hδ (fun T hT ↦ hb s T (by omega))
  rw [opposite_sphere s j hr]
  exact middle (show 2*(n-j) ≤ n by omega) (opposite s) f hf hδ
    (fun T hT ↦ hb (opposite s) T (by omega))

theorem swap (j : ℕ) (g : K → K → ℝ) :
    (𝔼 s, 𝔼 t ∈ sphere s j, g s t) = 𝔼 t, 𝔼 s ∈ sphere t j, g s t := by
  simp only [Finset.expect_eq_sum_div_card,FreshSphere.card,← Finset.sum_div]
  simp only [sphere,Finset.sum_filter]
  rw [Finset.sum_comm]
  have he (s t : K) : dif s t = dif t s := by ext; simp [mem_dif,ne_comm]
  simp only [NativeShort.dist,he]
  rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.MiddleSphere
