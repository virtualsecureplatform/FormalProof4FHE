import FormalProof4FHE.LWE.GSWOneCircularAdaptiveQuestionsAccess

/-! # Nearly n adaptive answers from a linear number of Boolean questions -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveQuestions
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot)
open NativeDisclosure (Families Bounded Safe Paid safe_of_paid restored)
open NativeWindow (Shared Clean Wide prepare sample sample_size wide)
open NativeMoment (Readable Trees)
open ProjectionSize (Enough covers)
open AdaptiveCoding (response Ready halfOrder leave)
open Operational (Reusable)

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Poly" => Polynomial ℕ

local notation "R" => NativeMoment.reserve k
local notation "A" => AdaptiveCoding.price k
local notation "gap" D:arg => negligible (fun i ↦ ENNReal.ofReal
  (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i)))

theorem table_count (hn : leave k ≤ N) :
    2^(510*R) * (dimension k).choose (N - (N-leave k)) ≤ 2^(510*R + (A-1)*leave k) := by
  rw [Nat.sub_sub_self hn,pow_add,pow_mul 2 (A-1)]
  refine Nat.mul_le_mul_left _ ?_
  have hu := NativeMoment.choose_bound (AdaptiveCoding.room k hn)
  have hx : (2:ℝ)^A / 2 ≤ 2^(A-1) := by
    rw [div_le_iff₀ (by norm_num),← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact_mod_cast hu.trans (pow_le_pow_left₀ (by positivity) hx _)

theorem table_cost (hn : leave k ≤ N) :
    510*R + (A-1)*leave k + 514*R ≤ A*(N - (N-leave k)) := by
  have ha : 0 < A := Nat.sub_pos_of_lt (AdaptiveCoding.large k hn)
  have he : leave k ≤ A*leave k := Nat.le_mul_of_pos_left _ ha
  rw [Nat.sub_sub_self hn,Nat.sub_mul,one_mul]
  have hl : leave k = 1024*R := rfl
  omega

/-- Each bit read can be any function of all n orientations. It is
permitted to use a different set of questions at every response vector. -/
theorem adaptive (hl : Hard dimension) (P : Poly) (F : ∀ i, ViewObserver i)
    (hf : Small F P)
    (h : ∀ᶠ i in atTop, Access i (dimension i) (dimension i - leave i)
      (510*NativeMoment.reserve i) (F i)) :
    Reusable fresh ∧ gap F := by
  apply available dimension (fun _ ↦ le_rfl) hl P F hf
  filter_upwards [h,AdaptiveCoding.vanishing 1] with i hi hn
  rw [one_mul] at hn
  exact ⟨_,_,_,_,hi,Nat.sub_le _ _,Nat.sub_le _ _,table_count i hn,table_cost i hn⟩

theorem grows (c : ℕ) : ∀ᶠ i in atTop, c < AdaptiveCoding.price i := by
  filter_upwards [NativeMoment.vanishing (2^(c+10))] with i hi
  have hn : 0 < dimension i := by rw [dim_formula]; positivity
  unfold AdaptiveCoding.price
  by_contra! h
  have ht := (NativeMoment.valid i).2.2.1
  have hu := ht.trans ((Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show NativeMoment.order i ≤ c+10 by omega))).trans hi)
  omega

def omitted (c i : ℕ) := (c+2)*dimension i/AdaptiveCoding.price i + 1

theorem vanishing (c L : ℕ) : ∀ᶠ i in atTop, L * omitted c i ≤ dimension i := by
  filter_upwards [grows (2*L*(c+2)),eventually_ge_atTop (2*L)] with i hi hL
  have hn : 2*L ≤ dimension i := by
    rw [dim_formula]
    have hx := Nat.le_self_pow (by decide : 5 ≠ 0) (i+1)
    omega
  unfold omitted
  have hu : 2*L*((c+2)*dimension i/AdaptiveCoding.price i) ≤ dimension i := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < AdaptiveCoding.price i by omega)
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans ?_
    rw [← mul_assoc,mul_comm (dimension i)]
    exact Nat.mul_le_mul_right _ hi.le
  rw [mul_assoc] at hu
  rw [mul_add,mul_one]
  omega

theorem long_count (c v : ℕ) : 2^N * (c*N).choose v ≤ 2^(N + c*N) := by
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)

theorem long_cost (c : ℕ) (hn : leave k ≤ N) (hu : omitted c k ≤ N) :
    N+c*N + 514*R ≤ A*(N - (N-omitted c k)) := by
  rw [Nat.sub_sub_self hu]
  have ha : 0 < A := Nat.sub_pos_of_lt (AdaptiveCoding.large k hn)
  have he : (c+2)*N < A * omitted c k := Nat.lt_mul_div_succ _ ha
  rw [add_mul] at he
  unfold leave at hn
  omega

/-- A fixed multiple of n questions is allowed. Even the choice of the
table can depend on the input, with 2^n alternatives at fixed shared data. -/
theorem linear (c : ℕ) (hc : 1 ≤ c) (hl : Hard dimension)
    (P : Poly) (F : ∀ i, ViewObserver i) (hf : Small F P)
    (h : ∀ᶠ i in atTop, Access i (c*dimension i) (dimension i - omitted c i)
      (dimension i) (F i)) : Reusable fresh ∧ gap F := by
  apply available dimension (fun _ ↦ le_rfl) hl P F hf
  filter_upwards [h,AdaptiveCoding.vanishing 1,vanishing c 1] with i hi hn hu
  rw [one_mul] at hn hu
  have hv : dimension i - omitted c i ≤ c*dimension i :=
    (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ hc)
  exact ⟨_,_,_,_,hi,hv,Nat.sub_le _ _,long_count i c _,long_cost i c hn hu⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveQuestions
