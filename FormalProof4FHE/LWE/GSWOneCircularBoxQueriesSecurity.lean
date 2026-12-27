import FormalProof4FHE.LWE.GSWOneCircularBoxQueriesAccess

/-! # Almost n adaptive answers with a growing number of bits per word -/

open Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BoxQueries
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot)
open NativeDisclosure (restored)
open NativeWindow (Shared Clean)
open ProjectionSize (Enough covers)
open AdaptiveCoding (response Ready halfOrder leave)
open Operational (Reusable)
open BoxReports (Strategies Layout)

/-! ## Growing groups with a vanishing fraction of missed answers -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k

local notation "R" => NativeMoment.reserve k
local notation "A" => AdaptiveCoding.price k

local notation "W" => blockBits k
local notation "U" => freeWords k
local notation "C" => 36*NativeMoment.constantFactor
local notation "J" => atRoot k

theorem growing (c : ℕ) : ∀ᶠ i in atTop, c ≤ blockBits i := by
  filter_upwards [AdaptiveQuestions.grows (4*c)] with i hi
  unfold blockBits
  omega

theorem scaled (hn : leave k ≤ N) : 2^A * leave k ≤ (C)*N := by
  have he := AdaptiveCoding.large k hn
  have hu : 2^A * leave k = 2^(NativeMoment.order k)*R := by
    rw [leave,← mul_assoc,show (1024:ℕ) = 2^10 by decide,← pow_add,
      AdaptiveCoding.price,Nat.sub_add_cancel he.le]
  rw [hu,dim_formula]
  calc
    _ ≤ (J+1)*(NativeMoment.constantFactor*(k+1)^4*(J+1)) :=
      Nat.mul_le_mul ((NativeMoment.order_upper k).trans (Nat.le_succ _))
        (NativeMoment.reserved_upper k)
    _ = (J+1)^2 * (NativeMoment.constantFactor * (k+1)^4) := by ring
    _ ≤ 36*(k+1)*(NativeMoment.constantFactor * (k+1)^4) :=
      Nat.mul_le_mul_right _ (HelperEntropy.root_upper k)
    _ = (C)*(k+1)^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))

theorem missed (c : ℕ) (hg : (C)*c*4 ≤ W) :
    (C)*(c*missing k) ≤ 2^A*leave k := by
  have hc : (C)*c*4 ≤ 2^W := hg.trans Nat.lt_two_pow_self.le
  have hw : W+1 ≤ 2^W := Nat.lt_two_pow_self
  have ha : W+(W+2*W) ≤ A := by unfold blockBits; omega
  rw [missing,freeWords,pow_add]
  calc
    _ = ((C)*c*4 * ((W+1)*2^(2*W)))*leave k := by ring
    _ ≤ (2^W*(2^W*2^(2*W)))*leave k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hc (Nat.mul_le_mul_right _ hw))
    _ ≤ _ := by
      rw [← pow_add,← pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ha)

theorem vanishing (c : ℕ) : ∀ᶠ i in atTop, c * missing i ≤ dimension i := by
  filter_upwards [growing ((C)*c*4),AdaptiveCoding.vanishing 1] with i hi hn
  rw [one_mul] at hn
  exact Nat.le_of_mul_le_mul_left ((missed i c hi).trans (scaled i hn))
    (by decide : 0 < C)

theorem fit (hn : missing k ≤ N) :
    questions k + W*U + U ≤ N ∧ U ≤ N := by
  unfold questions missing at *
  rw [add_mul,one_mul] at hn
  rw [add_mul,one_mul]
  omega

end

/-! ## Interleaved adaptive questions without a fixed table of predicates -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "Poly" => Polynomial ℕ
local notation "size" => ProjectionSize.length d k

local notation "gap" D:arg => negligible (fun i ↦ ENNReal.ofReal
  (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i)))

/-- The full observer can be any polynomial-size circuit satisfying the
rectangular report condition, even in different coordinates at each leaf. -/
theorem rectangular (hl : Hard dimension) (P : Poly) (F : ∀ i, ViewObserver i)
    (hf : Small F P) (h : ∀ᶠ i in atTop,
      Access i (blockBits i) (questions i) (freeWords i) (F i)) :
    Reusable fresh ∧ gap F := by
  apply security dimension (fun _ ↦ le_rfl) hl P F hf
  filter_upwards [h,AdaptiveQuestions.grows 4,AdaptiveCoding.vanishing 1,
    vanishing 1,eventually_ge_atTop 1] with i hi ha hn hu hk
  rw [one_mul] at hn hu
  obtain ⟨hv,ht⟩ := fit i hu
  obtain ⟨c,h₁,h₂⟩ := allocate i dimension hk le_rfl ha.le ht
  exact ⟨_,_,_,_,_,c,AdaptiveCoding.price i,2*halfOrder i,hi,by unfold halfOrder; omega,
    AdaptiveCoding.enough i dimension le_rfl hn hk,AdaptiveCoding.level_size i hn,
    count_words i ha.le hn,hv,h₁,h₂⟩

/-- After fixing the normalized key, ask nearly n questions. Each question
is any predicate of any one packed word, chosen after all previous answers. -/
theorem adaptive (hl : Hard dimension) (P : Poly) (F : ∀ i, ViewObserver i)
    (hf : Small F P) (h : ∀ᶠ i in atTop,
      Reads i (blockBits i) (questions i) (freeWords i) (F i)) :
    Reusable fresh ∧ gap F := by
  refine rectangular hl P F hf ?_
  filter_upwards [h] with i hi
  exact access i hi

end

end FormalProof4FHE.LWE.GSWOneCircular.BoxQueries
