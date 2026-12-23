import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitStatistical

/-! # Unconditional lower bound on the number of distinct parity outputs in a body fiber -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
variable (G : Algorithm k)

def vary (X : Batch k) (y : Body k) : Batch k := (X.1,X.2 + stepSize • y)

/-- Count only parity vectors attached to successful solutions. -/
noncomputable def answers (X : Batch k) : Finset (Secret k) :=
  Finset.univ.filter fun s ↦ ∃ y, validVec k (table k (vary k X y))
    (G (table k (vary k X y))) ∧ result k G (vary k X y) = s

theorem answers_eq (X : Batch k) (y : Body k) :
    answers k G (vary k X y) = answers k G X := by
  have he (v : Body k) : vary k (vary k X y) v = vary k X (y+v) := by
    simp [vary,smul_add,add_assoc]
  ext s
  simp only [answers,Finset.mem_filter,Finset.mem_univ,true_and,he]
  constructor
  · rintro ⟨v,h⟩
    exact ⟨y+v,h⟩
  rintro ⟨z,h⟩
  exact ⟨z-y,by simpa using h⟩

theorem enumerate (r : ℕ) (S : Finset (Secret k)) :
    ∃ L : Fin r → Secret k, S.card ≤ r → ∀ s ∈ S, ∃ i, L i = s := by
  by_cases h : S.card ≤ r
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card S ≤ Fintype.card (Fin r) by simpa using h)
    refine ⟨Function.extend e (fun a ↦ a.val) (fun _ _ ↦ false),fun _ s hs ↦ ?_⟩
    exact ⟨e ⟨s,hs⟩,e.injective.extend_apply _ _ _⟩
  exact ⟨fun _ _ ↦ false,fun he ↦ (h he).elim⟩

noncomputable def restrict (r : ℕ) : Algorithm k := fun T ↦
  if (answers k G (extract k T)).card ≤ r then G T else 0

theorem restricted_bound (hk : 3 ≤ k) (r : ℕ) :
    success k (restrict k G r) ≤ ((r:ℝ) * (1/2)^N + overhead M k) +
      ((1/2:ℝ)^k + (1/2:ℝ)^k) := by
  choose L hL using enumerate k r
  let F := fun i X ↦ L (answers k G X) i
  apply low_bound k F hk
  · intro i X y
    change L (answers k G (vary k X y)) i = _
    rw [answers_eq]
  intro X hv
  by_cases hc : (answers k G X).card ≤ r
  · have he : restrict k G r (table k X) = G (table k X) := by
      simp [restrict,extract_table,hc]
    rw [he] at hv
    unfold result
    rw [he]
    apply hL _ hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,0,?_⟩
    simpa [vary,result] using hv
  have hn := hv.1
  simp [restrict,extract_table,hc] at hn

theorem few_negligible (G : ∀ j, Algorithm j) :
    negligible (fun j ↦ ENNReal.ofReal (success j (restrict j (G j) (2^(dimension j-j))))) := by
  have h := DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add h native_overhead_negligible) (negligible_ofReal_add h h))
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  apply ENNReal.ofReal_le_ofReal
  refine (restricted_bound j (G j) hj _).trans_eq ?_
  have hn : j ≤ dimension j := by
    simp only [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]
    have := Nat.le_self_pow (by decide : 5 ≠ 0) (j+1)
    omega
  have he : (1/2:ℝ)^(dimension j) = (1/2:ℝ)^(dimension j-j) * (1/2:ℝ)^j := by
    rw [← pow_add,Nat.sub_add_cancel hn]
  rw [Nat.cast_pow,Nat.cast_ofNat,he,← mul_assoc,← mul_pow]
  unfold count
  norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
