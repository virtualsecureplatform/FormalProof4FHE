import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileLocalSecurity

/-! # Prediction of balanced words on a corrected view -/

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


local notation "H" => HalfAt r k
local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost sum_expect)

def BalancedTag {n m : ℕ} (τ : Bits n → Bits m) : Prop :=
  ∀ S : Finset (Fin m), S.Nonempty → (𝔼 s, character S (τ s)) = 0

theorem select_balanced {n m : ℕ} (ι : Fin m ↪ Fin n) :
    BalancedTag (fun s i ↦ s (ι i)) := by
  intro S hs
  simpa only [character,Finset.prod_map] using balanced_character (show (S.map ι).Nonempty from hs.map)

theorem character_sum {n : ℕ} (s t : Bits n) [Decidable (s = t)] :
    (∑ S : Finset (Fin n), character S s * character S t) =
      (2:ℝ)^n * (if s = t then 1 else 0) := by
  simp only [character,← Finset.prod_mul_distrib]
  rw [← Finset.powerset_univ,← Finset.prod_one_add]
  by_cases h : s = t
  · subst t
    have hu (i : Fin n) : 1 + sign (s i) * sign (s i) = 2 := by
      cases s i <;> norm_num [sign]
    simp [hu]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h,mul_zero]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases hs : s i <;> cases ht : t i <;> simp_all [sign]

theorem predict_bound {X : Type} [Fintype X] (p : ProbComp X) (s t : X → Bits k) [∀ x, Decidable (s x = t x)]
    {δ : ℝ} (hd : 0 ≤ δ)
    (hb : ∀ S : Finset (Fin k), S.Nonempty →
      expectation p (fun x ↦ character S (s x) * character S (t x)) ≤ δ) :
    expectation p (fun x ↦ if s x = t x then (1:ℝ) else 0) ≤ (1/2:ℝ)^k + δ := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^k)
  rw [← expectation_const_mul]
  simp_rw [← character_sum]
  rw [sum_expect p (fun x S ↦ character S (s x) * character S (t x))]
  refine (Finset.sum_le_sum («g» := fun S ↦ (if S = ∅ then (1:ℝ) else 0) + δ) ?_).trans ?_
  · intro S _
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simpa [character,expectation_const] using hd
    simpa [hs.ne_empty] using hb S hs
  simp [Finset.sum_add_distrib,Fintype.card_finset,mul_add]

local notation "D" => depth k
abbrev Reader := View k → Bits k
abbrev Tag := Bits (depth k) → Bits k

def Reads (u : Reader k) (b : ℕ) : Prop :=
  ∀ i, Builds (Circuit.wires k) {fun v ↦ u v i} b

def matchesTag (E : LayoutAt depth k) (a : Secret k) (τ : Tag k) (u : Reader k)
    (s : Secret k) (X : Batch k) : Prop :=
  τ (hiddenBits k E s) = u (save (revise k E a s X))

theorem tag_uniform (hl : Hard depth) (B : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, (∀ j, 0 ≤ δ j) ∧ negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      ∀ j (E : LayoutAt depth j) a (τ : Tag j) (u : Reader j),
        BalancedTag τ → Reads j u (B.eval j) →
        mass j (matchesTag j E a τ u) ≤ (1/2:ℝ)^j + δ j := by
  let P := Polynomial.X*(B+1)
  obtain ⟨ε,hε,hu⟩ := uniform_menu P 1 hl
  refine ⟨fun j ↦ max 0 (2*(ε j + ε j)),fun _ ↦ le_max_left _ _,?_,?_⟩
  · refine negligible_of_le ?_ (scaled 2 (negligible_ofReal_add hε hε))
    intro j
    simp [ENNReal.ofReal_max]
  intro j E a τ u ht hr
  have he : mass j (matchesTag j E a τ u) =
      expectation (freshJoint j) (fun x ↦ if matchesTag j E a τ u x.1 x.2 then (1:ℝ) else 0) := by
    simp only [freshJoint,Span.bind_E,expectation_pure,mass]
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [he]
  apply @predict_bound j _ _ (freshJoint j) (fun x ↦ τ (hiddenBits j E x.1))
    (fun x ↦ u (storeTranscript (native j) (n := dimension j) (p := publicSamples j)
      (revise j E a x.1 x.2))) (fun x ↦ Classical.propDecidable (matchesTag j E a τ u x.1 x.2)) _ (le_max_left _ _)
  intro S hs
  obtain ⟨v,hg,hv⟩ := signed_prod j S (B.eval j) (fun i X ↦ sign
    (u (storeTranscript (native j) (n := dimension j) (p := publicSamples j) X) i))
    (fun i ↦ ⟨_,hr i,fun _ ↦ rfl⟩)
  have hd : Within P j (fun x ↦ pure (v x)) := by
    apply point_mix
    simp only [P,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    exact hg.budget (Nat.mul_le_mul_right _ (by simpa using S.card_le_univ))
  refine (le_abs_self _).trans (le_trans ?_ (le_max_right _ _))
  simp only [character,hv]
  exact correlation j E v (fun Z t ↦ hu j _ hd E (fun _ ↦ Z) (fun _ ↦ t)
    (fun _ ↦ ⟨0,by simp⟩)) a (fun s ↦ character S (τ s)) (fun _ ↦ abs_character _ _) (ht S hs)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
