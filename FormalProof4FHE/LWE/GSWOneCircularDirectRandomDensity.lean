import FormalProof4FHE.LWE.GSWOneCircularDirectRandomOverlap

/-! # Second moment after pinning a random set of diagonal entries -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared.Random
open GSWSampling GSWSelfKey Prediction Restriction Interaction Extrapolate BinaryGuessCheck

variable {n d m : ℕ} (h : d ≤ n) (s : Bits n)

def fixSet (S : Groups d) (r : Tape n) : Tape n :=
  fun v i ↦ if i = v ∧ v ∈ S.map (Fin.castLEEmb h) then s v else r v i

def agrees (S : Groups d) (r : Tape n) : Prop :=
  ∀ i ∈ S, r (i.castLE h) (i.castLE h) = s (i.castLE h)

instance (S : Groups d) (r : Tape n) : Decidable (agrees h s S r) := by
  unfold agrees
  infer_instance

def density (S : Groups d) (r : Tape n) : ℝ :=
  if agrees h s S r then 2^S.card else 0

theorem density_product (S T : Groups d) (r : Tape n) :
    density h s S r * density h s T r =
      2^(S ∩ T).card * density h s (S ∪ T) r := by
  have he : agrees h s (S ∪ T) r ↔ agrees h s S r ∧ agrees h s T r := by
    simp only [agrees, Finset.mem_union]
    grind
  unfold density
  simp only [he]
  by_cases hs : agrees h s S r <;> by_cases ht : agrees h s T r <;> simp [hs, ht]
  rw [← pow_add, ← pow_add, add_comm (S ∩ T).card, Finset.card_union_add_card_inter]

theorem pin_one (i : Fin n) (f : Tape n → ℝ) :
    (𝔼 r, (if r i i = s i then (2:ℝ) else 0) * f r) =
      𝔼 r, f (force i (s i) r) := by
  have ht := Original.average i (fun r ↦ (if r i i = s i then (2:ℝ) else 0) * f r)
  cases hb : s i <;> simp only [hb, show ∀ b r, force i b r i i = b by simp [force],
    Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, zero_mul,
    Finset.expect_const Finset.univ_nonempty, add_zero, zero_add, ← Finset.mul_expect] at ht <;>
    linarith

theorem integrate (S : Groups d) (f : Tape n → ℝ) :
    (𝔼 r, density h s S r * f r) = 𝔼 r, f (fixSet h s S r) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have hz (r : Tape n) : fixSet h s ∅ r = r := by funext v i; simp [fixSet]
    simp [density, agrees, hz]
  | @insert i S hi ih =>
    let v := i.castLE h
    have ha (r : Tape n) : density h s (insert i S) r =
        (if r v v = s v then (2:ℝ) else 0) * density h s S r := by
      have he : agrees h s (insert i S) r ↔ r v v = s v ∧ agrees h s S r := by
        simp [agrees, v]
      unfold density
      simp only [he, Finset.card_insert_of_notMem hi, pow_succ']
      split_ifs <;> grind
    have hb (r : Tape n) : density h s S (force v (s v) r) = density h s S r := by
      have he : agrees h s S (force v (s v) r) ↔ agrees h s S r := by
        unfold agrees
        refine forall_congr' fun u ↦ forall_congr' fun hu ↦ ?_
        have hv : u.castLE h ≠ v := fun eq ↦ hi ((Fin.castLE_injective h eq) ▸ hu)
        simp [force, hv]
      simp only [density, he]
    have hc (r : Tape n) : force v (s v) (fixSet h s S r) = fixSet h s (insert i S) r := by
      funext u j
      simp only [fixSet, force, Finset.map_insert, Finset.mem_insert, Fin.coe_castLEEmb, v]
      split_ifs <;> grind
    simp_rw [ha, mul_assoc]
    rw [pin_one s v (fun r ↦ density h s S r * f r)]
    simp_rw [hb]
    rw [ih (fun r ↦ f (force v (s v) r))]
    simp_rw [hc]

theorem gram (S T : Groups d) :
    (𝔼 r, density h s S r * density h s T r) = 2^(S ∩ T).card := by
  have he := integrate h s (S ∪ T) (fun _ ↦ 1)
  simp only [mul_one, Finset.expect_const Finset.univ_nonempty] at he
  simp_rw [density_product, ← Finset.mul_expect, he, mul_one]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared.Random
