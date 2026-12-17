import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileAdaptiveResidual

/-! # Transfer of arbitrary signed-solution events to fresh keys -/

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


local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)


local notation "read" => unpack g PP

/-- The two input transformations in the existing projected-search reduction. -/
def transport (a : Option (Fin N)) (i : Carry.IndexAt k) :=
  eraseMap k a ∘ Carry.edit k (Carry.roll k i)

variable (A : Secret k → View k → Prop)

def possible (v : View k) : Prop := ∃ y, SignedSIS.Solves k v y ∧ A (leg k y) v

noncomputable def chooseLeg (v : View k) : Secret k :=
  if h : possible k A v then leg k (Classical.choose h) else Swap.fallback k

theorem choice_valid (hk : 1 ≤ k) (v : View k) (h : possible k A v) :
    BinaryMatrix.Solution k v (chooseLeg k A v) := by
  rw [chooseLeg,dite_eq_left h]
  exact ⟨_,rfl,SignedSIS.extract k hk v _ (Classical.choose_spec h).1⟩

theorem choice_bound (G : View k → View k) :
    wins k (chooseLeg k A ∘ G) ≤
      (1/2:ℝ)^k + mass k (fun s X ↦ A s (G (save X))) := by
  have he : (𝔼 s : Secret k, if Swap.fallback k = s then (1:ℝ) else 0) ≤ (1/2:ℝ)^k := by
    have hl : k ≤ dimension k := le_trans (show k ≤ depth k by unfold depth scale; nlinarith)
      (depth_le k)
    refine le_trans ?_ (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl)
    rw [Fintype.expect_eq_sum_div_card]
    simp [Secret,Bits,one_div]
  refine le_trans ?_ (add_le_add he (le_refl (mass k (fun s X ↦ A s (G (save X))))))
  rw [mean_score,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    mass,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [score,chance,← RandomCheck.indicator,expectation_map]
  conv_rhs => lhs; rw [← expectation_const (fixedKey s) (if Swap.fallback k = s then (1:ℝ) else 0)]
  rw [← expectation_add]
  apply Span.mono_E
  intro X
  by_cases hs : chooseLeg k A (G (save X)) = s
  · have hh : Swap.fallback k = s ∨ A s (G (save X)) := by
      rw [← hs,chooseLeg]
      split
      next h => exact Or.inr (Classical.choose_spec h).2
      exact Or.inl rfl
    rcases hh with rfl | hp
    · simp [hs]
      split <;> norm_num
    simp [hs,hp]
    split <;> norm_num
  simp [hs]
  split_ifs <;> norm_num


/-- No efficiency or uniqueness condition is imposed on the witness or on the event. -/
theorem possible_transfer (T : ∀ j, Secret j → View j → Prop)
    (h : ∀ (a : ∀ j, Option (Fin (dimension j))) (i : ∀ j, Carry.IndexAt j),
      negligible (fun j ↦ ENNReal.ofReal (mass j (fun s X ↦
        T j s (transport j (a j) (i j) (storeTranscript (native j) (p := publicSamples j) X)))))) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (possible j (T j)))) := by
  let F := fun j ↦ chooseLeg j (T j)
  refine negligible_of_eventuallyLE ?_
    (show negligible (fun j ↦ ENNReal.ofReal (BinaryMatrix.success j (F j))) from ?_)
  · filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    apply ENNReal.ofReal_le_ofReal
    refine Finset.expect_le_expect fun _ _ ↦ Finset.expect_le_expect fun _ _ ↦
      Trace.mono j fun x ↦ ?_
    unfold BinaryMatrix.hit F
    split
    next h => rw [ite_eq_left (choice_valid j _ hj _ h)]
    split <;> norm_num
  apply (BinaryMatrix.equivalent F).mp
  apply (Relation.equivalent F).mp
  apply (Planted.equivalent F).mp
  choose a ha using fun j ↦ Homogeneous.backward j (F j)
  let G := fun j ↦ Homogeneous.erase j (F j) (a j)
  choose i hi using fun j ↦ Equation.choose_reverse j (G j)
  let H := fun j ↦ Equation.reverse j (G j) (i j)
  have he : negligible (fun j ↦ ENNReal.ofReal (wins j (H j))) := by
    refine negligible_of_le ?_ (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible (h a i))
    intro j
    apply ENNReal.ofReal_le_ofReal
    simp only [H,G,Equation.reverse,erased,F]
    exact choice_bound j _ (transport j (a j) (i j))
  refine Homogeneous.Gates.transfer (h := fun j ↦ Equation.success j (G j)) ?_ ha
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul he (Tangent.Clique.Direct.Flip.Original.size+2))
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp only [Polynomial.eval_add,Polynomial.eval_ofNat,size_eq,Nat.cast_add,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (hi j hj)


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
