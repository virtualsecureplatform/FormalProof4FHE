import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileRateBound

/-! # A bound simultaneous over all short solutions of the planted matrix -/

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

open Correction.Affine.Digits.Relation (instanceView)
local notation "read" => unpack g PP
variable (τ : Tags k) (u : Readers k) (m : ℕ)

def leg (y : SignedSIS.Index k → ℤ) : Secret k :=
  SignedSIS.project k y ∘ Sum.inl

def predictable (v : View k) : Prop :=
  ∃ y, SignedSIS.Solves k v y ∧ Frequent k τ u m (leg k y) (read v)

noncomputable def witness (v : View k) : Secret k :=
  if h : predictable k τ u m v then leg k (Classical.choose h) else Swap.fallback k

theorem witness_explained : Explains k (witness k τ u m) τ u m := by
  intro X
  unfold witness
  split
  next h =>
    right
    simpa only [unpack,readView_storeTranscript] using (Classical.choose_spec h).2
  exact Or.inl rfl

theorem witness_valid (hk : 1 ≤ k) (v : View k) (h : predictable k τ u m v) :
    BinaryMatrix.Solution k v (witness k τ u m v) := by
  rw [witness,dite_eq_left h]
  have he := SignedSIS.extract k hk v _ (Classical.choose_spec h).1
  exact ⟨_,rfl,he⟩

noncomputable def plantedMass (A : View k → Prop) :=
  Fibers.conditioned k (fun s B ↦ Conditional.mean k
    (fun x ↦ if A (instanceView k s B x) then (1:ℝ) else 0))

theorem predictable_bound (hk : 1 ≤ k) :
    plantedMass k (predictable k τ u m) ≤ BinaryMatrix.success k (witness k τ u m) := by
  refine Finset.expect_le_expect fun B _ ↦ Finset.expect_le_expect fun s _ ↦
    Trace.mono k fun x ↦ ?_
  unfold BinaryMatrix.hit
  split
  next h => rw [ite_eq_left (witness_valid k τ u m hk _ h)]
  split <;> norm_num

theorem predictable_secure (hl : Hard depth) (B P : Polynomial ℕ)
    (T : ∀ j, Tags j) (U : ∀ j, Readers j)
    (ht : ∀ j i, BalancedTag (T j i)) (hu : ∀ j i, Reads j (U j i) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j
      (predictable j (T j) (U j) (P.eval j)))) := by
  refine negligible_of_eventuallyLE ?_ (projected_rate B P _ T U ht hu
    (fun j ↦ witness_explained j _ _ _) hl)
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  exact ENNReal.ofReal_le_ofReal (predictable_bound j _ _ _ hj)

theorem certified_frequent (c : ℕ) (s : Secret k) (X : Batch k)
    (h : certifiedTag k τ u c s X) :
    Frequent k τ u (((Polynomial.X+1)^c : Polynomial ℕ).eval k) s X := by
  let m := ((Polynomial.X+1)^c : Polynomial ℕ).eval k
  have hp : 0 ≤ 𝔼 a, if someTag k τ u a s X then (1:ℝ) else 0 := by
    apply Finset.expect_nonneg
    intro a _
    split <;> norm_num
  obtain ⟨T,i,U,hc,hu,ht⟩ := h
  have hh : 2^U.card ≤ m := (Nat.pow_le_pow_right (by decide) hu).trans (cost k c)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (by exact_mod_cast hh :
    (2:ℝ)^U.card ≤ (m:ℝ)) hp)
  apply guess_bound k U s
  intro a ha
  refine ⟨i,ht _ rfl ?_⟩
  intro j hj
  simp only [revise,Pi.sub_apply,preserve k T i U hc a _ ha j hj,sub_zero]

theorem certified_solution_secure (hl : Hard depth) (B : Polynomial ℕ) (c : ℕ)
    (T : ∀ j, Tags j) (U : ∀ j, Readers j)
    (ht : ∀ j i, BalancedTag (T j i)) (hu : ∀ j i, Reads j (U j i) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (fun v ↦
      ∃ y, SignedSIS.Solves j v y ∧ certifiedTag j (T j) (U j) c (leg j y)
        (unpack (native j) (publicSamples j) v)))) := by
  refine negligible_of_le ?_ (predictable_secure hl B ((Polynomial.X+1)^c) T U ht hu)
  intro j
  apply ENNReal.ofReal_le_ofReal
  refine Finset.expect_le_expect fun A _ ↦ Finset.expect_le_expect fun s _ ↦
    Trace.mono j fun x ↦ ?_
  split
  next h =>
    obtain ⟨y,hy,hc⟩ := h
    split
    · exact le_rfl
    next hn => exact False.elim (hn ⟨y,hy,certified_frequent j _ _ _ _ _ hc⟩)
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
