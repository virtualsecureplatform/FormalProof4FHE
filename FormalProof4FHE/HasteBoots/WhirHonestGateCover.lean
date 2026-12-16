module
public import FormalProof4FHE.HasteBoots.WhirHonestGateTable

@[expose] public section
/-! Bound the reciprocal candidate set over finite recipe tables with arbitrary padding. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGateCover
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestPackageSampler (left right)
open WhirHonestQueryCover (cover common size least common_size included)
open WhirHonestProducerRisk (pool)
open WhirHonestPaddingCandidates (Pool positions)
open WhirHonestRetryRisk (risk)
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] (u : Fixed) (items : ι → InputPlan u) (route : Digest → ι)

def extras : Pool := univ.biUnion fun j => WhirHonestGuardRisk.pool (items j)

def candidates := common u ∪ extras u items

def padding (x : InputPlan u) := (positions (left x)).card + (positions (right x)).card

def capacity := size u + ∑ j, padding u (items j)

omit [Fintype ι] in
theorem item (j : ι) : pool (items j) = common u ∪ WhirHonestGuardRisk.pool (items j) := by
  unfold pool common
  rw [insert_union]

theorem upper : cover u (items ∘ route) ⊆ candidates u items := by
  apply (least ..).mpr
  intro r
  rw [Function.comp_apply,item]
  exact union_subset_union (Subset.refl _) (fun _ h => mem_biUnion.mpr ⟨_,mem_univ _,h⟩)

theorem tight (onto : Function.Surjective route) :
    cover u (items ∘ route) = candidates u items := by
  apply Subset.antisymm (upper u items route)
  intro x hx
  have all (j : ι) : common u ∪ WhirHonestGuardRisk.pool (items j) ⊆ cover u (items ∘ route) := by
    obtain ⟨r,rfl⟩ := onto j
    rw [← item]
    exact included u (items ∘ route) r
  rcases mem_union.mp hx with base|extra
  · exact all (route (fun _ => 0)) (mem_union.mpr (.inl base))
  · obtain ⟨j,_,h⟩ := mem_biUnion.mp extra
    exact all j (mem_union.mpr (.inr h))

theorem bound : (candidates u items).card ≤ capacity u items := by
  refine (card_union_le _ _).trans (Nat.add_le_add (common_size u) ?_)
  refine card_biUnion_le.trans (sum_le_sum ?_)
  intro j _
  exact (card_union_le _ _).trans (Nat.add_le_add (WhirHonestPaddingCandidates.count _) (WhirHonestPaddingCandidates.count _))

theorem numeric (n : ℕ) (le : n * capacity u items ≤ 2^127) :
    risk n 1 (cover u (items ∘ route)).card ≤ 1 / 2^128 := by
  apply WhirHonestGuardBudget.numeric
  rw [one_mul]
  exact (Nat.mul_le_mul_left n ((card_le_card (upper u items route)).trans (bound u items))).trans le

open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestQueryInputs (Inputs fixed plans)
open WhirHonestQueryBounds (failure sampling completion)
open WhirHonestFixedSampling (commands)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestEarlyRoots (Separate)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirHonestScalarLoss (loss)
open WhirGoldFour (K)

def rowTest := decide (∀ j, WhirHonestSeedRows.test u (items j) = true)

theorem complete (i : Inputs) (table : ι → InputPlan (fixed i))
    (same : plans i = table ∘ route)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields i.c.index i.c.k) (v : ℕ → K)
    (tries : 0 < i.c.attempts) (checked : WhirHonestCheckedRoutes.test i.c = true)
    (ok : rowTest (fixed i) table = true) (fuel : 0 < i.c.fuel)
    (grind : g = 17 ∨ g = 18) (first : FirstOnly l) (sep : Separate l)
    (le : commands l (fixed i) * capacity (fixed i) table ≤ 2^127) :
    law (failure i aux l fields v) ≤ 1 / 2^128 + (commands l (fixed i) : ENNReal) *
      loss i.c.fuel + WhirHonestAdaptiveRisk.risk aux l (fixed i) := by
  have rows (r : Digest) : WhirHonestSeedRows.test (fixed i) (plans i r) = true := by
    rw [same]
    unfold rowTest at ok
    exact (of_decide_eq_true ok) (route r)
  refine (completion i aux l fields v tries checked rows fuel grind first sep).trans
    (add_le_add ?_ le_rfl)
  unfold sampling
  rw [same]
  exact add_le_add (numeric (fixed i) table route _ le) le_rfl

open WhirHonestGateTable (Table design)
open WhirHonestGateInputs (build check)
open WhirPbsHonest (Wiring)

variable (t : Table ι) (wires : Digest → Wiring t.c.m t.claim.n)
    (ok : ∀ r, check (design t route wires) r = true)

def recipes (j : ι) : InputPlan (fixed (build (design t route wires) ok)) :=
  WhirHonestEncodedRecipe.recipe (t.seed j)

omit [Fintype ι] in
theorem routed : plans (build (design t route wires) ok) = recipes route t wires ok ∘ route :=
  rfl

private theorem alone (l : Layout) (i : WhirGroupSlots.Row) :
    (∀ j < (l.width i).val, l.order i j = i) ↔ (l.width i).val = 1 := by
  have pos := l.lt i
  constructor
  · intro all
    by_contra ne
    have a := l.atSlot i 0 (by omega)
    have b := l.atSlot i 1 (by omega)
    rw [all _ (by omega)] at a b
    omega
  · intro one j hj
    rw [show j = (l.slot i).val by omega,l.self]

theorem isolation (l : Layout) :
    FirstOnly l ∧ Separate l ↔ (l.width 0).val = 1 ∧ (l.width 3).val = 1 := by
  refine and_congr (alone l 0) ?_
  rw [← alone l 3]
  constructor
  · intro sep j hj
    by_contra ne
    obtain ⟨width,order⟩ := l.same 3 j hj
    exact sep _ ne _ (show (l.slot 3).val < (l.width (l.order 3 j)).val by
      rw [width]; exact l.lt 3) (by rw [order,l.self])
  · intro one i ne j hj eq
    obtain ⟨width,order⟩ := l.same i j hj
    rw [eq] at width order
    apply ne
    have eq' := one (l.slot i).val (by rw [width]; exact l.lt i)
    rwa [order,l.self] at eq'

def eligible (l : Layout) (g : ℕ) : Bool :=
  let u := fixed (build (design t route wires) ok)
  let table := recipes route t wires ok
  decide (0 < t.c.attempts ∧ WhirHonestCheckedRoutes.test t.c = true ∧
    rowTest u table = true ∧ 0 < t.c.fuel ∧ commands l u * capacity u table ≤ 2^127 ∧
    (g = 17 ∨ g = 18) ∧ (l.width 0).val = 1 ∧ (l.width 3).val = 1)

theorem tableCompletion {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields t.c.index t.c.k) (v : ℕ → K)
    (pass : eligible route t wires ok l g = true) :
    let i := build (design t route wires) ok
    law (failure i aux l fields v) ≤ 1 / 2^128 + (commands l (fixed i) : ENNReal) *
      loss i.c.fuel + WhirHonestAdaptiveRisk.risk aux l (fixed i) := by
  intro i
  simp only [eligible,decide_eq_true_eq] at pass
  obtain ⟨tries,checked,rows,fuel,le,grind,widths⟩ := pass
  obtain ⟨first,sep⟩ := (isolation l).mpr widths
  exact complete route i (recipes route t wires ok) (routed route t wires ok)
    aux l fields v tries checked rows fuel grind first sep le

end
end FormalProof4FHE.HasteBoots.WhirHonestGateCover
