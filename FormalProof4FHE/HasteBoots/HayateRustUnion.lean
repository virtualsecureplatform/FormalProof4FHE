module
public import FormalProof4FHE.HasteBoots.HayateRustEnvelope
public import FormalProof4FHE.HasteBoots.HayateConcrete

@[expose] public section
/-!
# One exception for all accepted statement sizes
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUnion

open InputIndexedOracle (World law)
open HayateFiniteRead (Witness cost)
open HayateLong (Circuit)
open HayateRustEnvelope (Event Bounded)
open HayateWave (mass cut)
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000
variable {m l : ℕ} {B : Type}
variable {J : Type} [Fintype J] [Fintype B] [DecidableEq B]
    {p : Circuit m l B} {q : ℕ} {ε : ℝ} {e : J → Event m B}

/-- The branch may be chosen using the oracle. Existence of a witness is enough. -/
theorem union (each : ∀ j, Bounded p q ε (e j)) :
    Bounded p q (Fintype.card J * ε) (fun w x => ∃ j, e j w x) := by
  unfold Bounded at each
  choose f covers finiteRead bound using each
  let event : Event m B := fun w x => ∃ j, f j w x
  have witnessed : ∀ x, Witness m (fun w => event w x) := by
    rintro x w ⟨j,h⟩
    obtain ⟨k,same⟩ := finiteRead j x w h
    exact ⟨k,fun y eq => ⟨j,same y eq⟩⟩
  refine ⟨event,?_,witnessed,?_⟩
  · rintro w x ⟨j,h⟩
    exact ⟨j,covers j w x h⟩
  have ok := fun j => HayateFiniteRead.integrable p q (f j) (finiteRead j)
  calc
    _ ≤ ∫ w, ∑ j, cost p q (f j) w ∂law := by
      refine integral_mono (HayateFiniteRead.integrable _ _ _ witnessed)
        (integrable_finsetSum _ (fun j _ => ok j)) ?_
      exact fun w => HayateWave.union (fun j => f j w) _
    _ = ∑ j, ∫ w, cost p q (f j) w ∂law :=
      integral_finsetSum _ (fun j _ => ok j)
    _ ≤ ∑ _ : J, ε := Finset.sum_le_sum (fun j _ => bound j)
    _ = _ := by simp

/-- Protocol 16 or 17 and one of the 1024 nonempty sizes. -/
abbrev Index := Bool × Fin 1024

def version (j : Index) : HayateLocations.Version := if j.1 then .prefixed else .fused
def gates (j : Index) := j.2.val + 1

theorem locate (v : HayateLocations.Version) (k : ℕ) (pos : 1 ≤ k) (le : k ≤ 1024) :
    ∃ j, version j = v ∧ gates j = k := by
  have ok : k-1 < 1024 := by omega
  have eq : k-1+1 = k := by omega
  cases v
  · exact ⟨(false,⟨k-1,ok⟩),rfl,eq⟩
  · exact ⟨(true,⟨k-1,ok⟩),rfl,eq⟩

theorem sizes {calls : ℕ} (hq : q ≤ 2^60) (hc : calls ≤ 2^40) :
    (Fintype.card Index : ℝ) * HayateConcrete.error q calls ≤ 1/2^128 := by
  have h := (HayateConcrete.monotone hq hc).trans HayateConcrete.sampleBudgets.2.2
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
  norm_num [Index,Fintype.card_prod]

end
end FormalProof4FHE.HasteBoots.HayateRustUnion
