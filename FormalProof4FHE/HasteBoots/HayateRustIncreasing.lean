module
public import FormalProof4FHE.HasteBoots.HayateRustEnvelope

@[expose] public section
/-!
# Removing the common deadline from verifier executions

Increasing events with finite read witnesses remain finitely witnessed
after taking their union. Monotone convergence of their projected masses
charges the same error once for all stopping times.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustIncreasing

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
variable {m l : ℕ} {B : Type} {e : ℕ → Event m B}
def stops (e : ℕ → Event m B) : Event m B := fun w x => ∃ j, e j w x

variable (finiteRead : ∀ i x, Witness m (fun w => e i w x))
    (grows : ∀ {i j}, i ≤ j → ∀ w x, e i w x → e j w x)

include finiteRead in
theorem witnessed : ∀ x, Witness m (fun w => stops e w x) := by
  rintro x w ⟨i,h⟩
  obtain ⟨k,same⟩ := finiteRead i x w h
  exact ⟨k,fun y eq => ⟨i,same y eq⟩⟩

variable [Fintype B] [DecidableEq B] {p : Circuit m l B} {q : ℕ} {ε : ℝ}

omit [DecidableEq B] in
include grows in
theorem eventual (w : World) : ∀ᶠ i in atTop, e i w = stops e w := by
  suffices ∀ᶠ i : ℕ in atTop, ∀ x, e i w x ↔ stops e w x by
    exact this.mono fun _ h => funext fun x => propext (h x)
  rw [eventually_all]
  intro x
  by_cases ok : stops e w x
  · obtain ⟨i,hi⟩ := ok
    exact (eventually_ge_atTop i).mono fun j h =>
      ⟨fun y => ⟨j,y⟩,fun _ => grows h w x hi⟩
  · exact Eventually.of_forall fun i => ⟨fun h => ⟨i,h⟩,fun h => (ok h).elim⟩
include finiteRead grows in
theorem bounded (each : ∀ i, Bounded p q ε (e i)) : Bounded p q ε (stops e) := by
  have finite := witnessed finiteRead
  have all := HayateFiniteRead.integrable p q (stops e) finite
  have integrable := fun i => HayateFiniteRead.integrable p q (e i) (finiteRead i)
  have conv : Tendsto (fun i => ∫ w, cost p q (e i) w ∂law) atTop
      (𝓝 (∫ w, cost p q (stops e) w ∂law)) := by
    refine tendsto_integral_of_dominated_convergence (cost p q (stops e))
      (fun i => (integrable i).aestronglyMeasurable) all ?_ ?_
    · intro i
      refine Eventually.of_forall fun w => ?_
      have pos : 0 ≤ cost p q (e i) w := HayateWave.nonneg _
      rw [Real.norm_of_nonneg pos]
      exact HayateWave.mono (fun x h => (show stops e w x from ⟨i,h⟩)) _
    · refine Eventually.of_forall fun w => ?_
      apply tendsto_const_nhds.congr'
      filter_upwards [eventual grows w] with i eq
      simp only [cost,eq]
  exact ⟨stops e,fun _ _ h => h,finite,le_of_tendsto conv
    (Eventually.of_forall fun i => (each i).probability (integrable i))⟩
end
end FormalProof4FHE.HasteBoots.HayateRustIncreasing
