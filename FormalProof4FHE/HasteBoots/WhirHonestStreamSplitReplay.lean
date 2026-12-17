module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSplitLaw
import all FormalProof4FHE.HasteBoots.WhirHonestStreamExposure

@[expose] public section
/-! Charge reuse of the projected preparation bytes on the audit chosen in the same world. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSplitReplay
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirHonestAdaptivePlan (value cost result)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path member on_path)
open WhirLogSelection (Trace seen record chosen fixed)
open WhirAuxFinish (cell)
open WhirPreludeCases (logs tape)
open WhirHonestStreamDomain (name)
open WhirSharedMachine (shared)
open scoped Classical
noncomputable section

open WhirHonestStreamSplitMass (masked visible overlap independent bound)
open WhirHonestStreamSplitLaw (paths budget price)
open WhirHonestStreamExposure (part)

variable {X Y : Type} (keep : Input → Prop) (p : Program X) (ok : Trace → Prop)
    (q : X → Program Y) (bad : X → Set World)
    (stable : ∀ x w v, path (q x) w = path (q x) v → w ∈ bad x → v ∈ bad x)
    (k : ℕ)

def reused (l : Trace) (x : X) : Set World := {w |
  w ∈ bad x ∧ overlap keep l (path (q x) w) ≤ k}

include stable in
theorem replay (l : Trace) (x : X) :
    law (cell l ∩ reused keep q bad k l x) ≤
      256^k * (law (masked keep l) * law (visible keep l ∩ bad x)) := by
  rw [part (q x),part (q x) (visible keep l ∩ bad x),Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro r hr
  rcases Set.eq_empty_or_nonempty (cell r ∩ (cell l ∩ reused keep q bad k l x)) with h|⟨w,mem,_,yes,le⟩
  · rw [h,measure_empty]
    exact zero_le
  have eq := (on_path _ r hr w).mp mem
  rw [eq] at le
  refine le_trans (measure_mono (t := cell l ∩ cell r) (fun _ h => ⟨h.2.1,h.1⟩)) ?_
  refine (bound keep l r k le).trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (measure_mono ?_)))
  exact fun v h => ⟨h.2,h.1,stable x w v (eq.trans ((on_path _ r hr v).mp h.2).symm) yes⟩

def actual : Set World := {w | ok (path p w) ∧
  w ∈ reused keep q bad k (path p w) (value p w)}

include stable in
theorem transfer :
    law (actual keep p ok q bad k) ≤ 256^k * budget keep p ok bad := by
  let e := fun l => cell l ∩ reused keep q bad k l (chosen p l)
  unfold budget
  rw [Finset.mul_sum]
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le (paths p ok) e).trans
    (Finset.sum_le_sum (fun l _ => replay keep q bad stable k l (chosen p l))))
  rintro w ⟨okW,h⟩
  refine Set.mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨member p w,okW⟩,
    (on_path _ _ (member p w) w).mpr rfl,?_⟩
  rw [WhirLifetimeSearch.value]
  exact h

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSplitReplay
