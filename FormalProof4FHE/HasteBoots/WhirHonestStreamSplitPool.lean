module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSplitForce
import all FormalProof4FHE.HasteBoots.WhirHonestStreamExposure

@[expose] public section
/-! Pool all choices with the same failing audit transcript. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSplitPool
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

open WhirHonestStreamSplitLaw (budget paths price)
open WhirHonestStreamSplitForce (partialTape partialPair)
open WhirHonestStreamSplitMass (visible independent masked)
open WhirSelectionBias (force pair)
open WhirHonestStreamExposure (part)

variable {X Y : Type} (keep : Input → Prop) (p : Program X) (ok : Trace → Prop)
    (q : X → Program Y) (bad : X → Set World)
    (stable : ∀ x w v, path (q x) w = path (q x) v → w ∈ bad x → v ∈ bad x)

def failures (x : X) := (logs (record (q x))).filter (fun r => tape r ∈ bad x)

def possible := (paths p ok).biUnion (fun l => failures q bad (chosen p l))

def group (r : Trace) := (paths p ok).filter (fun l => r ∈ failures q bad (chosen p l))

theorem regroup (f : Trace → Trace → ENNReal) :
    (∑ l ∈ paths p ok, ∑ r ∈ failures q bad (chosen p l), f l r) =
      ∑ r ∈ possible p ok q bad, ∑ l ∈ group p ok q bad r, f l r := by
  simp only [group,Finset.sum_filter]
  rw [Finset.sum_comm (s := possible p ok q bad)]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [← Finset.sum_filter]
  have eq : (possible p ok q bad).filter (fun r => r ∈ failures q bad (chosen p l)) =
      failures q bad (chosen p l) := by
    ext r
    exact Finset.mem_filter.trans (and_iff_right_of_imp fun hr =>
      Finset.mem_biUnion.mpr ⟨l,hl,hr⟩)
  rw [eq]

include stable in
theorem splitLoss (e : Set World) (x : X) :
    law (e ∩ bad x) = ∑ r ∈ failures q bad x, law (e ∩ cell r) := by
  rw [part (q x),failures,Finset.sum_filter]
  refine Finset.sum_congr rfl fun r hr => ?_
  have base := (on_path (q x) r hr (tape r)).mp (fun _ _ => rfl)
  split
  next yes =>
    congr 1
    ext w
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,
      stable x _ w (base.trans ((on_path _ _ hr w).mp h.2).symm) yes⟩⟩
  next no =>
    have e0 : cell r ∩ (e ∩ bad x) = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨w,m,_,h⟩
      exact no (stable x w _ (((on_path _ _ hr w).mp m).trans base.symm) h)
    rw [e0,measure_empty]

def weight (impose : Trace → World → World) (r : Trace) :=
  ∑ l ∈ group p ok q bad r, law (impose r ⁻¹' cell l)

include stable in
theorem reference :
    budget keep p ok bad =
      ∑ r ∈ possible p ok q bad, weight p ok q bad (partialTape keep) r * law (cell r) := by
  simp only [weight,Finset.sum_mul,← partialPair]
  rw [← regroup p ok q bad (independent keep)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [price,splitLoss q bad stable,Finset.mul_sum]
  rfl

include stable in
theorem original :
    law {w | ok (path p w) ∧ w ∈ bad (value p w)} =
      ∑ r ∈ possible p ok q bad, weight p ok q bad force r * law (cell r) := by
  simp only [weight,Finset.sum_mul,← pair]
  rw [← regroup p ok q bad (fun l r => law (cell l ∩ cell r))]
  simp only [← splitLoss q bad stable]
  rw [part p,paths,Finset.sum_filter]
  refine Finset.sum_congr rfl fun l hl => ?_
  split
  next yes =>
    congr 1
    ext w
    apply and_congr_right
    intro m
    change (ok (path p w) ∧ w ∈ bad (run p (shared w)).run.1) ↔ _
    rw [(on_path p l hl w).mp m]
    rw [fixed p l hl w m]
    exact and_iff_right yes
  next no =>
    have e0 : cell l ∩ {w | ok (path p w) ∧ w ∈ bad (value p w)} = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨w,m,h,_⟩
      exact no (((on_path p l hl w).mp m) ▸ h)
    rw [e0,measure_empty]

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSplitPool
