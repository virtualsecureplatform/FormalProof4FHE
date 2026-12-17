module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeFreeze
public import FormalProof4FHE.HasteBoots.WhirHonestNativeBounds

@[expose] public section
/-! Extract a fixed arithmetic witness from a precomputation sample and bound the preprocessing failure. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeSample
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestNativeFreeze (Witness fromWriter)
open WhirHonestStreamDesign (Request)
open WhirHonestCompleteCollect (base sampled picked)
open WhirHonestCompleteIssue (Static job assignment recipe)
open WhirHonestQueryInputs (fixed plans sources)
open WhirHonestCompleteJoint (Range sample numeric)
open WhirHonestCompleteSize (config calibrated)
open WhirHonestNativeBounds (Shape limits fits)
open WhirHonestNativePublic (Trusted plan)
open WhirHonestLayout (standalone)
open WhirHonestPackageRun (InputPlan)
open NativeRootMessage (Digest)
open WhirPbsRows (Ciphertext)
noncomputable section

variable (r : Request) (ok : r.table.ready = true) (w : World)

open WhirHonestCompleteInstalled (target selected)

private theorem packed {S R : Type} {q e : ℕ} (aux : WhirOodBinding.Auxiliary S R q e)
    (l : WhirHonestLayout.Layout) (u : WhirFixedAssignment.Fixed)
    (j : WhirHonestQuerySchedule.Job u)
    (h : ∃ m n, WhirHonestCompiledWriter.Valid (target aux l u w j) (selected u w j) w aux l j.h m n) :
    Nonempty (Witness (WhirHonestQuerySelector.installed aux l u w j)) :=
  fromWriter (target aux l u w j) (selected u w j) w aux l j.h h

set_option maxHeartbeats 800000 in
theorem produce (pre : Static r ok) (hit : sampled r ok w) :
    Nonempty (Witness (picked r ok w)) := by
  let i := base r ok
  have built := WhirHonestCompleteInstalled.valid r.advice.aux r.layout (fixed i) w (plans i)
    (job r ok w) pre.attempts pre.route (sources i) pre.stable pre.result pre.first pre.sep r.fields hit
  exact packed w r.advice.aux r.layout (fixed i) (job r ok w) built

theorem existsGood (P : World → Prop) (bound : law {u | ¬ P u} ≤ 1 / 2^128) :
    ∃ u, P u := by
  by_contra! no
  have eq : {u | ¬ P u} = Set.univ := Set.eq_univ_of_forall no
  rw [eq,measure_univ] at bound
  norm_num at bound

variable (t : Trusted) (x y : Ciphertext 728)
    {ι : Type} [Fintype ι] (items : ι → InputPlan (fixed (base r ok))) (route : Digest → ι)

def publicPlan := plan t (config r ok) x y (base r ok).aux

theorem setup (h : Shape r ok) (n : Fintype.card ι ≤ 2^22)
    (same : plans (base r ok) = items ∘ route) :
    Range (publicPlan r ok t x y) r ok standalone :=
  calibrated r ok items route (publicPlan r ok t x y) (limits r ok h) rfl
    (show 9 ≤ (config r ok).fuel from h.fuel.ge) (h.dim.trans (by decide)) same
    (fits r ok items n h)

variable (p : WhirHonestDecoderPublic.Plan)

theorem failure (h : Range p r ok standalone) :
    law {u | ¬ sampled r ok u} ≤ 1 / 2^128 :=
  (sample p r ok standalone h).trans ((le_add_right le_rfl).trans (numeric p r ok standalone h))

theorem available (h : Range p r ok standalone) (pre : Static r ok) :
    ∃ u, sampled r ok u ∧ Nonempty (Witness (picked r ok u)) := by
  obtain ⟨u,hit⟩ := existsGood (sampled r ok) (failure r ok p h)
  exact ⟨u,hit,produce r ok u pre hit⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeSample
