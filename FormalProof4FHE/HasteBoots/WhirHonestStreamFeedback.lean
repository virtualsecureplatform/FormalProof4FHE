module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSearch
public import FormalProof4FHE.HasteBoots.WhirHonestStreamPrelude

@[expose] public section
/-! Charge adaptive root passes and allow unrestricted oracle feedback before the final request. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamFeedback
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirHonestStreamProfile (Profile profile window size)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamRouting (program room budgeted)
open WhirHonestStreamPrice (cap)
open WhirHonestWidePrice (ceiling)
open WhirHonestStreamCache (keys)
open WhirHonestNonceScope (Guarded)
open WhirHonestAdaptivePlan (value result)
open WhirHonestSelectedVerifier (incorrect)
open WhirAcceptTransfer (event)
open WhirLifetimeSearch (path member)
open WhirLogSelection (record chosen)
open WhirPreludeCases (logs)
open scoped Classical
noncomputable section
open WhirHonestStreamPrelude (Plan run guard)
open WhirHonestStreamSearch (candidates count observed cost small large)
open WhirHonestStreamMenus (perProfile rate streams)

variable {X Y : Type} (p : Program X) (route : X → Request)

theorem standard (t : Plan Y 2048) :
    law (event (program p route) incorrect) ≤
      count (run t) (candidates p route (run t)) * (1 / 2^81) := by
  refine (observed p route _ (guard t)).trans ?_
  exact le_of_eq (small _ _ (cost (run t) _ (WhirHonestStreamPrelude.streams t)))

theorem extended (t : Plan Y (2^29)) :
    law (event (program p route) incorrect) ≤
      count (run t) (candidates p route (run t)) * (3 / 2^81) :=
  (observed p route _ (guard t)).trans
    (large _ _ (cost (run t) _ (WhirHonestStreamPrelude.streams t)))

variable {I : Type} (t : Plan Y 2048) (probe : Y → Program I) (menu : Y → I → Request)

def feedback := OracleProgram.bind (run t) fun y => program (probe y) (menu y)

theorem search [Fintype I] (r : I → Profile)
    (fixed : ∀ y i, profile (menu y i).table.design.c = r i) :
    law (event (feedback t probe menu) incorrect) ≤ Fintype.card I * (1 / 2^81) := by
  let e := fun i => event (program (run t) (fun y => menu y i)) incorrect
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le Finset.univ e).trans ?_)
  · rintro w ⟨f,h,no⟩
    change value (feedback t probe menu) w = some f at h
    rw [feedback,result,program,result] at h
    refine Set.mem_iUnion₂.mpr ⟨value (probe (value (run t) w)) w,Finset.mem_univ _,f,?_,no⟩
    change value (program (run t) _) w = some f
    rw [program,result]
    exact h
  have bound (i : I) : law (e i) ≤ 1 / 2^81 :=
    WhirHonestStreamPrelude.output t (fun y => menu y i) (r i) fun y => fixed y i
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)

theorem binary (ask : Y → Program Bool) (pair : Y → Bool → Request) (r : Bool → Profile)
    (fixed : ∀ y i, profile (pair y i).table.design.c = r i) :
    law (event (feedback t ask pair) incorrect) ≤ 1 / 2^80 := by
  refine (search t ask pair r fixed).trans ?_
  rw [Fintype.card_bool,← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamFeedback
