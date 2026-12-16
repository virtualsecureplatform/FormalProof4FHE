module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamMenus

@[expose] public section
/-! Public search on the original oracle using an auxiliary observation only in the proof. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSearch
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
open WhirHonestStreamMenus (streams risk simultaneous width profiles rate)
open WhirHonestViewOptions (options contains)
open WhirHonestViewScan (view exactView guarded)

variable {X Y : Type} (p : Program X) (route : X → Request)

private theorem covered (probe : Program Y) (guard : Guarded probe) (menu : Y → Finset Request)
    (cover : ∀ w, route (value p w) ∈ menu (value probe w)) :
    law (event (program p route) incorrect) ≤ risk probe menu := by
  refine (measure_mono ?_).trans (simultaneous probe menu guard)
  rintro w ⟨f,hit,no⟩
  change value (program p route) w = some f at hit
  rw [program,result] at hit
  exact ⟨_,cover w,f,hit,no⟩

theorem unrestricted :
    law (event (program p route) incorrect) ≤ risk (view p) (fun s => s.image route) := by
  refine covered p route _ (guarded p) (fun s => s.image route) fun w => ?_
  refine Finset.mem_image.mpr ⟨value p w,?_,rfl⟩
  change value p w ∈ WhirGroundQueries.answer (view p) w
  rw [(exactView p w).1]
  exact contains p w

variable (probe : Program Y)

def candidates (y : Y) :=
  ((logs (record p)).image fun l => route (chosen p l)).filter fun a =>
    ∃ w, value probe w = y ∧ route (value p w) = a

theorem observed (guard : Guarded probe) :
    law (event (program p route) incorrect) ≤ risk probe (candidates p route probe) := by
  refine covered p route probe guard _ fun w => Finset.mem_filter.mpr ⟨?_,w,rfl,rfl⟩
  exact Finset.mem_image.mpr ⟨_,member p w,congrArg route (WhirLifetimeSearch.value p w)⟩

def count (menu : Y → Finset Request) := ∑ r ∈ profiles probe menu, width probe menu r

theorem small (menu : Y → Finset Request) (h : streams probe ≤ 2^29) :
    risk probe menu = count probe menu * (1 / 2^81) := by
  simp only [risk,count,rate,ite_eq_left h,Nat.cast_sum,Finset.sum_mul]

theorem large (menu : Y → Finset Request) (h : streams probe ≤ 2^47) :
    risk probe menu ≤ count probe menu * (3 / 2^81) := by
  unfold risk count
  rw [Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ zero_le
  unfold rate
  rw [ite_eq_left h]
  split
  · exact ENNReal.div_le_div_right (by norm_num) _
  · exact le_rfl

theorem cost (n : ℕ) (bound : ∀ w, WhirHonestStreamScalar.Bound w probe n) :
    streams probe ≤ n := by
  refine Finset.sup_le fun l hl => ?_
  have eq : path probe (WhirPreludeCases.tape l) = l := by
    have h := (Finset.mem_filter.mp hl).2.1
    unfold path
    rwa [WhirLogSelection.recorded] at h
  rw [← eq]
  exact bound _

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSearch
