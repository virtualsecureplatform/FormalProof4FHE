module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamIntegrity

@[expose] public section
/-! One terminal and GKR witness per accepted assignment after unrestricted public preparation. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamJoint
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirHonestStreamProfile (Profile profile window)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamRouting (program room)
open WhirHonestStreamIntegrity (loss priced standard extended)
open WhirHonestStreamMenus (aggregate streams width profiles)
open WhirHonestStreamSearch (candidates count cost)
open WhirHonestStreamPrelude (Plan run guard)
open WhirHonestStreamCache (keys)
open WhirHonestNonceScope (Guarded)
open WhirHonestAdaptivePlan (value result)
open WhirLifetimeSearch (member)
open WhirHonestViewOptions (contains)
open WhirHonestViewScan (view exactView guarded)
open scoped Classical
noncomputable section

def rate (r : Profile) (n : ℕ) : ENNReal :=
  if n ≤ 2^29 then 1 / 2^81
  else if n ≤ 2^47 then 3 / 2^81
  else if room n ≤ 2^128 then WhirHonestStreamCircuit.price r.pow18 (room n) (window r.n) r.n
  else 1

variable {X Y : Type} (p : Program X) (route : X → Request)

def risk (menu : X → Finset Request) :=
  ∑ r ∈ profiles p menu, width p menu r * rate r (streams p)

private theorem bound (ok : Guarded p) (r : Profile) :
    law {w | profile (route (value p w)).table.design.c = r ∧
      w ∈ loss (audit (route (value p w)))} ≤ rate r (streams p) := by
  have sub (n : ℕ) (h : streams p ≤ n) :
      {w | profile (route (value p w)).table.design.c = r ∧
        w ∈ loss (audit (route (value p w)))} ⊆
      {w | WhirHonestStreamRouting.allowed p route r n w ∧ w ∈ loss (program p route)} := by
    rintro w ⟨eq,f,yes,no⟩
    refine ⟨⟨ok _,(Finset.le_sup (f := fun l => (keys l).card) (member p w)).trans h,eq⟩,f,?_,no⟩
    rw [program,result]
    exact yes
  unfold rate
  split
  · exact (measure_mono (sub _ (by assumption : streams p ≤ 2^29))).trans (standard p route r)
  split
  · exact (measure_mono (sub _ (by assumption : streams p ≤ 2^47))).trans (extended p route r)
  split
  · exact (measure_mono (sub _ le_rfl)).trans (priced p route r _ _ le_rfl (by assumption))
  · exact prob_le_one

theorem simultaneous (menu : X → Finset Request) (ok : Guarded p) :
    law {w | ∃ a ∈ menu (value p w), w ∈ loss (audit a)} ≤ risk p menu :=
  aggregate p menu (fun a => loss (audit a)) (fun r => rate r (streams p))
    (fun r f => bound p f ok r)

private theorem covered (probe : Program Y) (guard : Guarded probe) (menu : Y → Finset Request)
    (cover : ∀ w, route (value p w) ∈ menu (value probe w)) :
    law (loss (program p route)) ≤ risk probe menu := by
  refine (measure_mono ?_).trans (simultaneous probe menu guard)
  rintro w ⟨f,hit,no⟩
  change value (program p route) w = some f at hit
  rw [program,result] at hit
  exact ⟨_,cover w,f,hit,no⟩

theorem unrestricted :
    law (loss (program p route)) ≤ risk (view p) (fun s => s.image route) := by
  refine covered p route _ (guarded p) (fun s => s.image route) fun w => ?_
  refine Finset.mem_image.mpr ⟨value p w,?_,rfl⟩
  change value p w ∈ WhirGroundQueries.answer (view p) w
  rw [(exactView p w).1]
  exact contains p w

variable (probe : Program Y)

theorem observed (guard : Guarded probe) :
    law (loss (program p route)) ≤ risk probe (candidates p route probe) := by
  refine covered p route probe guard _ fun w => Finset.mem_filter.mpr ⟨?_,w,rfl,rfl⟩
  exact Finset.mem_image.mpr ⟨_,member p w,congrArg route (WhirLifetimeSearch.value p w)⟩

theorem passes (t : Plan Y 2048) :
    law (loss (program p route)) ≤ count (run t) (candidates p route (run t)) * (1 / 2^81) := by
  have h : streams (run t) ≤ 2^29 := cost (run t) _ (WhirHonestStreamPrelude.streams t)
  refine (observed p route _ (guard t)).trans ?_
  simp only [risk,count,rate,ite_eq_left h,Nat.cast_sum,Finset.sum_mul,le_refl]

theorem wide (t : Plan Y (2^29)) :
    law (loss (program p route)) ≤ count (run t) (candidates p route (run t)) * (3 / 2^81) := by
  have h : streams (run t) ≤ 2^47 := cost (run t) _ (WhirHonestStreamPrelude.streams t)
  refine (observed p route _ (guard t)).trans ?_
  unfold risk count
  rw [Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ zero_le
  unfold rate
  rw [ite_eq_left h]
  split
  · exact ENNReal.div_le_div_right (by norm_num) _
  · exact le_rfl

variable {I : Type} (t : Plan Y 2048) (askIndex : Y → Program I) (menu : Y → I → Request)

open WhirHonestStreamFeedback (feedback)

theorem search [Fintype I] (r : I → Profile)
    (fixed : ∀ y i, profile (menu y i).table.design.c = r i) :
    law (loss (feedback t askIndex menu)) ≤ Fintype.card I * (1 / 2^81) := by
  let e := fun i => loss (program (run t) (fun y => menu y i))
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le Finset.univ e).trans ?_)
  · rintro w ⟨f,h,no⟩
    rw [feedback,result,program,result] at h
    refine Set.mem_iUnion₂.mpr ⟨value (askIndex (value (run t) w)) w,Finset.mem_univ _,f,?_,no⟩
    rw [program,result]
    exact h
  have boundIndex (i : I) : law (e i) ≤ 1 / 2^81 := by
    refine (measure_mono ?_).trans (standard (run t) (fun y => menu y i) (r i))
    intro w hit
    exact ⟨⟨guard t _,WhirHonestStreamPrelude.streams t w,fixed _ i⟩,hit⟩
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => boundIndex i)

theorem binary (ask : Y → Program Bool) (pair : Y → Bool → Request) (r : Bool → Profile)
    (fixed : ∀ y i, profile (pair y i).table.design.c = r i) :
    law (loss (feedback t ask pair)) ≤ 1 / 2^80 := by
  refine (search t ask pair r fixed).trans ?_
  rw [Fintype.card_bool,← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamJoint
