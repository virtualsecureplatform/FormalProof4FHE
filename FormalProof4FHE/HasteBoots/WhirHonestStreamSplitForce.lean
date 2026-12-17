module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSplitMachine

@[expose] public section
/-! Impose only the audit bytes retained by preparation. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSplitForce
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

open WhirHonestStreamSplitMass (live privateBytes masked visible independent mix)
open WhirSelectionBias (force)

variable (keep : Input → Prop) (l r : Trace)

def partialTape (w : World) := mix keep w (force r w)

theorem partialPair :
    independent keep l r = law (partialTape keep r ⁻¹' cell l) * law (cell r) := by
  have forced (w : World) (c : Coordinate) :
      partialTape keep r w c = if c ∈ live keep r then tape r c else w c := by
    by_cases h : keep (name c) <;> simp [partialTape,mix,force,live,h]
  unfold independent
  rcases Set.eq_empty_or_nonempty (visible keep l ∩ cell r) with h|⟨u,left,right⟩
  · have e : partialTape keep r ⁻¹' cell l = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨w,hw⟩
      have both := (WhirHonestStreamSplitMass.consistent keep l w (force r w)).mp hw
      exact Set.not_nonempty_iff_eq_empty.mpr h
        ⟨force r w,both.2,WhirSelectionBias.force_mem r w⟩
    rw [h,e,measure_empty,mul_zero,zero_mul]
  have e : partialTape keep r ⁻¹' cell l = assignment (seen l \ live keep r) (tape l) := by
    ext w
    constructor
    · intro yes c hc
      obtain ⟨hl,hr⟩ := Finset.mem_sdiff.mp hc
      exact ((forced w c).trans (ite_eq_right hr)).symm.trans (yes c hl)
    · intro yes c hc
      rw [forced]
      split
      next h =>
        obtain ⟨hr,k⟩ := Finset.mem_filter.mp h
        exact (right c hr).symm.trans (left c (Finset.mem_filter.mpr ⟨hc,k⟩))
      next h => exact yes c (Finset.mem_sdiff.mpr ⟨hc,h⟩)
  have joint : visible keep l ∩ cell r = assignment (live keep l ∪ seen r) u := by
    ext w
    constructor
    · rintro ⟨a,b⟩ c hc
      rcases Finset.mem_union.mp hc with m|m
      · exact (a c m).trans (left c m).symm
      · exact (b c m).trans (right c m).symm
    · intro h
      exact ⟨fun c m => (h c (Finset.mem_union_left _ m)).trans (left c m),
        fun c m => (h c (Finset.mem_union_right _ m)).trans (right c m)⟩
  have inter : seen l ∩ live keep r = live keep l ∩ seen r := by
    ext c
    simp [live,and_assoc,and_comm,and_left_comm]
  have a := Finset.card_sdiff_add_card_inter (seen l) (live keep r)
  rw [inter] at a
  have b := Finset.card_union_add_card_inter (live keep l) (seen r)
  have d : (live keep l).card + (privateBytes keep l).card = (seen l).card :=
    Finset.card_filter_add_card_filter_not _
  rw [masked,joint,e,cell,assignment_mass,assignment_mass,assignment_mass,assignment_mass,
    ← pow_add,← pow_add]
  congr 1
  change _ = _ + (seen r).card
  omega

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSplitForce
