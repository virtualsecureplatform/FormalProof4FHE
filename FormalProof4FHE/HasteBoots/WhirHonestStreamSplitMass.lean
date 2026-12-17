module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamEightyPublic

@[expose] public section
/-! Separate selected preparation bytes while preserving aliases between hash and stream reads. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSplitMass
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

variable (keep : Input → Prop) (l r : Trace)

def live := (seen l).filter fun c => keep (name c)
def privateBytes := (seen l).filter fun c => ¬ keep (name c)
def masked := assignment (privateBytes keep l) (tape l)
def visible := assignment (live keep l) (tape l)
def overlap := (privateBytes keep l ∩ seen r).card

def mix (ref w : World) : World := fun c => if keep (name c) then w c else ref c

theorem consistent (ref w : World) :
    mix keep ref w ∈ cell l ↔ ref ∈ masked keep l ∧ w ∈ visible keep l := by
  constructor
  · intro h
    constructor
    · intro c hc
      obtain ⟨m,no⟩ := Finset.mem_filter.mp hc
      exact (show mix keep ref w c = ref c from ite_eq_right no).symm.trans (h c m)
    · intro c hc
      obtain ⟨m,yes⟩ := Finset.mem_filter.mp hc
      exact (show mix keep ref w c = w c from ite_eq_left yes).symm.trans (h c m)
  · rintro ⟨a,b⟩ c hc
    unfold mix
    split
    · exact b c (Finset.mem_filter.mpr ⟨hc,by assumption⟩)
    · exact a c (Finset.mem_filter.mpr ⟨hc,by assumption⟩)

theorem size :
    (seen l ∪ seen r).card + overlap keep l r =
      (privateBytes keep l).card + (live keep l ∪ seen r).card := by
  have dis : Disjoint (privateBytes keep l) (live keep l) :=
    Finset.disjoint_left.mpr fun _ h g => (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp g).2
  have e : privateBytes keep l ∪ live keep l = seen l := by
    rw [Finset.union_comm]
    exact Finset.filter_union_filter_not_eq _ _
  have f : privateBytes keep l ∩ (live keep l ∪ seen r) = privateBytes keep l ∩ seen r := by
    rw [Finset.inter_union_distrib_left,Finset.disjoint_iff_inter_eq_empty.mp dis,Finset.empty_union]
  have h := Finset.card_union_add_card_inter (privateBytes keep l) (live keep l ∪ seen r)
  rw [f,← Finset.union_assoc,e] at h
  exact h

def independent := law (masked keep l) * law (visible keep l ∩ cell r)

theorem exactMass (hit : (cell l ∩ cell r).Nonempty) :
    law (cell l ∩ cell r) * (256 : ENNReal)⁻¹ ^ overlap keep l r = independent keep l r := by
  rw [WhirLogSelection.joint,ite_eq_left hit]
  obtain ⟨w,hl,hr⟩ := hit
  have eq : visible keep l ∩ cell r = assignment (live keep l ∪ seen r) w := by
    ext v
    constructor
    · rintro ⟨a,b⟩ c hc
      rcases Finset.mem_union.mp hc with m|m
      · exact (a c m).trans (hl c (Finset.mem_filter.mp m).1).symm
      · exact (b c m).trans (hr c m).symm
    · intro h
      exact ⟨fun c m => (h c (Finset.mem_union_left _ m)).trans (hl c (Finset.mem_filter.mp m).1),
        fun c m => (h c (Finset.mem_union_right _ m)).trans (hr c m)⟩
  rw [independent,masked,eq,assignment_mass,assignment_mass,← pow_add,← pow_add,size]

theorem bound (k : ℕ) (small : overlap keep l r ≤ k) :
    law (cell l ∩ cell r) ≤ 256^k * independent keep l r := by
  rcases Set.eq_empty_or_nonempty (cell l ∩ cell r) with h|h
  · rw [h,measure_empty]
    exact zero_le
  refine le_trans ?_ (mul_le_mul_left (pow_le_pow_right₀ (by norm_num) small) _)
  rw [← exactMass keep l r h,mul_left_comm,← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num) (by finiteness),one_pow,mul_one]

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSplitMass
