module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceTree

@[expose] public section
/-! Compute conditional audit risk from finite byte assignments, preserving overlapping reads. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceMass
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

open WhirHonestStreamSplitRequest (check falseClaim forged allPaths)
open WhirHonestStreamSplitPool (failures possible weight)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamSplitBias (selects probability)
open WhirSelectionBias (force force_measurable)

open WhirHonestStreamContactBase (fixedRisk)

open WhirHonestStreamChoiceStep (Reply History fiber payoff Step Local partition total)

open WhirHonestStreamContactBase (losing)

def positions (x : Input) (off n : ℕ) : Finset Coordinate :=
  Finset.univ.image fun i : Fin n => Sum.inl (x,off+i.val)

theorem response (x : Input) (off n : ℕ) (y : Reply n) (u : World) (h : u ∈ fiber x off n y) :
    fiber x off n y = assignment (positions x off n) u := by
  have hu : block u x off n = y := h
  subst y
  ext w
  constructor
  · intro m c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact congrFun (show block w x off n = block u x off n from m) i
  · intro m
    change block w x off n = block u x off n
    funext i
    exact m _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem combine (a b : Finset Coordinate) (u v w : World)
    (ha : w ∈ assignment a u) (hb : w ∈ assignment b v) :
    assignment a u ∩ assignment b v = assignment (a ∪ b) w := by
  ext z
  constructor
  · rintro ⟨l,r⟩ c m
    rcases Finset.mem_union.mp m with h|h
    · exact (l c h).trans (ha c h).symm
    · exact (r c h).trans (hb c h).symm
  · intro m
    exact ⟨fun c h => (m c (Finset.mem_union_left _ h)).trans (ha c h),
      fun c h => (m c (Finset.mem_union_right _ h)).trans (hb c h)⟩

theorem support {e : Set World} {j : ℕ} (h : History j e) (w : World) (m : w ∈ e) :
    ∃ a, e = assignment a w := by
  induction h with
  | init =>
    refine ⟨∅,?_⟩
    ext v
    simp [assignment]
  | next prior x off n y ih =>
    obtain ⟨a,eq⟩ := ih m.1
    have eq' := response x off n y w m.2
    rw [eq,eq'] at m ⊢
    exact ⟨_,combine _ _ _ _ _ m.1 m.2⟩

variable (a : Finset Coordinate) (u : World)

def score (t : Trace) :=
  if (assignment a u ∩ cell t).Nonempty then (256 : ENNReal)⁻¹ ^ (seen t \ a).card else 0

def risk (r : Request) := ∑ t ∈ losing r, score a u t

theorem exactScore (t : Trace) :
    law (assignment a u ∩ cell t) = law (assignment a u) * score a u t := by
  unfold score
  split
  next h =>
    obtain ⟨w,m,n⟩ := h
    change law (assignment a u ∩ assignment (seen t) (tape t)) = _
    rw [combine a (seen t) u (tape t) w m n,assignment_mass,assignment_mass,← pow_add]
    congr 1
    rw [Finset.union_comm,← Finset.sdiff_union_self_eq_union,
      Finset.card_union_of_disjoint Finset.sdiff_disjoint,add_comm]
  next h => rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty,mul_zero]

theorem exactRisk (r : Request) :
    law (assignment a u ∩ falseClaim r) = law (assignment a u) * risk a u r := by
  rw [WhirHonestStreamSplitPool.splitLoss (fun _ : Unit => check r) (fun _ => falseClaim r)
    (fun _ => WhirHonestStreamSplitRequest.stable r) _ (),risk,Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => exactScore a u t

theorem unchanged (b : Finset Coordinate) (v : World) (m : v ∈ assignment a u)
    (t : Trace) (h : Disjoint (seen t) (b \ a)) :
    score (a ∪ b) v t ≤ score a u t := by
  unfold score
  split
  next yes =>
    obtain ⟨w,mw,hw⟩ := yes
    have h1 : (assignment a u ∩ cell t).Nonempty :=
      ⟨w,fun c hc => (mw c (Finset.mem_union_left _ hc)).trans (m c hc),hw⟩
    have eq : seen t \ (a ∪ b) = seen t \ a := by
      ext c
      simp only [Finset.mem_sdiff,Finset.mem_union]
      exact ⟨fun z => ⟨z.1,fun ha => z.2 (.inl ha)⟩,fun z => ⟨z.1,fun h' =>
        h'.elim z.2 (fun hb => Finset.disjoint_left.mp h z.1 (Finset.mem_sdiff.mpr ⟨hb,z.2⟩))⟩⟩
    rw [ite_eq_left h1,eq]
  · exact zero_le

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceMass
