module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceMass

@[expose] public section
/-! Average conditional gains over compatible answers before accounting for another command. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceReply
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

open WhirHonestStreamChoiceMass (positions support response combine score risk exactRisk unchanged)
open WhirHonestStreamContactBase (losing)

variable (a : Finset Coordinate) (u : World) (x : Input) (off n : ℕ)

def price (b : Finset Coordinate) (v : World) (r : Request) :=
  ∑ t ∈ losing r, (score (a ∪ b) v t - score a u t)

theorem increase (b : Finset Coordinate) (v : World) (r : Request) :
    risk (a ∪ b) v r ≤ risk a u r + price a u b v r := by
  rw [risk,risk,price,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => by rw [add_comm]; exact le_tsub_add

theorem free (b : Finset Coordinate) (v : World) (m : v ∈ assignment a u) (r : Request)
    (h : ∀ t ∈ losing r, Disjoint (seen t) (b \ a)) : price a u b v r = 0 :=
  Finset.sum_eq_zero fun t ht => tsub_eq_zero_of_le (unchanged a u b v m t (h t ht))

def chance (y : Reply n) := law (assignment a u ∩ fiber x off n y)

theorem probability (y : Reply n) (v : World) (m : v ∈ assignment a u) (h : v ∈ fiber x off n y) :
    chance a u x off n y = law (assignment a u) *
      (256 : ENNReal)⁻¹ ^ (positions x off n \ a).card := by
  have eq := response x off n y v h
  rw [eq] at h
  rw [chance,eq,combine _ _ _ _ v m h,assignment_mass,assignment_mass,← pow_add]
  congr 1
  rw [Finset.union_comm,← Finset.sdiff_union_self_eq_union,
    Finset.card_union_of_disjoint Finset.sdiff_disjoint,add_comm]

theorem average (rate : ENNReal) (fee : Reply n → ENNReal)
    (small : ∑ y, chance a u x off n y * fee y ≤ rate * law (assignment a u))
    (h : ∀ y v, v ∈ assignment a u → v ∈ fiber x off n y → ∀ r,
      risk (a ∪ positions x off n) v r ≤ risk a u r + fee y) :
    Step (assignment a u) x off n rate := by
  intro f
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image (Finset.univ : Finset (Reply n))
    (fun y => risk a u (f y)) Finset.univ_nonempty
  refine ⟨z,?_⟩
  rw [payoff,WhirHonestStreamChoiceStep.partition _ x off n (fun y => falseClaim (f y)),exactRisk]
  have one (y : Reply n) : law ((assignment a u ∩ fiber x off n y) ∩ falseClaim (f y)) ≤
      chance a u x off n y * (risk a u (f z) + fee y) := by
    rcases Set.eq_empty_or_nonempty (assignment a u ∩ fiber x off n y) with eq|⟨v,m,k⟩
    · rw [eq,Set.empty_inter,measure_empty]
      exact zero_le
    have eq := response x off n y v k
    have le := (h y v m k (f y)).trans (add_le_add (hz y (Finset.mem_univ _)) le_rfl)
    rw [eq] at k
    rw [chance,eq,combine _ _ _ _ v m k,exactRisk]
    exact mul_le_mul_right le _
  refine (Finset.sum_le_sum (fun y _ => one y)).trans ?_
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
  have eq : ∑ y, chance a u x off n y = law (assignment a u) := total _ _ _ _
  rw [eq]
  exact add_le_add le_rfl small

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceReply
