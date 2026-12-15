module
public import FormalProof4FHE.HasteBoots.WhirRoundFold
public import FormalProof4FHE.HasteBoots.WhirRoundTail

@[expose] public section
/-! Four sequential auxiliary fold checks, including exhaustion. The
word and target can depend on the entire prefix before each draw.
The source used to explain the word may be chosen after all draws. -/
namespace FormalProof4FHE.HasteBoots.WhirRoundGuarantee
open InputIndexedOracle MeasureTheory
open WhirRoundSequence
open WhirRoundFold (Strategy bits degreeLog queries errors passing correct)
open WhirRoundCompletion (exception outside succeeds)
open WhirRoundCheck (passes contextAt)
open WhirGroundQueries (answer)
open scoped Classical
noncomputable section

abbrev Policy := (i : Fin 4) → Strategy i
abbrev Limits := Fin 4 → ℕ

variable (start : Schedule) (policy : Policy)

def stage (i : Fin 4) := WhirRoundFold.round i (policy i)

def through (n : ℕ) :=
  ((List.ofFn (stage policy)).take n).foldl Schedule.add start

theorem next_stage (i : Fin 4) :
    through start policy (i.val+1) = .add (through start policy i.val) (stage policy i) := by
  have hi : i.val < (List.ofFn (stage policy)).length := by simp
  unfold through
  rw [List.take_succ_eq_append_getElem hi,List.foldl_append,List.getElem_ofFn]
  rfl

variable (limits : Limits)

def valid (w : World) : Prop :=
  (answer (stopped (through start policy 4)) w).isSome ∧
  ∀ i : Fin 4, ∃ st, answer (stopped (through start policy i.val)) w = some st ∧
    let c := stage policy i
    let a := answer (grinding c st) w
    let x := (policy i).data (st,a)
    let js := NativeIndexRequest.ordered (2^bits i) (queries i) (answer (read c a) w).1
    WhirPriorQueries.done a ∧
      ((∀ j ∈ js.mergeSort.dedup, j ∈ (passing i x).image Fin.val) →
        limits i + (2^degreeLog i - 1) < (passing i x).card ∧
        ∀ src, (errors i x src).card ≤ limits i → correct i x src)

def sparse (i : Fin 4) (z : WhirRoundCheck.Prefix) :=
  (passing i ((policy i).data z)).card ≤ limits i + (2^degreeLog i - 1)

def failure (i : Fin 4) : Set World :=
  let c := stage policy i
  let p := through start policy i.val
  {w | sparse policy limits i (contextAt c p w) ∧ passes c p w}

theorem cover :
    {w | ¬ valid start policy limits w} ⊆
      exception ∪ ⋃ i, failure start policy limits i := by
  intro w h
  by_contra avoid
  have ok : w ∉ exception := fun m => avoid (.inl m)
  apply h
  refine ⟨by rw [outside _ w ok]; rfl,?_⟩
  intro i
  let p := through start policy i.val
  let c := stage policy i
  refine ⟨_,outside p w ok,succeeds c _ w ok,?_⟩
  intro checked
  let a := answer (grinding c (answer (total p) w)) w
  let x := (policy i).data (answer (total p) w,a)
  have many : limits i + (2^degreeLog i - 1) < (passing i x).card := by
    by_contra! few
    apply avoid
    right
    refine Set.mem_iUnion.mpr ⟨i,?_⟩
    change sparse policy limits i (contextAt c p w) ∧ passes c p w
    unfold passes contextAt WhirRoundProduct.prior
    rw [prefix_value]
    exact ⟨few,checked⟩
  refine ⟨many,?_⟩
  intro src near
  by_contra wrong
  exact many.not_ge (WhirRoundFold.card i x _ ⟨src,near,wrong⟩)

def fits (charges : Limits) := ∀ i : Fin 4,
  (((limits i + (2^degreeLog i - 1) : ℕ) : ℚ) / 2^bits i)^queries i ≤ 1 / 2^charges i

theorem bound (charges : Limits) (h : fits limits charges) :
    law {w | ¬ valid start policy limits w} ≤
      1 / 2^298 + ∑ i, 1 / 2^charges i := by
  refine (measure_mono (cover start policy limits)).trans ((measure_union_le _ _).trans
    (add_le_add WhirRoundTail.sharp ?_))
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact WhirRoundCheck.small (stage policy i) (through start policy i.val)
    (sparse policy limits i) _ _ (h i) (fun _ hz => hz)

def narrow (i : Fin 4) := 2^bits i / 64
def wide : Limits := ![5722,1534,466,503]

theorem narrow_fit : fits narrow ![186,186,186,184] := by
  intro i
  fin_cases i <;> decide +kernel

theorem wide_fit : fits wide (fun _ => 131) := by
  intro i
  fin_cases i <;> decide +kernel

set_option exponentiation.threshold 512 in
theorem narrow_guarantee :
    law {w | ¬ valid start policy narrow w} ≤ 1 / 2^183 := by
  refine (bound start policy _ _ narrow_fit).trans ?_
  rw [Fin.sum_univ_four]
  change 1 / (2 : ENNReal)^298 +
    (1 / 2^186 + 1 / 2^186 + 1 / 2^186 + 1 / 2^184) ≤ 1 / 2^183
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add]
  norm_num

set_option exponentiation.threshold 512 in
theorem wide_guarantee :
    law {w | ¬ valid start policy wide w} ≤ 1 / 2^128 := by
  refine (bound start policy _ _ wide_fit).trans ?_
  rw [Fin.sum_univ_four]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirRoundGuarantee
