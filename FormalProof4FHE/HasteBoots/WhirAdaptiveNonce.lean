module
public import FormalProof4FHE.HasteBoots.WhirNonceSurvival

@[expose] public section
/-! A finite oracle program can choose the seed, grinding difficulty
and nonce-to-case assignment after arbitrary observations on the same
tape. Each realized log may use a different analysis cutoff. -/
namespace FormalProof4FHE.HasteBoots.WhirAdaptiveNonce
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case Trace record chosen fixed)
open WhirPreludeCases (logs)
open WhirAuxFinish (cell)
open WhirJointQueries (Seed)
open WhirNonceSelector (step)
open WhirPowRetries (cycle)
open WhirCompactSelection (event)
open WhirCertificateInterval (failed)
open WhirNonceRisk (win)
open WhirForcedLifetime (uncertified)
open WhirSharedMachine (shared)
open OracleProgram (Program run)
open scoped Classical
noncomputable section

structure Plan where
  seed : Seed
  pow18 : Bool
  pick : ℕ → Case

def Plan.bits (a : Plan) : ℕ := if a.pow18 then 18 else 17

theorem grind (a : Plan) : a.bits = 17 ∨ a.bits = 18 := by
  unfold Plan.bits
  split <;> simp

def Plan.machine (a : Plan) := step a.bits (cycle a.seed) a.pick

def prefixRisk (a : Plan) (l : Trace) (q : ℕ) :=
  ∑ i ∈ Finset.range q, WhirNonceJoin.term a.bits a.seed l (a.pick i) i

theorem branch {A : Type} {p : Program A} {l : Trace} (hl : l ∈ logs (record p))
    (a : Plan) {q : ℕ} (fit : q ≤ 2^64) :
    law (cell l ∩ failed a.machine (.inl 0) q) = prefixRisk a l q := by
  let f := fun i => cell l ∩ (win a.bits a.seed i ∩ event (a.pick i))
  have eq : cell l ∩ failed a.machine (.inl 0) q = ⋃ i ∈ Finset.range q, f i := by
    ext w
    constructor
    · rintro ⟨m,c,out,h⟩
      obtain ⟨i,d,e,yes⟩ :=
        (WhirNonceSelector.selected a.bits (cycle a.seed) a.pick q w c).mp out
      subst c
      exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr d,m,yes,h⟩
    · intro h
      obtain ⟨i,d,m,yes,e⟩ := Set.mem_iUnion₂.mp h
      exact ⟨m,a.pick i,(WhirNonceSelector.selected a.bits (cycle a.seed) a.pick q w _).mpr
        ⟨i,Finset.mem_range.mp d,rfl,yes⟩,e⟩
  have dis : Set.PairwiseDisjoint (↑(Finset.range q) : Set ℕ) f := by
    intro i _ j _ ne
    apply Set.disjoint_left.mpr
    rintro w ⟨_,⟨hi,x⟩,_⟩ ⟨_,⟨hj,y⟩,_⟩
    exact ne (le_antisymm (le_of_not_gt fun lt => x j lt hj) (le_of_not_gt fun lt => y i lt hi))
  have meas : MeasurableSet (cell l) := assignment_measurable _ _
  rw [eq,measure_biUnion_finset dis (fun i _ => meas.inter
    ((WhirNonceRisk.measurable _ _ i).inter (WhirNonceRisk.event_measurable _)))]
  exact Finset.sum_congr rfl fun i m =>
    WhirNonceJoin.branch a.bits a.seed (grind a) ((Finset.mem_range.mp m).trans_le fit) hl _

variable {A : Type} (p : Program A) (plan : A → Plan)

def failure : Set World :=
  {w | w ∈ uncertified (plan (run p (shared w)).run.1).machine (.inl 0)}

def lower (q : Trace → ℕ) := ∑ l ∈ logs (record p),
  prefixRisk (plan (chosen p l)) l (min (q l) (2^64))

def gap (q : Trace → ℕ) := ∑ l ∈ logs (record p),
  WhirNonceSurvival.tail (plan (chosen p l)).bits (plan (chosen p l)).seed l (min (q l) (2^64))

theorem on_log {l : Trace} (hl : l ∈ logs (record p)) :
    cell l ∩ failure p plan =
      cell l ∩ uncertified (plan (chosen p l)).machine (.inl 0) := by
  ext w
  simp only [Set.mem_inter_iff,failure,Set.mem_ofPred_eq]
  exact and_congr_right fun h => by rw [fixed p l hl w h]

theorem interval (q : Trace → ℕ) :
    lower p plan q ≤ law (failure p plan) ∧
    law (failure p plan) ≤ lower p plan q + gap p plan q := by
  rw [WhirAdaptiveSearch.partition p,lower,gap,← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_le_sum
    intro l hl
    rw [on_log p plan hl,← branch hl _ (min_le_right _ _),WhirCertificateEvent.exact_event]
    apply measure_mono
    rintro w ⟨h,c,m,e⟩
    exact ⟨h,_,c,m,e⟩
  · apply Finset.sum_le_sum
    intro l hl
    let a := plan (chosen p l)
    let n := min (q l) (2^64)
    have sub := Set.inter_subset_inter (Set.Subset.refl (cell l))
      (WhirNonceSurvival.cover a.bits a.seed a.pick n)
    rw [Set.inter_union_distrib_left] at sub
    rw [on_log p plan hl,← branch hl _ (min_le_right _ _),
      ← WhirNonceSurvival.exact _ _ l (grind a) (min_le_right _ _)]
    exact (measure_mono sub).trans (measure_union_le _ _)

theorem exact :
    law (failure p plan) = lower p plan (fun _ => 2^64) := by
  have h := interval p plan (fun _ => 2^64)
  have zero : gap p plan (fun _ => 2^64) = 0 := by
    simp [gap,WhirNonceSurvival.tail]
  rw [zero,add_zero] at h
  exact le_antisymm h.2 h.1

theorem risk (q : Trace → ℕ) (budget : lower p plan q + gap p plan q ≤ 1 / 2^80) :
    law (failure p plan) ≤ 1 / 2^80 :=
  (interval p plan q).2.trans budget

end
end FormalProof4FHE.HasteBoots.WhirAdaptiveNonce
