module
public import FormalProof4FHE.HasteBoots.WhirRoundCompletion

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundDistribution
open InputIndexedOracle NativeTranscript MeasureTheory ProbabilityTheory
open WhirGroundQueries (answer)
open WhirRoundSequence
open WhirRoundCompletion (retainedEvent)
open WhirGroundLaw (Draws draws)
open OracleSpec OracleComp
open scoped Classical
noncomputable section

variable (c : Round) (plan : Schedule)

def encode (d : Draws c.bits c.count) := (List.ofFn d).map Fin.val

theorem injective : Function.Injective (encode c) := by
  intro d e h
  exact List.ofFn_injective (List.map_injective_iff.mpr Fin.val_injective h)

def ideal : Schedule → ProbComp History
  | .begin _ _ => pure []
  | .add past r => ($ᵗ (Draws r.bits r.count)) >>= fun d =>
    (fun xs => xs ++ [encode r d]) <$> ideal past

def vector (w : World) :=
  let a := (answer (prefixRun c (total plan)) w).2
  draws c.bits c.count a.1 (a.2.getD 0) w

theorem uniform (keep : State × WhirPriorQueries.Result → Prop)
    (e : Draws c.bits c.count → Prop) :
    law {w | keep (answer (prefixRun c (total plan)) w) ∧ e (vector c plan w)} =
      law {w | keep (answer (prefixRun c (total plan)) w)} *
        Pr{let d ← $ᵗ (Draws c.bits c.count)}[e d] :=
  WhirGroundLaw.post _ _ (prefixRun c (total plan)) keep (fun z => z.2.1)
    (fun z => z.2.2.getD 0) c.fits e (fresh c plan)

theorem next_list (a : WhirPriorQueries.Result) (w : World) :
    NativeIndexRequest.ordered (2^c.bits) c.count (answer (read c a) w).1 =
      encode c (draws c.bits c.count a.1 (a.2.getD 0) w) :=
  WhirGroundLaw.ordered _ _ _ _ _

theorem history_step (w : World) :
    (answer (total (.add plan c)) w).draws =
      (answer (total plan) w).draws ++ [encode c (vector c plan w)] := by
  rw [total,extended]
  simp only [advance,next_list,vector,prefix_value]

variable (event : History → Prop)

def slice (d : Draws c.bits c.count) :=
  {w | event ((answer (total plan) w).draws ++ [encode c d]) ∧ vector c plan w = d}

theorem measurable (d : Draws c.bits c.count) : MeasurableSet (slice c plan event d) := by
  have h := WhirGroundLaw.measurable_choice (total (.add plan c))
    (fun s => event s.draws ∧ s.draws.getLast? = some (encode c d))
  have last (xs : History) (x : List ℕ) : (xs ++ [x]).getLast? = some x := by simp
  simp only [history_step,last,Option.some.injEq,
    (injective c).eq_iff] at h
  convert h using 1
  ext w
  simp only [slice,Set.mem_ofPred_eq]
  exact and_congr_left fun eq => by rw [eq]

theorem slice_mass (d : Draws c.bits c.count) :
    law (slice c plan event d) =
      law {w | event ((answer (total plan) w).draws ++ [encode c d])} *
        Pr{let r ← $ᵗ (Draws c.bits c.count)}[r = d] := by
  simpa only [slice,prefix_value] using
    uniform c plan (fun z => event (z.1.draws ++ [encode c d])) (fun r => r = d)

theorem exact_history :
    law {w | event (answer (total plan) w).draws} = Pr{let xs ← ideal plan}[event xs] := by
  induction plan generalizing event with
  | begin =>
    change law {_w : World | event []} = _
    rw [ideal,prEvent_pure]
    by_cases ok : event [] <;> simp [ok]
  | add past r ih =>
    have eq : {w | event (answer (total (.add past r)) w).draws} =
        ⋃ d ∈ Finset.univ, slice r past event d := by
      ext w
      rw [Set.mem_ofPred_eq,history_step,Set.mem_iUnion₂]
      constructor
      · exact fun h => ⟨_,Finset.mem_univ _,h,rfl⟩
      rintro ⟨d,_,h,hd⟩
      rwa [hd]
    have dis : (↑(Finset.univ : Finset (Draws r.bits r.count)) : Set _).PairwiseDisjoint
        (slice r past event) := by
      intro d _ e _ ne
      exact Set.disjoint_left.mpr fun _ hd he => ne (hd.2.symm.trans he.2)
    rw [eq,measure_biUnion_finset dis (fun d _ => measurable r past event d),
      ideal]
    rw [prEvent_bind_eq_tsum,tsum_fintype]
    apply Finset.sum_congr rfl
    intro d _
    rw [slice_mass,ih (fun xs => event (xs ++ [encode r d])),mul_comm,prEvent_map]

theorem stopped_history :
    law (retainedEvent plan (fun s => event s.draws)) ≤ Pr{let xs ← ideal plan}[event xs] ∧
    Pr{let xs ← ideal plan}[event xs] ≤
      law (retainedEvent plan (fun s => event s.draws)) + 1 / 2^128 := by
  rw [← exact_history]
  exact WhirRoundCompletion.compare plan (fun s => event s.draws)

end
end FormalProof4FHE.HasteBoots.WhirRoundDistribution
