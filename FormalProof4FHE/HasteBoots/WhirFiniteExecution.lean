module
public import FormalProof4FHE.HasteBoots.WhirRepresentative

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirFiniteExecution
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirSharedMachine (history shared)
open WhirMerkleCache (keys cache past)
open OracleProgram (Program run)
open scoped Classical
noncomputable section

variable {A B : Type}

theorem branch (f : World → A) (g : A → World → B)
    (hf : (Set.range f).Finite) (hg : ∀ a, (Set.range (g a)).Finite) :
    (Set.range fun w => g (f w) w).Finite := by
  refine (hf.biUnion (fun a _ => hg a)).subset ?_
  rintro _ ⟨w,rfl⟩
  exact Set.mem_biUnion (Set.mem_range_self w) (Set.mem_range_self w)

theorem map (f : World → A) (g : A → B) (hf : (Set.range f).Finite) :
    (Set.range fun w => g (f w)).Finite := by
  refine (hf.image g).subset ?_
  rintro _ ⟨w,rfl⟩
  exact ⟨_,Set.mem_range_self w,rfl⟩

/-- A byte read can branch only on lists of its declared length. -/
theorem runs (p : Program A) : (Set.range fun w => (run p w).run).Finite := by
  induction p with
  | pure a =>
    change (Set.range fun _ : World => (a, ([] : List Observation))).Finite
    exact Set.finite_range_const
  | start x p ih =>
    exact map _ (fun r => (r.1,Observation.start x :: r.2)) ih
  | read x i n p ih =>
    exact branch (fun w => block w x i n)
      (fun b w => let r := (run (p (List.ofFn b)) w).run
                  (r.1,Observation.output x i (List.ofFn b) :: r.2))
      (Set.toFinite _) (fun b => map _
        (fun r => (r.1,Observation.output x i (List.ofFn b) :: r.2)) (ih _))
  | hash x p ih =>
    exact branch (fun w => sha512 w x)
      (fun b w => let r := (run (p b) w).run
                  (r.1,Observation.hash x (List.ofFn b) :: r.2))
      (Set.toFinite _) (fun b => map _
        (fun r => (r.1,Observation.hash x (List.ofFn b) :: r.2)) (ih _))

theorem revealed (xs : List Input) :
    (Set.range fun w => xs.map (WhirMerkleCache.reveal w)).Finite := by
  induction xs with
  | nil =>
    change (Set.range fun _ : World => ([] : List Observation)).Finite
    exact Set.finite_range_const
  | cons x xs ih =>
    exact branch (fun w => block w x 0 64)
      (fun b w => Observation.output x 0 (List.ofFn b) :: xs.map (WhirMerkleCache.reveal w))
      (Set.toFinite _) (fun b => map _ (List.cons (.output x 0 (List.ofFn b))) ih)

variable {S : Type} (step : S → OracleMachine.Command S A) (start : S) (q : ℕ)

theorem packets : (Set.range fun w => (past step start q w).run).Finite := by
  have hist : (Set.range (history step q start)).Finite := by
    refine (runs (OracleMachine.take step q start)).subset ?_
    rintro _ ⟨w,rfl⟩
    exact ⟨shared w,rfl⟩
  exact branch (history step q start)
    (fun h w => (h.1,h.2.map WhirSharedMachine.view ++ (keys h.2).map (WhirMerkleCache.reveal w)))
    hist (fun h => map _ (fun l => (h.1,h.2.map WhirSharedMachine.view ++ l)) (revealed _))

/-- The family of events that depend only on the finite execution packet is
finite even when the reader class is infinite. -/
theorem events (bad : B → Set World)
    (determined : ∀ r u v, (past step start q u).run = (past step start q v).run →
      u ∈ bad r → v ∈ bad r) : (Set.range bad).Finite := by
  let f := fun w => (past step start q w).run
  refine ((packets step start q).powerset.image (fun s => f ⁻¹' s)).subset ?_
  rintro _ ⟨r,rfl⟩
  refine ⟨f '' bad r,Set.image_subset_range _ _,?_⟩
  ext v
  constructor
  · rintro ⟨u,hu,eq⟩
    exact determined r u v eq hu
  · exact fun h => ⟨v,h,rfl⟩

theorem minimum [Nonempty B] (bad : B → Set World) (fixed : Set World)
    (determined : ∀ r u v, (past step start q u).run = (past step start q v).run →
      u ∈ bad r → v ∈ bad r) :
    ∃ r, law (fixed ∪ bad r) = ⨅ s, law (fixed ∪ bad s) := by
  obtain ⟨_,⟨r,rfl⟩,best⟩ := Set.exists_min_image (Set.range bad)
    (fun s => law (fixed ∪ s)) (events step start q bad determined) (Set.range_nonempty _)
  exact ⟨r,le_antisymm (le_iInf (fun s => best _ (Set.mem_range_self s)))
    (iInf_le (fun s => law (fixed ∪ bad s)) r)⟩

end
end FormalProof4FHE.HasteBoots.WhirFiniteExecution
