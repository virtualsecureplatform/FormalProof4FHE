module
public import FormalProof4FHE.HasteBoots.WhirHonestPrimaryRelease

@[expose] public section
/-! A long run exposes an exhausted scalar stream before its shorter allowance runs out. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestShortScalar
open InputIndexedOracle NativeTranscript WhirSharedMachine MeasureTheory
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open WhirRowSearch (draw source streamKey)
open WhirForkExecution (Check scalar next)
open OracleProgram (Program run)
open NativeBabyBearLookupLogBudget (Entries)
open WhirHonestScalarLoss (loss)
noncomputable section

variable (pr : Digest) (k : ℕ) (w : World) {A B : Type}

def Budget (xs : List Observation) (n : ℕ) :=
  xs.length ≤ n ∨ ∃ a b tag pre, xs = a ++ b ∧ a.length ≤ n ∧
    a.any (exposed (streamKey pr tag pre)) = true ∧ WhirGateFailure.Exhausted pr k w tag pre

def Bound (p : Program A) (n : ℕ) := Budget pr k w (run p (shared w)).run.2 n

theorem append {xs ys : List Observation} {n m : ℕ}
    (l : Budget pr k w xs n) (r : Budget pr k w ys m) :
    Budget pr k w (xs ++ ys) (n+m) := by
  rcases l with h | ⟨a,b,t,p,rfl,le,seen,bad⟩
  · rcases r with g | ⟨a,b,t,p,rfl,le,seen,bad⟩
    · exact .inl (by rw [List.length_append]; omega)
    · exact .inr ⟨xs ++ a,b,t,p,(List.append_assoc ..).symm,
        by rw [List.length_append]; omega,by simp [List.any_append,seen],bad⟩
  · exact .inr ⟨a,b ++ ys,t,p,List.append_assoc ..,by omega,seen,bad⟩

theorem pureCost (a : A) (n : ℕ) : Bound pr k w (.pure a) n := .inl (Nat.zero_le _)

theorem bindCost {p : Program A} {f : A → Program B} {n m : ℕ}
    (l : Bound pr k w p n) (r : ∀ a, Bound pr k w (f a) m) :
    Bound pr k w (OracleProgram.bind p f) (n+m) := by
  unfold Bound
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  exact append pr k w l (r _)

theorem seqCost {p : Check A} {f : A → Check B} {u v : ℕ}
    (h : Bound pr k w p u) (g : ∀ x, Bound pr k w (f x) v) :
    Bound pr k w (next p f) (u+v) := by
  unfold next
  apply bindCost pr k w h
  rintro (_|x)
  · exact pureCost ..
  · exact g x

private theorem scalarLog (fuel : ℕ) (tag pre : Input) :
    (run (scalar pr fuel tag pre) (shared w)).run.2 =
      (draw pr tag pre fuel (shared w)).2 := by
  unfold scalar
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  cases (run (TypedFieldRequest.extension goldilocksModulus 4 7 fuel
      ⟨pre,pr⟩ .scalar tag 1) (shared w)).run.1 with
  | suspended _ => exact List.append_nil _
  | finished st tr =>
    dsimp only
    unfold WhirForkExecution.guard
    split <;> exact List.append_nil _

private theorem extendLog (extra : ℕ) (tag pre : Input) :
    let d := draw pr tag pre k (shared w)
    (draw pr tag pre (k+extra) (shared w)).2 = d.2 ++
      (NativeFieldVector.resumeExecute goldilocksModulus extra d.1 (shared w)).2 := by
  unfold draw
  change (run (NativeFieldVector.request goldilocksModulus (k+extra)
    (NativeExtensionRequest.prepare (TypedFieldRequest.prepare ⟨pre,pr⟩ .scalar) 4 7)
    tag 4) (shared w)).run.2 = _
  simp only [TypedFieldRequest.extension,NativeExtensionRequest.request,NativeFieldVector.run_request,NativeFieldVector.drive_add,
    List.append_assoc]

theorem scalarCost (pos : 0 < k) (fuel : ℕ) (tag pre : Input) :
    Bound pr k w (scalar pr fuel tag pre) (k+3) := by
  by_cases small : fuel ≤ k
  · exact .inl (le_trans (WhirHonestStageRisk.scalarCost pr fuel (shared w) tag pre) (by omega))
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge small)
  have len := WhirHonestStageRisk.scalarCost pr k (shared w) tag pre
  unfold Entries at len
  unfold Bound
  rw [scalarLog] at len ⊢
  rw [extendLog]
  cases h : (draw pr tag pre k (shared w)).1 with
  | finished st tr =>
    simp only [NativeFieldVector.resumeExecute,List.append_nil]
    exact .inl len
  | suspended st => exact .inr ⟨_,_,tag,pre,rfl,len,
      WhirHonestStageExposure.read pr k tag pre (shared w) pos,st,h⟩

theorem tail (p : Program A) (n : ℕ) (cap : ∀ u, Bound pr k u p n) :
    law {u | n < WhirHonestAdaptivePlan.cost p u} ≤ n * loss k := by
  refine (measure_mono ?_).trans
    (WhirHonestScalarSearch.search OracleProgramMachine.step p pr k n)
  intro u hu
  obtain ⟨a,b,t,z,eq,le,seenKey,ex⟩ := (cap u).resolve_left (not_le.mpr hu)
  refine ⟨t,z,?_,ex⟩
  unfold seen history
  rw [OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data _ _ _).1,eq]
  rw [List.take_append, List.take_of_length_le le]
  simp [List.any_append,seenKey]

end
end FormalProof4FHE.HasteBoots.WhirHonestShortScalar
