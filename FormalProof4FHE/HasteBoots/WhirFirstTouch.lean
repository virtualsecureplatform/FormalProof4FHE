module
public import FormalProof4FHE.HasteBoots.WhirAttemptKey

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirFirstTouch
open InputIndexedOracle NativeTranscript OracleMachine
open ObservationReplay (footprint coordinates)
open WhirJointQueries (Log Seed Nonce powInput queryInput)
open WhirForkExecution (Passed split returned)
open WhirSharedMachine (history shared view zero_log)
open WhirProofRounds (draw Queries drawn)
open WhirFoldTransfer (Attempt unused)
open WhirAttemptKey (Valid decode)
noncomputable section

variable {S A : Type} (step : S → Command S A) (start : S)
    {u : World} {log : List Observation} {s : Seed} {n : Nonce} {b k t g q : ℕ}

def input (a : S ⊕ A) :=
  match CausalSeedExposure.request step a with
  | some (.read x _ _) | some (.hash x) => x
  | _ => []

theorem touched (a : S ⊕ A) {x : Input} {j : ℕ}
    (hit : (.inl (x,j) : Coordinate) ∈
      footprint ((OracleProgram.run (resume step 1 a) (shared u)).run.2.map view)) :
    input step a = x := by
  obtain ⟨o,mem,h⟩ := Finset.mem_biUnion.mp hit
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  cases a with
  | inr => simp only [resume,OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.not_mem_nil] at hp
  | inl a =>
    cases e : step a with
    | done => simp only [resume,take,e,OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.not_mem_nil] at hp
    | start =>
      simp only [resume,take.eq_2,e,OracleProgram.run,ObservationReplay.run_bind,ObservationReplay.start,
        WriterT.run_mk,zero_log,List.append_nil,List.mem_singleton] at hp
      subst p
      simp [view,coordinates] at h
    | read =>
      simp only [resume,take.eq_2,e,OracleProgram.run,ObservationReplay.run_bind,ObservationReplay.read,
        WriterT.run_mk,zero_log,List.append_nil,List.mem_singleton] at hp
      subst p
      obtain ⟨_,_,eq⟩ := Finset.mem_image.mp h
      simp only [Sum.inl.injEq,Prod.mk.injEq] at eq
      simpa [input,CausalSeedExposure.request,e] using eq.1
    | hash =>
      simp only [resume,take.eq_2,e,OracleProgram.run,ObservationReplay.run_bind,ObservationReplay.hash,
        WriterT.run_mk,zero_log,List.append_nil,List.mem_singleton] at hp
      subst p
      obtain ⟨_,_,eq⟩ := Finset.mem_image.mp h
      simp only [Sum.inl.injEq,Prod.mk.injEq] at eq
      simpa [input,CausalSeedExposure.request,e] using eq.1

def Seen (log : List Observation) (s : Seed) (n : Nonce) :=
  ∃ d : Fin 64 → Byte, Observation.hash (powInput s n) (List.ofFn d) ∈ log

theorem seen {tr : Transcript} {a : Queries}
    (ok : Passed u log (draw tr n g b t) a) : Seen log a.seed n := by
  obtain ⟨seed,_,rest⟩ := split ok
  obtain ⟨_,hd,rest⟩ := split rest
  obtain ⟨_,rest⟩ := WhirProofProgram.ensured u rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  exact ⟨block u (powInput seed n) 0 64,hd.2.subset (List.mem_singleton_self _)⟩

theorem spent {a : Attempt b k} (valid : Valid a.seed)
    (done : Seen (history step q start u).2 a.seed a.nonce) (t : ℕ) :
    ¬ unused step start t a u q := by
  obtain ⟨d,mem⟩ := done
  intro fresh
  apply fresh (.inl 0)
  simp only [WhirNonceSearch.request,WhirJointQueries.coord,WhirSharedShake.shift,
    WhirSharedShake.short a.seed valid.1,↓reduceIte]
  refine Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem mem),?_⟩
  exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by simp),rfl⟩

theorem key {a : Attempt b k} {i : ℕ} (valid : Valid a.seed)
    (fresh : unused step start t a u i) (spentAt : ¬ unused step start t a u (i+1)) :
    let x := input step (history step i start u).1
    x = powInput a.seed a.nonce ∨ x = queryInput a.seed a.nonce t := by
  unfold unused WhirFoldTransfer.fresh at spentAt
  push Not at spentAt
  obtain ⟨j,hj⟩ := spentAt
  unfold history at hj
  rw [take_resume,OracleProgram.run_bind,ObservationReplay.run_bind,List.map_append,
    footprint,List.toFinset_append,Finset.union_biUnion,Finset.mem_union] at hj
  have hit := hj.resolve_left (fresh j)
  cases j with
  | inl j =>
    simp only [WhirNonceSearch.request,WhirJointQueries.coord,WhirSharedShake.shift,
      WhirSharedShake.short a.seed valid.1,↓reduceIte] at hit
    exact Or.inl (touched step _ hit)
  | inr j =>
    have ne := (WhirSharedShake.long a.seed a.nonce t).ne'
    simp only [WhirNonceSearch.request,WhirJointQueries.coord,WhirSharedShake.shift,
      ne,↓reduceIte] at hit
    exact Or.inr (touched step _ hit)

def pick (t : ℕ) (h : Log (S ⊕ A)) := decode t (input step h.1)

theorem picked {a : Attempt b k} {i : Fin (q+1)} (valid : Valid a.seed)
    (done : Seen (history step q start u).2 a.seed a.nonce)
    (fresh : unused step start t a u i.val)
    (last : i.val = q ∨ ¬ unused step start t a u (i.val+1)) :
    pick step t (history step i start u) = (a.seed.1,a.nonce) := by
  have changeAt := last.resolve_left (fun eq => spent step start (a := a) valid done t (eq ▸ fresh))
  exact WhirAttemptKey.decoded valid (key step start valid fresh changeAt)

end
end FormalProof4FHE.HasteBoots.WhirFirstTouch
