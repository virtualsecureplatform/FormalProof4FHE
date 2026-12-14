module
public import FormalProof4FHE.HasteBoots.WhirOtp

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPriorScalars
open WhirGoldFour (K)
open WhirRowReplay WhirRowSearch WhirGamma WhirSharedMachine WhirParameters
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory Finset
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

/-- Position immediately before a typed scalar request, in the same transcript. -/
structure Request where
  tag : Input
  pos : ℕ

variable (profile : Digest)
def stop (r : Request) := r.pos + stride profile r.tag

def readOne (f : ℕ) (pre : Input) (r : Request) (u : World) : Execution K :=
  if stop profile r ≤ pre.length then do
    let st ← collect profile r.tag f (pre.take r.pos) u
    return scalarOf st
  else pure 0

theorem replayOne (f : ℕ) (pre : Input) (r : Request) :
    Replayable (readOne profile f pre r) := by
  unfold readOne
  split
  · exact bind_replay (OracleProgram.run_replay _) (by intro; exact pure_replay _)
  · exact pure_replay _

theorem safeOne (f : ℕ) (pre : Input) (r : Request) (u : World) (key : Input)
    (le : pre.length ≤ key.length) :
    CausalStreamExposure.seen (readOne profile f pre r u).run.2 key = false := by
  unfold readOne
  split
  next h =>
    simp only [ObservationReplay.run_bind,collect,NativeFieldVector.run_collect,
      CanonicalTranscriptSampler.run_pure,List.append_nil]
    apply NativeFieldObservationScope.other_unseen
    change streamKey profile r.tag (pre.take r.pos) ≠ key
    apply ne_of_apply_ne List.length
    rw [key_length,List.length_take]
    unfold stop stride at h
    omega
  · rfl

variable {n : ℕ}
abbrev View (n : ℕ) := Fin n → K

def scan (f : ℕ) (pre : Input) : {n : ℕ} → (Fin n → Request) → World → Execution (View n)
  | 0, _, _ => pure (fun _ => 0)
  | _+1, plan, u => do
    let z ← readOne profile f pre (plan 0) u
    let zs ← scan f pre (Fin.tail plan) u
    return Fin.cons z zs

theorem scan_replay (f : ℕ) (pre : Input) (plan : Fin n → Request) :
    Replayable (scan profile f pre plan) := by
  induction n with
  | zero => exact pure_replay _
  | succ n ih =>
    apply bind_replay (replayOne profile f pre (plan 0))
    intro z
    exact bind_replay (ih (Fin.tail plan)) (by intro; exact pure_replay _)

theorem scan_safe (f : ℕ) (pre : Input) (plan : Fin n → Request) (u : World) (tag : Input) :
    CausalStreamExposure.seen (scan profile f pre plan u).run.2 (streamKey profile tag pre) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := safeOne profile f pre (plan 0) u (streamKey profile tag pre) (by rw [key_length]; omega)
    have t := ih (Fin.tail plan)
    unfold CausalStreamExposure.seen at *
    simp only [scan,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,List.append_nil,
      List.any_append,h,t,Bool.or_self]

/-- Completed earlier requests can be read from their own streams.
A request whose receipt has not yet fit contributes zero. -/
def Ready (pre : Input) (plan : Fin n → Request) (u : World) (v : View n) :=
  ∀ i, if stop profile (plan i) ≤ pre.length then
    sampled profile (plan i).tag (pre.take (plan i).pos) (shared u) (v i)
  else v i = 0

theorem stable (pre : Input) (plan : Fin n → Request) (u : World) (v : View n)
    (ready : Ready profile pre plan u v) :
    ∃ N, ∀ f ≥ N, (scan profile f pre plan u).run.1 = v := by
  induction n with
  | zero => exact ⟨0,fun _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    have head := ready 0
    obtain ⟨N,tail⟩ := ih (Fin.tail plan) (Fin.tail v) (fun i => ready i.succ)
    have one : ∃ M, ∀ f ≥ M, (readOne profile f pre (plan 0) u).run.1 = v 0 := by
      unfold readOne
      split at head
      next h =>
        obtain ⟨M,st,tr,done,hz⟩ := head
        refine ⟨M,fun f le => ?_⟩
        simp only [h,ite_true,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure]
        rw [collect_done profile (plan 0).tag f le (pre := pre.take (plan 0).pos) (tr := tr) done]
        exact hz.symm
      next h => exact ⟨0,fun _ _ => by rw [ite_eq_right h]; exact head.symm⟩
    obtain ⟨M,first⟩ := one
    refine ⟨max M N,fun f hf => ?_⟩
    obtain ⟨hm,hn⟩ := max_le_iff.mp hf
    simp only [scan,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,first f hm,
      tail f hn,Fin.cons_self_tail]

def back (plan : Fin n → Request) (len : ℕ) (v : View n) : View n :=
  fun i => if stop profile (plan i) ≤ len then v i else 0

theorem truncate {pre : Input} {plan : Fin n → Request} {u : World} {v : View n}
    (ready : Ready profile pre plan u v) (len : ℕ) (le : len ≤ pre.length) :
    Ready profile (pre.take len) plan u (back profile plan len v) := by
  intro i
  rw [List.length_take,min_eq_left le]
  unfold back
  split
  next h =>
    have step := ready i
    rw [ite_eq_left (h.trans le)] at step
    have lo : (plan i).pos ≤ len := by unfold stop at h; omega
    rw [List.take_take,min_eq_left lo]
    exact step
  · rfl

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
def rate (q E : ℕ) := (q : ENNReal) * ((E : ENNReal) / goldExt4Size)

theorem charge (tag : Input) (plan : Fin n → Request) (bad : Input → View n → K → Prop)
    (E : ℕ) (small : ∀ pre v, (univ.filter (bad pre v)).card ≤ E) :
    ∃ exc : Set World, law exc ≤ rate q E ∧
      ∀ u ∉ exc, ∀ pre post z, completed profile tag pre post z (shared u) (history step q start u).2 →
        ∀ v, Ready profile pre plan u v → ¬ bad pre v z := by
  obtain ⟨exc,sz,ok⟩ := trials step start profile q tag (fun f pre => scan profile f pre plan)
    (fun f pre => scan_replay profile f pre plan)
    (fun f pre u => scan_safe profile f pre plan u tag) bad E small
  exact ⟨exc,sz,fun u out pre _ z done v ready =>
    ok u out pre z (completed_observed step start profile q done) v (stable profile pre plan u v ready)⟩

end
end FormalProof4FHE.HasteBoots.WhirPriorScalars
