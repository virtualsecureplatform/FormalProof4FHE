module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteOpen

@[expose] public section
/-! Count scalar trials, PoW checks, queries and authenticated responses in a verifier round. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteRound
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirProofRounds (draw Queries exchange Message Reply Final finish)
open WhirProofLoop (execute roundProgram Stage)
open WhirProofProgram (ensure)
open WhirSharedMachine (shared)
open WhirForkExecution (Check Passed)
open WhirHonestStageRisk (seqCost scalarCost)
open WhirHonestCompleteTree (weaken guardCost following)
open NativeBabyBearLookupLogBudget (Entries)
open WhirGoldFour (K)
noncomputable section

variable (w : World) (pr : Digest) (r fuel : ℕ)

theorem draws (tr : Transcript) (nonce : WhirJointQueries.Nonce) (g b t : ℕ) :
    Entries (draw tr nonce g b t) w 5 := by
  unfold draw
  apply seqCost (u := 2) (v := 3) w (by exact le_rfl)
  intro
  apply seqCost (u := 1) (v := 2) w (by exact le_rfl)
  intro
  apply guardCost
  exact seqCost (u := 2) (v := 0) w (by exact le_rfl) fun _ => Entries.pure _ _ _

theorem queries {tr : Transcript} {nonce : WhirJointQueries.Nonce} {g b t : ℕ}
    {xs : List Observation} {a : Queries} (ok : Passed w xs (draw tr nonce g b t) a) :
    a.unique.length ≤ t := by
  have h := (WhirProofRounds.drawn ok).2.2.2.1
  unfold Queries.unique
  apply (List.dedup_sublist _).length_le.trans
  rw [List.length_mergeSort,h,WhirJointQueries.positions,NativeIndexRequest.ordered_length]

theorem series (n : ℕ) (msg : Fin n → WhirPublicRounds.Poly) (i : ℕ) (pre : Input) (sigma : K) :
    Entries (execute pr r fuel n msg i pre sigma) w (n*(fuel+3)) := by
  induction n generalizing i pre sigma with
  | zero => exact Entries.pure _ _ _
  | succ n ih =>
    rw [execute,Nat.succ_mul,Nat.add_comm (n*(fuel+3))]
    apply guardCost
    apply seqCost w (scalarCost _ _ _ _ _)
    intro
    exact seqCost (v := 0) w (ih _ _ _ _) fun _ => Entries.pure _ _ _

theorem messages (b t g : ℕ) (msg : Message) (pre : Input) :
    Entries (exchange pr r fuel b t g msg pre) w ((fuel+3)+(5+(fuel+3))) := by
  apply seqCost w (scalarCost _ _ _ _ _)
  intro
  apply seqCost w (draws _ _ _ _ _ _)
  intro
  exact seqCost (v := 0) w (scalarCost _ _ _ _ _) fun _ => Entries.pure _ _ _

theorem count {b t g : ℕ} {msg : Message} {pre : Input} {a : Reply}
    (ok : (OracleProgram.run (exchange pr r fuel b t g msg pre) (shared w)).run.1 = some a) :
    a.queries.unique.length ≤ t := by
  obtain ⟨_,_,rest⟩ := WhirForkExecution.split
    (show Passed w _ (exchange pr r fuel b t g msg pre) a from ⟨ok,List.Sublist.refl _⟩)
  obtain ⟨x,hx,rest⟩ := WhirForkExecution.split rest
  obtain ⟨_,_,done⟩ := WhirForkExecution.split rest
  rw [← WhirForkExecution.returned done]
  exact queries w hx

def price (fuel k t rate : ℕ) :=
  k*(fuel+3) + (((fuel+3)+(5+(fuel+3))) + rate*t)

theorem round {S R : Type} {q b k d t g : ℕ} (edge : WhirOodBinding.Edge S R q b k d t g)
    (s : WhirSharedSumcheck.State K) (pre : Input) (st : Stage k)
    (opening : List ℕ → Check Unit) (rate : ℕ)
    (le : ∀ js, Entries (opening js) (shared w) (rate*js.length)) :
    Entries (roundProgram r fuel q edge s pre st opening) (shared w) (price fuel k t rate) := by
  unfold price roundProgram
  apply seqCost _ (series _ _ _ _ _ _ _ _ _)
  intro
  apply following _ (messages _ _ _ _ _ _ _ _ _)
  intro a ha
  exact seqCost (v := 0) _ (weaken _ (le _) (Nat.mul_le_mul_left rate (count w _ _ _ ha)))
    fun _ => Entries.pure _ _ _

theorem last (tr : Transcript) (p : Final) (ctx root : Digest) (g : ℕ)
    (omega : K) (alpha : Fin 1 → K) (weight : ℕ → K) (sigma : K) :
    Entries (finish tr p ctx root g omega alpha weight sigma) (shared w) (5+14*34) := by
  unfold finish
  apply following _ (draws _ _ _ _ _ _)
  intro a ha
  have len := queries w (show Passed w _ (draw (WhirProofRounds.commit p tr) p.nonce g 13 34) a
    from ⟨ha,List.Sublist.refl _⟩)
  apply seqCost (v := 0) _ (weaken _ (WhirHonestCompleteOpen.later _ _ _ _ _ _ _)
    (Nat.mul_le_mul_left 14 len))
  intro
  exact seqCost (v := 0) _ (WhirHonestCompleteOpen.comparisons _ _ _ _ _)
    fun _ => guardCost _ (Entries.pure _ _ _)

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteRound
