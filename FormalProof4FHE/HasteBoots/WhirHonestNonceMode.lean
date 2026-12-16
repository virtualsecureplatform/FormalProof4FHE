module
public import FormalProof4FHE.HasteBoots.WhirHonestNonceLaw
public import FormalProof4FHE.HasteBoots.WhirGroundLaw

@[expose] public section
/-! The state and the actual seed may select the difficulty and retry budget. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNonceMode
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestQueryState (State collectState)
open WhirGroundQueries (answer mine exhausted answer_eq)
open WhirJointQueries (Seed seedPhase)
open WhirPowRetries (miss)
open MeasureTheory
noncomputable section

variable {A : Type} (p : OracleProgram.Program A) (tr : A → Transcript) (mode : A → Seed → Bool)

def hard (w : World) :=
  let a := answer p w
  mode a (seedPhase (tr a) w).run.1

def failure (bits tries : ℕ) : Set World :=
  {w | w ∈ exhausted bits (tr (answer p w)) tries}

private theorem measurable (bits tries : ℕ) (flag : Bool) :
    MeasurableSet {w | hard p tr mode w = flag ∧
      w ∈ failure p tr bits tries} := by
  let r := WhirHonestPhaseReplay.collect p fun a => mine bits (tr a) tries
  have h := WhirGroundLaw.measurable_choice r fun z => mode z.1 z.2.1 = flag ∧ z.2.2 = none
  have eq (w : World) : answer r w = (answer p w,answer (mine bits (tr (answer p w)) tries) w) := by
    unfold r WhirHonestPhaseReplay.collect answer
    rw [OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run_bind,
      ObservationReplay.run_bind]
    rfl
  simp only [eq,answer_eq] at h
  simpa only [hard,failure,exhausted,Set.mem_ofPred_eq,answer_eq] using h

theorem adaptive (ok : WhirHonestNonceScope.Safe p) (low high : ℕ) (hl : low ≤ 2^64) (hh : high ≤ 2^64) :
    let choose := hard p tr mode
    let fail := failure p tr
    law {w | w ∈ (if choose w then fail 18 high else fail 17 low)} =
      law {w | choose w = false} * miss 17 ^ low +
      law {w | choose w = true} * miss 18 ^ high := by
  intro choose fail
  let small := {w | choose w = false ∧ w ∈ fail 17 low}
  let large := {w | choose w = true ∧ w ∈ fail 18 high}
  have eq : {w | w ∈ (if choose w then fail 18 high else fail 17 low)} = small ∪ large := by
    ext w
    cases h : choose w <;> simp [small,large,h]
  have disj : Disjoint small large := Set.disjoint_left.mpr fun _ a b =>
    Bool.false_ne_true (a.1.symm.trans b.1)
  rw [eq,measure_union disj (measurable p tr mode 18 high true)]
  exact congrArg₂ (· + ·)
    (WhirHonestNonceLaw.conditional p tr ok
      (fun a s => mode a s = false) 17 (Or.inl rfl) low hl)
    (WhirHonestNonceLaw.conditional p tr ok
      (fun a s => mode a s = true) 18 (Or.inr rfl) high hh)

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

variable (tr : State → Transcript) (mode : State → Seed → Bool)

theorem mixture (low high : ℕ) (hl : low ≤ 2^64) (hh : high ≤ 2^64) :
    let choose := hard (collectState u recipes space aux l fields) tr mode
    let fail := failure (collectState u recipes space aux l fields) tr
    law {w | w ∈ (if choose w then fail 18 high else fail 17 low)} =
      law {w | choose w = false} * miss 17 ^ low +
      law {w | choose w = true} * miss 18 ^ high :=
  adaptive _ tr mode (WhirHonestNonceState.separated u recipes space aux l fields) low high hl hh

end
end FormalProof4FHE.HasteBoots.WhirHonestNonceMode
