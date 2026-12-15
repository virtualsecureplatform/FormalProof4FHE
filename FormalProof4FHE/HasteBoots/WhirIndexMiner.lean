module
public import FormalProof4FHE.HasteBoots.WhirIndexPool

@[expose] public section
/-! Nonce-indexed case families with completely shared oracle inputs.
Preparation may inspect the same inputs as the verifier or the miner. -/
namespace FormalProof4FHE.HasteBoots.WhirIndexMiner
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Trace Case record chosen)
open WhirPreludeCases (logs)
open WhirSharedMachine (shared)
open WhirLifetimeSearch (path)
open WhirSeededNonce (prepare setup)
open WhirJointQueries (Seed)
open WhirMinedCase (failed)
open WhirScaledPrice (units)
open WhirScaledPool (eligible)
open scoped Classical
noncomputable section

variable {A : Type} (p : OracleProgram.Program A) (tr : A → Transcript)
    (mode : A → Seed → Bool) (fuel : World → ℕ)

theorem preparation (w : World) :
    (path (prepare p tr) w).length = (path p w).length + 2 := by
  unfold prepare path
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run_bind,
    ObservationReplay.run_bind]
  rw [List.length_append]
  rfl

theorem length {n : ℕ} (cap : ∀ w, (path p w).length ≤ n)
    (l : Trace) (hl : l ∈ logs (record (prepare p tr))) : l.length ≤ n + 2 := by
  obtain ⟨w,_,eq⟩ := WhirPreludeCases.realized.mp hl
  rw [WhirLogSelection.recorded] at eq
  have same : path (prepare p tr) w = l := congrArg Prod.snd eq
  rw [← same,preparation]
  exact Nat.add_le_add_right (cap w) _

def slots (n q : ℕ) (hard : Bool) :=
  2^58 / ((n + 2 + q + 2^18) * units q hard)

theorem counts :
    (slots 0 (2^16) false,slots (2^20) (2^16) false) = (423,100) ∧
    (slots 0 (2^18) false,slots (2^20) (2^18) false) = (205,68) ∧
    (slots 0 (2^19) false,slots (2^20) (2^19) false) = (105,45) ∧
    (slots 0 (2^20) false,slots (2^20) (2^20) false) = (43,24) ∧
    (slots 0 (2^21) false,slots (2^20) (2^21) false) = (14,10) ∧
    (slots 0 (2^22) false,slots (2^20) (2^22) false) = (4,3) ∧
    (slots 0 (2^23) false,slots (2^20) (2^23) false) = (1,1) := by decide +kernel

def select {k : ℕ} (cases : ℕ → Fin k → Case) (route : A → Seed → ℕ → Fin k)
    (a : A) (s : Seed) (i : ℕ) := cases i (route a s i)

theorem family {n q k : ℕ} {hard : Bool} (cap : ∀ w, (path p w).length ≤ n)
    (cases : ℕ → Fin k → Case) (route : A → Seed → ℕ → Fin k)
    (ok : ∀ i < 2^64, ∀ j, eligible q hard (cases i j)) (size : k ≤ slots n q hard) :
    law (failed p tr mode (select cases route) fuel) ≤ 1 / 2^80 := by
  refine (measure_mono (WhirMinedCase.subset p tr mode _ fuel)).trans ?_
  rw [WhirSeededNonce.event]
  apply WhirIndexPool.risk _ _ (fun i => Finset.univ.image (cases i))
    (n + 2 + q) (k * units q hard)
  · intro i _ l _
    exact Finset.mem_image_of_mem (cases i) (Finset.mem_univ _)
  · intro i hi l hl
    exact Nat.add_le_add (length p tr cap l hl) (ok i hi _).1
  · intro i hi
    exact WhirScaledPool.family_cost _ (ok i hi)
  · rw [mul_left_comm]
    exact (Nat.mul_le_mul_right _ size).trans (Nat.div_mul_le_self _ _)

/-- The only size restrictions are in the types of the preparation program,
the case family and the routing function. -/
theorem machine {S B : Type} (step : S → OracleMachine.Command S B) (start : S)
    (n q : ℕ) (hard : Bool) (transcript : S ⊕ B → Transcript)
    (difficulty : S ⊕ B → Seed → Bool)
    (cases : ℕ → Fin (slots n q hard) → {c : Case // eligible q hard c})
    (route : S ⊕ B → Seed → ℕ → Fin (slots n q hard)) (limit : World → ℕ) :
    law (failed (OracleMachine.take step n start) transcript difficulty
      (select (fun i j => (cases i j).val) route) limit) ≤ 1 / 2^80 :=
  family _ _ _ _ (fun w => OracleMachineExposure.log_length_le step n start (shared w))
    _ _ (fun i _ j => (cases i j).property) le_rfl

end
end FormalProof4FHE.HasteBoots.WhirIndexMiner
