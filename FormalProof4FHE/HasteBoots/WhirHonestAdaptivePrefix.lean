module
public import FormalProof4FHE.HasteBoots.WhirHonestNonceState
public import FormalProof4FHE.HasteBoots.WhirHonestRankedTrial

@[expose] public section
/-! Run a state-selected observation after preparation on the same shared tape. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptivePrefix
open InputIndexedOracle NativeTranscript
open OracleProgram (Program)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path)
open WhirSharedMachine (history view exposure)
open WhirMerkleCache (keys mem_keys)
open WhirJointQueries (Seed Nonce seedPhase coord powInput queryInput)
open WhirHonestNonceScope (Separated untouched safe coset)
open WhirSharedShake (shift)
open ObservationReplay (Replayable agrees_append footprint)
open scoped Classical
noncomputable section

variable {X Y : Type} (p : Program X)

def front (w : World) : Execution X :=
  WriterT.mk (answer p w,(path p w).map view)

private theorem completed (w : World) (q : ℕ) (le : (path p w).length ≤ q) :
    history OracleProgramMachine.step q p w = (.inr (answer p w),path p w) := by
  apply Prod.ext
  · exact (WhirPrefixCongruence.done q _).mpr ⟨le,rfl⟩
  · rw [history,OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data _ _ _).1]
    exact List.take_of_length_le le

theorem replay : Replayable (front p) := by
  constructor
  · intro w
    have h := WhirMerkleCache.truthful_view OracleProgramMachine.step p (path p w).length w
    rw [completed p w _ le_rfl] at h
    exact h
  intro w v ok
  let q := (path p w).length
  have hw := completed p w q le_rfl
  have hv := WhirMerkleCache.history_eq OracleProgramMachine.step p q w v (by rw [hw]; exact ok)
  rw [hw] at hv
  have le := ((WhirPrefixCongruence.done q _).mp (congrArg Prod.fst hv)).1
  rw [completed p v q le] at hv
  obtain ⟨a,b⟩ := Prod.mk.inj hv
  simp only [front,WriterT.run_mk,Sum.inr.inj a,b]

def prepend (read : X → World → Execution Y) (w : World) : Execution (X × Y) :=
  let a := (front p w).run
  let b := (read a.1 w).run
  WriterT.mk ((a.1,b.1),a.2 ++ b.2)

theorem composed {read : X → World → Execution Y} (ok : ∀ x, Replayable (read x)) :
    Replayable (prepend p read) := by
  constructor
  · exact fun w => (agrees_append _ _ _).mpr
      ⟨(replay p).truthful w,(ok (answer p w)).truthful w⟩
  intro w v same
  simp only [prepend,WriterT.run_mk,agrees_append] at *
  rw [(replay p).replay w v same.1,(ok _).replay w v same.2]

private theorem unused (w : World) (x : Input) (no : x ∉ keys (path p w)) :
    ∀ j, (.inl (x,j) : Coordinate) ∉ footprint (front p w).run.2 := by
  apply CausalStreamExposure.unseen_coordinates
  rw [front,WriterT.run_mk,exposure]
  exact Bool.eq_false_iff.mpr fun hit => no ((mem_keys _ _).mpr hit)

def Framed (w : World) (s : Seed) :=
  ∃ tr : Transcript, tr.input.head? = some 0 ∧ (seedPhase tr w).run.1 = s

theorem fresh (ok : Separated p) {w : World} {s : Seed}
    (framed : Framed w s) (len : s.1.length = 32) (n : Nonce) (t : ℕ) :
    ∀ j, shift (coord (powInput s n) (queryInput s n t) t j) ∉
      footprint (front p w).run.2 := by
  rintro (j|j)
  · rw [coord,shift,ite_eq_left (WhirSharedShake.short s len n)]
    exact unused p w _ (untouched (safe ok) w s len n) _
  · rw [coord,shift,ite_eq_right (WhirSharedShake.long s n t).ne']
    obtain ⟨tr,h,rfl⟩ := framed
    exact unused p w _ (coset ok w tr h n t) _

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptivePrefix
