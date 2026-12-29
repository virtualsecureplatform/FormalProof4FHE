module
public import FormalProof4FHE.HasteBoots.HayateCollector
public import FormalProof4FHE.HasteBoots.HayateOperations
public import FormalProof4FHE.HasteBoots.NativeFieldConsumedPrefix
public import FormalProof4FHE.HasteBoots.NativeFieldAssembly

@[expose] public section
/-!
# From one response to a complete native field request

A finished request returns the ordered coefficients of the tape
sampler, binds exactly the bytes read and has the same observation
log at every larger candidate budget. A suspended request is
covered by the same shortage predicate at its actual address.
-/
namespace FormalProof4FHE.HasteBoots.HayateFieldRequest

open InputIndexedOracle (Input World block bytes)
open NativeTranscript (Transcript beginField finishField utf8)
open NativeFieldVector (State Status stateOf initial execute request)
open NativeFieldAssembly (coefficients assemble)
open NativeFieldVectorValues (project)
open NativeFields (Goldilocks)
open HayateCollector (prime)
open HayateOperations (Branch Track)
open TranscriptFrame (lengthLimit)
open WhirMultiProof (Cache Collision)
open OracleProgram (run)
open HayateGoldSix (basis)
open HayateProfiles (Tape)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

variable (w : World) (s : Transcript) (label : Input) (n : ℕ)

def phase := (beginField s label prime n).run.1
def address := (phase s label n).pending.input
def tape : Tape := block w (address s label n) 0 (576*8)
def record (fuel : ℕ) := (run (request prime fuel s label n) w).run
def status := (record w s label n 576).1
def out := stateOf (status w s label n)

theorem collected :
    out w s label n = (execute prime 576 (initial (phase s label n) n) w).1 := by
  simp only [out,status,record,NativeFieldVector.run_request,
    NativeFieldVector.driveExecute,NativeFieldVector.finish_state,phase]

theorem conversion :
    HayateTape.read n (tape w s label n) = project prime n 0 (out w s label n) := by
  rw [collected]
  exact HayateCollector.native w (phase s label n) 576 n

theorem suspended :
    HayateTape.read n (tape w s label n) = none ↔
      ∃ r, status w s label n = .suspended r := by
  have h : NativeFieldVector.StatusValid (status w s label n) :=
    NativeFieldVector.request_status _ _ _ _ _ _
  rw [conversion,out]
  cases e : status w s label n with
  | suspended r =>
    rw [e] at h
    change r.remaining ≠ 0 at h
    simp [project,stateOf,h]
  | finished r z =>
    rw [e] at h
    change r.remaining = 0 at h
    simp [project,stateOf,h]

theorem completed {r : State} {z : Transcript} (e : status w s label n = .finished r z) :
    ∃ hn : r.values.length = n,
      HayateTape.read n (tape w s label n) = some (coefficients prime n r.values hn) := by
  have hn := NativeFieldVector.request_finished_length prime 576 s label n w r z e
  have h : NativeFieldVector.StatusValid (status w s label n) :=
    NativeFieldVector.request_status _ _ _ _ _ _
  rw [e] at h
  change r.remaining = 0 at h
  refine ⟨hn,?_⟩
  rw [conversion,out,e,stateOf,project,ite_eq_left h]
  apply congrArg some
  funext i
  have hi : i.val < r.values.length := hn.symm ▸ i.isLt
  simp [coefficients, List.getElem?_eq_getElem hi]

theorem no_retry (fuel : ℕ) (enough : 576 ≤ fuel)
    (yes : HayateTape.read n (tape w s label n) ≠ none) :
    record w s label n fuel = record w s label n 576 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le enough
  cases e : status w s label n with
  | suspended r => exact False.elim (yes ((suspended w s label n).mpr ⟨r,e⟩))
  | finished r z =>
    unfold status record at e
    unfold record
    simp only [NativeFieldVector.request_add, e, NativeFieldVector.finished_resume, List.append_nil]
    exact Prod.ext e.symm rfl

theorem consumed_le (fuel : ℕ) (r : State) :
    (execute prime fuel r w).1.phase.consumed.length ≤ r.phase.consumed.length + fuel * 8 := by
  induction fuel generalizing r with
  | zero => simp [execute]
  | succ fuel ih =>
    by_cases done : r.remaining = 0
    · simp [execute,done]
    simp only [execute,done,ite_false]
    refine le_trans (ih _) ?_
    rw [NativeFieldConsumedPrefix.advance_length,HayateCollector.width]
    omega

theorem consumed :
    let r := out w s label n
    r.phase.consumed = bytes w (address s label n) 0 r.phase.consumed.length ∧
    r.phase.consumed.length ≤ 4608 ∧ r.phase.consumed.length < 2^128 := by
  rw [collected]
  let u := initial (phase s label n) n
  let r := (execute prime 576 u w).1
  have h : r.phase.consumed = bytes w r.phase.pending.input 0 r.phase.consumed.length :=
    NativeFieldVector.coherent prime 576 u w (NativeTranscript.begin_coherent w s label prime n)
  have head : r.phase.pending = (phase s label n).pending :=
    (NativeFieldVector.header_preserved prime 576 u w).1
  rw [head] at h
  have limit : r.phase.consumed.length ≤ 4608 := consumed_le w 576 u
  exact ⟨h,limit,lt_of_le_of_lt limit (by decide)⟩

theorem history {old : Cache} {d : ℕ} {b : Branch} {l : List Input}
    (t : Track old d b l s) (fits : label.length < lengthLimit)
    (free : ¬ Collision old) (bound : d ≤ 4) (regular : label ≠ utf8 "typed extension identity")
    {r : State} {z : Transcript} (e : status w s label n = .finished r z) :
    Track old d b (l ++ [address s label n]) z := by
  have hr : r = (execute prime 576 (initial (phase s label n) n) w).1 := by
    simpa only [out,e,stateOf] using collected w s label n
  have pending := NativeFieldVector.header_preserved prime 576 (initial (phase s label n) n) w
  rw [← hr] at pending
  rw [NativeFieldVector.request_finished_parent prime 576 s label n w r z e]
  apply HayateOperations.received
  · rw [pending.2]; exact fits
  rw [pending.1]
  exact HayateOperations.field t prime n fits free bound regular

theorem scalar {r : State} {z : Transcript} (e : status w s label (1*6) = .finished r z) :
    ∃ hn : r.values.length = 1*6,
      HayateQuantumFold.scalar (tape w s label (1*6)) = assemble basis 1 r.values hn 0 := by
  obtain ⟨hn,h⟩ := completed w s label (1*6) e
  refine ⟨hn,?_⟩
  rw [HayateQuantumFold.scalar, HayateTape.sextic, h]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateFieldRequest
