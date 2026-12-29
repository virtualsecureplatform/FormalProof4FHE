module
public import FormalProof4FHE.HasteBoots.HayateStops
public import FormalProof4FHE.HasteBoots.NativeFieldVectorProgram

@[expose] public section
/-!
# Pointwise identification of the field sampler

The finite tape uses consecutive eight-byte words at the actual
reader position. Its output, including suspension, agrees with
the typed projection of the native coefficient collector in
each byte world. The proof does not require a fresh input.
-/
namespace FormalProof4FHE.HasteBoots.HayateCollector

open InputIndexedOracle (World block bytes)
open NativeTranscript (FieldPhase)
open NativeFields (goldilocksModulus Goldilocks)
open NativeFieldVector (initial execute)
open NativeFieldVectorValues (project valuesExecute)
open NativeFieldVectorProgram (nextPhase program)
open NativeAtomicIndexLaw (blocks blocks_apply)
open WhirNoPowQueries (RawNoPow)
open HayateTape (Word read collect)
open OracleProgram (run)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 19000

abbrev prime := goldilocksModulus
theorem width : CanonicalByteSampler.byteCount prime = 8 := by decide +kernel

variable (w : World) (s : FieldPhase) (f n : ℕ)

def raw : RawNoPow f := block w s.pending.input s.consumed.length (f*8)

def head := bytes w s.pending.input s.consumed.length (CanonicalByteSampler.byteCount prime)

theorem first : List.ofFn (blocks (f+1) (raw w s (f+1)) 0) = head w s := by
  unfold head bytes
  rw [width]
  apply congrArg List.ofFn
  funext j
  rw [blocks_apply]
  simp [raw,block]

theorem rest :
    Fin.tail (blocks (f+1) (raw w s (f+1))) =
      blocks f (raw w (nextPhase s (head w s)) f) := by
  funext i j
  change blocks (f+1) (raw w s (f+1)) i.succ j = _
  rw [blocks_apply,blocks_apply]
  simp only [raw,block,Fin.val_succ,nextPhase,List.length_append,head,
    InputIndexedOracle.bytes_length,width]
  congr 1
  omega

def words : Fin f → Word := blocks f (raw w s f)

theorem leading : List.ofFn (words w s (f+1) 0) = head w s := first w s f

theorem trailing : Fin.tail (words w s (f+1)) =
    words w (nextPhase s (head w s)) f := rest w s f

def output : Option (Fin n → Goldilocks) := (run (program prime f n s) w).run.1

theorem collect_eq :
    collect f n (words w s f) = output w s f n := by
  induction f generalizing n s with
  | zero => cases n <;> rfl
  | succ f ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [collect,trailing,NativeFieldVectorFresh.candidate,leading]
      by_cases h : CanonicalTranscriptSampler.candidate prime (head w s) < prime
      · rw [ite_eq_left h]
        change (collect _ _ _).map _ = _
        rw [ih]
        unfold head at h
        simp only [output,program,OracleProgram.run,ObservationReplay.read,
          ObservationReplay.run_bind,OracleProgram.run_bind,WriterT.run_mk,WriterT.run_pure,
          h,ite_true]
        rfl
      rw [ite_eq_right h]
      change collect _ _ _ = _
      rw [ih]
      unfold head at h
      simp only [output,program,OracleProgram.run,ObservationReplay.read,
        ObservationReplay.run_bind,WriterT.run_mk,h,ite_false]
      rfl

theorem native :
    read n (raw w s f) = project prime n 0 (execute prime f (initial s n) w).1 := by
  have eq := congrArg Prod.fst (NativeFieldVectorValues.execute_projection prime f n
    (initial s n) w rfl)
  change collect f n (words w s f) = _
  rw [collect_eq,output,NativeFieldVectorProgram.run_program]
  exact eq.symm

theorem exhausted :
    read n (raw w s f) = none ↔ (execute prime f (initial s n) w).1.remaining ≠ 0 := by
  rw [native,project]
  split <;> simp_all

end
end FormalProof4FHE.HasteBoots.HayateCollector
