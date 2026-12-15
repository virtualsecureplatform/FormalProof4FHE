module
public import FormalProof4FHE.HasteBoots.WhirRoundTerminal
public import FormalProof4FHE.HasteBoots.FieldConsumedReplay
public import FormalProof4FHE.HasteBoots.WhirKeyCache

@[expose] public section
/-! A completed scalar's receipt determines its value in a cache
protected at the digest. The byte string includes rejected trials. -/
namespace FormalProof4FHE.HasteBoots.WhirRoundReceipt
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open WhirGoldFour (K)
open WhirMultiProof (Cache Safe)
open WhirSharedMachine (history seen shared)
open WhirMerkleCache (cache)
open WhirStoppedCache (frozenCache)
open WhirRowReplay (scalarOf)
open WhirRootReader (digest)
open scoped Classical
noncomputable section

def Traced (x : Input) (st : NativeFieldVector.State) :=
  FieldConsumedReplay.Traced goldilocksModulus st ∧ NativeFieldReceipt.input st.phase = x

def scalar (old : Cache) (d : Digest) : K :=
  let x := WhirMultiProof.resolve old id [] d
  if h : ∃ st, Traced x st then scalarOf h.choose else 0

theorem recover {old final : Cache} {d : Digest} (safe : Safe old final d 0)
    (st : NativeFieldVector.State) (trace : FieldConsumedReplay.Traced goldilocksModulus st)
    (entry : final (NativeFieldReceipt.input st.phase) = some d) :
    scalar old d = scalarOf st := by
  let x := NativeFieldReceipt.input st.phase
  have h : ∃ a, Traced x a := ⟨st,trace,rfl⟩
  have mem := WhirMultiProof.target_mem (old := old) (root := d)
    (depth := 0) (h := 0) (i := 0) le_rfl (by decide)
  have eq := WhirMultiProof.resolve_eq safe Function.injective_id [] x mem entry
  change WhirMultiProof.resolve old id [] d = x at eq
  rw [scalar,eq,dite_eq_left h]
  unfold scalarOf
  rw [FieldConsumedReplay.receipt_key_values goldilocksModulus (by decide +kernel)
    h.choose st h.choose_spec.1 trace h.choose_spec.2]

theorem last_digest (pre label extra : Input) (d : Digest) :
    digest (pre ++ TranscriptFrame.encode ⟨5,label,extra ++ List.ofFn d⟩) = d := by
  have tail (bs : Input) : WhirGateWire.tailBytes bs.length
      (pre ++ TranscriptFrame.encode ⟨5,label,extra ++ bs⟩) = bs := by
    unfold TranscriptFrame.encode TranscriptFrame.sized
    rw [← List.append_assoc,← List.append_assoc,← List.cons_append,← List.append_assoc]
    rw [WhirGateWire.tailBytes,List.length_append,Nat.add_sub_cancel,List.drop_left]
  have h := tail (List.ofFn d)
  rw [List.length_ofFn] at h
  funext i
  rw [digest,h,List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
  rfl

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S) (q : ℕ)

theorem completed {pr : Digest} {u : World} {tag pre post : Input} {z : K}
    (ok : WhirGamma.completed pr tag pre post z (shared u) (history step q start u).2)
    {old : Cache} (safe : Safe old (cache step start q u) (digest post) 0) :
    scalar old (digest post) = z := by
  obtain ⟨fuel,st,done,rfl,log⟩ := ok
  let parent := NativeExtensionRequest.prepare (TypedFieldRequest.prepare ⟨pre,pr⟩ .scalar) 4 7
  obtain ⟨l,run,out,obs⟩ := NativeFieldReceipt.finished_origin goldilocksModulus fuel 4
    parent tag (shared u) st ⟨post,pr⟩ done
  have trace := FieldConsumedReplay.execute goldilocksModulus fuel
    (NativeFieldVector.initial (beginField parent tag goldilocksModulus 4).run.1 4)
    (shared u) (FieldConsumedReplay.initial _ _ _ rfl)
  rw [run] at trace
  refine recover safe st trace ?_
  rw [WhirMerkleCache.cache_eq]
  let x := NativeFieldReceipt.input st.phase
  constructor
  · apply List.any_eq_true.mpr
    refine ⟨.output x 0 (bytes (shared u) x 0 64),log _ ?_,by simp [WhirSharedMachine.exposed,x,bytes]⟩
    change _ ∈ (OracleProgram.run (NativeFieldVector.request goldilocksModulus fuel parent tag 4)
      (shared u)).run.2
    rw [obs]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  · have h := congrArg Transcript.input out
    change post = st.phase.pending.input ++ TranscriptFrame.encode
      ⟨5,st.phase.label,TranscriptFrame.littleEndian 16 st.phase.consumed.length ++
        List.ofFn (block u x 0 64)⟩ at h
    rw [h,last_digest]

/-- Protect a digest selected from any input at its first exposure,
simultaneously over the entire command budget. -/
theorem protect (label : Input → Digest) (depth : ℕ) (width : depth ≤ 15) :
    ∃ exc : Set World, law exc ≤ WhirCacheAgreement.risk q ∧
      ∀ u ∉ exc, ∀ x, seen step x q start u = true →
        Safe (frozenCache step start q x u) (cache step start q u) (label x) depth :=
  WhirKeyCache.protect step start q label depth width

end
end FormalProof4FHE.HasteBoots.WhirRoundReceipt
