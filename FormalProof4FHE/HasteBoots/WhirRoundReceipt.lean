module
public import FormalProof4FHE.HasteBoots.WhirRoundTerminal
public import FormalProof4FHE.HasteBoots.FieldConsumedReplay

@[expose] public section
/-! A completed scalar's receipt determines its value in a cache
protected at the digest. The byte string includes rejected trials. -/
namespace FormalProof4FHE.HasteBoots.WhirRoundReceipt
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open WhirGoldFour (K)
open WhirMultiProof (Cache Safe)
open WhirSharedMachine (history seen shared first)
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
        Safe (frozenCache step start q x u) (cache step start q u) (label x) depth := by
  let choose := fun h (_ : Cache) => label ((first step h).getD [])
  let e (j : Fin q) := {u | ¬ Safe (cache step start j u) (cache step start q u)
    (choose (history step j start u) (cache step start j u)) depth}
  refine ⟨⋃ j, e j,(measure_iUnion_fintype_le law e).trans ?_,?_⟩
  · have cap : 2^(depth+1)-1 ≤ 2^16 := (Nat.sub_le _ _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ width))
    have each (j : Fin q) : law (e j) ≤ (q : ENNReal) *
        ((max q (2^16) : ℕ) / (2 : ENNReal)^512) :=
      (WhirMerkleCache.safety step start j q depth j.isLt.le choose).trans
        (mul_le_mul_of_nonneg_left (ENNReal.div_le_div_right
          (Nat.cast_le.mpr (max_le_max j.isLt.le cap)) _) bot_le)
    simpa only [WhirCacheAgreement.risk,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)
  intro u outside x hx
  obtain ⟨j,hit⟩ := WhirSharedMachine.first_observation step x q start u hx
  let stop := fun (_ : ℕ) h => first step h = some x
  obtain ⟨lt,found⟩ := WhirCacheAgreement.cut_hit step start q stop u j hit
  by_contra failure
  apply outside
  refine Set.mem_iUnion.mpr ⟨⟨_,lt⟩,?_⟩
  change first step (history step (WhirMerkleCache.cut step start stop q u) start u) = some x at found
  simp only [e,Set.mem_ofPred_eq,choose,found,Option.getD_some]
  exact failure

end
end FormalProof4FHE.HasteBoots.WhirRoundReceipt
