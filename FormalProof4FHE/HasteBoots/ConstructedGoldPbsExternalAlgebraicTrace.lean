module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalTraceAgreement
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open OracleProgram (Program run runPrefix)
open InputIndexedOracle (World law)
open ClassicalGoldRoleBundle (Bundle)
open NativeRootMessage (Digest)
open MeasureTheory
noncomputable section

section
variable {A B : Type} {p : Program A} {q : Program B} {w : World}
    (same : (run p w).run.2 = (run q w).run.2)
include same

theorem trace_vector {count : ℕ} (family : FirstReadVectorKernel.Family count)
    (h : FirstReadVectorKernel.Event family p w) : FirstReadVectorKernel.Event family q w := by
  obtain ⟨input,f,tab,listed,hit⟩ := h
  obtain ⟨g,pos⟩ := trace_first_at same f
  exact ⟨input,g,tab,by rw [pos,←trace_prefix_agrees same]; exact listed,hit⟩

private theorem trace_extraction_hiding (b : Bundle) (dummy : Digest) (pos : ℕ)
    (h : ConstructedGoldPbsHidingKernel.Hazard p b dummy pos w) :
    ConstructedGoldPbsHidingKernel.Hazard q b dummy pos w := by
  obtain ⟨key,⟨v⟩⟩ := h
  obtain ⟨first,atRead⟩ := trace_first_at same v.read
  have ref := trace_reference_agrees same
  exact ⟨key,⟨{ v with
    history := same ▸ v.history
    read := first
    atPosition := atRead.trans v.atPosition
    nonzero := by rw [←trace_prefix_agrees same]; exact v.nonzero
    bounded := by rw [←trace_prefix_agrees same]; exact v.bounded
    hides := by rw [←trace_prefix_agrees same]; exact v.hides
    safe := fun h => v.safe (ref.2.2.1.mpr h)
    collisionSafe := fun h => v.collisionSafe (ref.2.2.2.mpr h) }⟩⟩

private theorem trace_extraction_tail (b : Bundle) (dummy : Digest) (pos : ℕ)
    (h : ConstructedGoldPbsTailKernel.Hazard p b dummy pos w) :
    ConstructedGoldPbsTailKernel.Hazard q b dummy pos w := by
  obtain ⟨key,round,⟨v⟩⟩ := h
  obtain ⟨first,atRead⟩ := trace_first_at same v.read
  have ref := trace_reference_agrees same
  exact ⟨key,round,⟨{ v with
    history := same ▸ v.history
    read := first
    atPosition := atRead.trans v.atPosition
    nonzero := by rw [←trace_prefix_agrees same]; exact v.nonzero
    bounded := by rw [←trace_prefix_agrees same]; exact v.bounded
    roots := by rw [←trace_prefix_agrees same]; exact v.roots
    safe := fun h => v.safe (ref.2.2.1.mpr h)
    collisionSafe := fun h => v.collisionSafe (ref.2.2.2.mpr h) }⟩⟩

private theorem trace_relation_hiding (c : NativeGoldRelationCandidates.Candidates) (r : ENNReal) (pos : ℕ)
    (h : NativeGoldRelationHidingKernel.Hazard p c r pos w) :
    NativeGoldRelationHidingKernel.Hazard q c r pos w := by
  obtain ⟨member,⟨v⟩⟩ := h
  obtain ⟨first,atRead⟩ := trace_first_at same v.read
  have ref := trace_reference_agrees same
  exact ⟨member,⟨{ v with
    history := same ▸ v.history
    read := first
    atPosition := atRead.trans v.atPosition
    listed := by rw [←trace_prefix_agrees same]; exact v.listed
    safe := fun h => v.safe (ref.2.2.1.mpr h)
    collisionSafe := fun h => v.collisionSafe (ref.2.2.2.mpr h) }⟩⟩

private theorem trace_relation_tail (c : NativeGoldRelationCandidates.Candidates) (rounds : ℕ) (r : ENNReal) (pos : ℕ)
    (h : NativeGoldRelationTailKernel.Hazard p c rounds r pos w) :
    NativeGoldRelationTailKernel.Hazard q c rounds r pos w := by
  obtain ⟨member,round,⟨v⟩⟩ := h
  obtain ⟨first,atRead⟩ := trace_first_at same v.read
  have ref := trace_reference_agrees same
  exact ⟨member,round,⟨{ v with
    history := same ▸ v.history
    read := first
    atPosition := atRead.trans v.atPosition
    listed := by rw [←trace_prefix_agrees same]; exact v.listed
    safe := fun h => v.safe (ref.2.2.1.mpr h)
    collisionSafe := fun h => v.collisionSafe (ref.2.2.2.mpr h) }⟩⟩

private theorem trace_ntt_compression (reader : NativeGoldNttCompressionKernel.Reader) (rounds lanes : ℕ) (r : ENNReal) (pos : ℕ)
    (h : NativeGoldNttCompressionKernel.Hazard p reader rounds lanes r pos w) :
    NativeGoldNttCompressionKernel.Hazard q reader rounds lanes r pos w := by
  obtain ⟨round,row,side,⟨v⟩⟩ := h
  obtain ⟨first,atRead⟩ := trace_first_at same v.first
  have ref := trace_reference_agrees same
  exact ⟨round,row,side,⟨{ v with
    history := same ▸ v.history
    first := first
    atPosition := atRead.trans v.atPosition
    nonzero := by rw [←trace_prefix_agrees same]; exact v.nonzero
    vanishes := by rw [←trace_prefix_agrees same]; exact v.vanishes
    safe := fun h => v.safe (ref.2.2.1.mpr h)
    collisionSafe := fun h => v.collisionSafe (ref.2.2.2.mpr h) }⟩⟩

private theorem trace_switch_input (M : Type) (reader : NativeGoldNttCompressionKernel.Reader) (arity : ℕ) (pos : ℕ)
    (h : NativeGoldKeySwitchInputKernel.Hazard p M reader arity pos w) :
    NativeGoldKeySwitchInputKernel.Hazard q M reader arity pos w := by
  obtain ⟨v⟩ := h
  obtain ⟨first,atRead⟩ := trace_first_at same v.first
  have ref := trace_reference_agrees same
  exact ⟨{ v with
    observed := same ▸ v.observed
    first := first
    atPosition := atRead.trans v.atPosition
    incoming := by rw [←trace_prefix_agrees same]; exact v.incoming
    safe := fun h => v.safe (ref.2.2.1.mpr h)
    collisionSafe := fun h => v.collisionSafe (ref.2.2.2.mpr h) }⟩

theorem trace_extraction (b : Bundle) (dummy : Digest) (h : extractionChecks b dummy p w) :
    extractionChecks b dummy q w := by
  rcases h with eqn | ⟨pos,hidden⟩ | ⟨pos,tail⟩ | other
  · exact Or.inl (trace_equality same _ eqn)
  · exact Or.inr (Or.inl ⟨pos,trace_extraction_hiding same b dummy pos hidden⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨pos,trace_extraction_tail same b dummy pos tail⟩))
  · exact Or.inr (Or.inr (Or.inr ((trace_other_agrees same).mp other)))

theorem trace_switch (b : Bundle) (dummy : Digest) (h : switchChecks b dummy p w) : switchChecks b dummy q w := by
  rcases h with eqn | ⟨pos,hidden⟩ | ⟨pos,tail⟩ | row | ⟨pos,comp⟩
  · exact Or.inl (trace_equality same _ eqn)
  · exact Or.inr (Or.inl ⟨pos,trace_relation_hiding same _ _ pos hidden⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨pos,trace_relation_tail same _ _ _ pos tail⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (trace_vector same _ row))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨pos,trace_ntt_compression same _ _ _ _ pos comp⟩)))

theorem trace_switch_linear (b : Bundle) (M : Type) (dummy : Digest) (pos : ℕ)
    (h : ConstructedGoldPbsLinearKernel.Hazard p b M dummy pos w) :
    ConstructedGoldPbsLinearKernel.Hazard q b M dummy pos w := by
  obtain ⟨v⟩ := h
  have moved : ∃ (stop : PackedLinearFirstZero.Stop v.query.query
      (DecompositionLinear.relations (d := v.reached.bound.geometry.digits.val)
        (NativeGoldPbsDigits.radix v.context.input.config.bits : NativeFields.Goldilocks))
      (OriginalGoldLinearCompression.tables b ConstructedGoldPbsLinearKernel.stage v.context w v.reached v.layout dummy (run q w).run.2))
      (reader : NativeGoldLinearReaders.Reader v.reached.linearWork.bound.first.parameters.width v.context.runtime.fieldFuel w
        v.reached.linearWork.bound.parent v.reached.linearWork.compression (run q w).run.2 v.index.val),
      v.index.val = stop.index ∧ ∃ f : ProgramFirstStreamRead.First q w (NativeGoldLinearReaderCuts.phase reader).pending.input,
        f.position = pos := by
    rw [←same]
    obtain ⟨f,atRead⟩ := trace_first_at same v.first
    exact ⟨v.stop,v.reader,v.atStop,f,atRead.trans v.atPosition⟩
  obtain ⟨stop,reader,atStop,f,atRead⟩ := moved
  have ref := trace_reference_agrees same
  exact ⟨{v with
    observed := same ▸ v.observed
    stop := stop
    reader := reader
    atStop := atStop
    first := f
    atPosition := atRead
    safe := fun h => v.safe (ref.2.2.1.mpr h)
    collisionSafe := fun h => v.collisionSafe (ref.2.2.2.mpr h)
    contextSafe := fun h => v.contextSafe (ref.2.1.mpr h)}⟩

theorem trace_blind_linear (b : Bundle) (M : Type) (dummy : Digest) (pos : ℕ)
    (h : ConstructedGoldPbsBlindLinearKernel.Hazard p b M dummy pos w) :
    ConstructedGoldPbsBlindLinearKernel.Hazard q b M dummy pos w := by
  obtain ⟨v⟩ := h
  have moved : ∃ (stop : PackedLinearFirstZero.Stop v.query.query
      (DecompositionLinear.relations (d := v.reached.bound.geometry.digits.val)
        (NativeGoldPbsDigits.radix v.context.input.config.bits : NativeFields.Goldilocks))
      (OriginalGoldLinearCompression.tables b ConstructedGoldPbsBlindLinearKernel.stage v.context w v.reached v.layout dummy (run q w).run.2))
      (reader : NativeGoldLinearReaders.Reader v.reached.linearWork.bound.first.parameters.width v.context.runtime.fieldFuel w
        v.reached.linearWork.bound.parent v.reached.linearWork.compression (run q w).run.2 v.index.val),
      v.index.val = stop.index ∧ ∃ f : ProgramFirstStreamRead.First q w (NativeGoldLinearReaderCuts.phase reader).pending.input,
        f.position = pos := by
    rw [←same]
    obtain ⟨f,atRead⟩ := trace_first_at same v.first
    exact ⟨v.stop,v.reader,v.atStop,f,atRead.trans v.atPosition⟩
  obtain ⟨stop,reader,atStop,f,atRead⟩ := moved
  have ref := trace_reference_agrees same
  exact ⟨{v with
    observed := same ▸ v.observed
    stop := stop
    reader := reader
    atStop := atStop
    first := f
    atPosition := atRead
    safe := fun h => v.safe (ref.2.2.1.mpr h)
    collisionSafe := fun h => v.collisionSafe (ref.2.2.2.mpr h)
    contextSafe := fun h => v.contextSafe (ref.2.1.mpr h)}⟩

theorem trace_accumulator (M : Type) (b : Bundle) (dummy : Digest) (pos : ℕ)
    (h : NativeGoldAccumulatorArithmeticKernel.Hazard M p b dummy pos w) :
    NativeGoldAccumulatorArithmeticKernel.Hazard M q b dummy pos w := by
  obtain ⟨index,duplicate,side,⟨v,rfl,observed,first,atPos,safe,collision,miss⟩⟩ := h
  obtain ⟨f,atRead⟩ := trace_first_at same first
  have ref := trace_reference_agrees same
  exact ⟨index,duplicate,side,⟨v,rfl,same ▸ observed,f,atRead.trans atPos,(fun h => safe (ref.2.2.1.mpr h)),
    (fun h => collision (ref.2.2.2.mpr h)),by simpa only [←same] using miss⟩⟩

theorem trace_endpoint (M : Type) (b : Bundle) (dummy : Digest) (pos : ℕ)
    (h : ConstructedGoldPbsEndpointKernel.Hazard M p b dummy pos w) :
    ConstructedGoldPbsEndpointKernel.Hazard M q b dummy pos w := by
  obtain ⟨index,side,⟨v,rfl,observed,first,atPos,safe,collision,miss⟩⟩ := h
  obtain ⟨f,atRead⟩ := trace_first_at same first
  have ref := trace_reference_agrees same
  exact ⟨index,side,⟨v,rfl,same ▸ observed,f,atRead.trans atPos,(fun h => safe (ref.2.2.1.mpr h)),
    (fun h => collision (ref.2.2.2.mpr h)),by simpa only [←same] using miss⟩⟩

theorem trace_cyclic (M : Type) (b : Bundle) (dummy : Digest) (pos : ℕ)
    (h : ConstructedGoldPbsCyclicKernel.Hazard M p b dummy pos w) :
    ConstructedGoldPbsCyclicKernel.Hazard M q b dummy pos w := by
  obtain ⟨index,⟨v,rfl,observed,first,atPos,safe,collision,miss⟩⟩ := h
  obtain ⟨f,atRead⟩ := trace_first_at same first
  have ref := trace_reference_agrees same
  exact ⟨index,⟨v,rfl,same ▸ observed,f,atRead.trans atPos,(fun h => safe (ref.2.2.1.mpr h)),
    (fun h => collision (ref.2.2.2.mpr h)),by simpa only [←same] using miss⟩⟩

theorem trace_radix (M : Type) (b : Bundle) (dummy : Digest) (h : radixChecks M b dummy p w) :
    radixChecks M b dummy q w := by
  rcases h with ⟨pos,input⟩ | ⟨pos,lin⟩
  · exact Or.inl ⟨pos,trace_switch_input same _ _ _ _ input⟩
  · exact Or.inr ⟨pos,trace_switch_linear same _ _ _ _ lin⟩

theorem trace_blind_transform (b : Bundle) (dummy : Digest) (h : blindTransformChecks b dummy p w) :
    blindTransformChecks b dummy q w := by
  rcases h with row | ⟨pos,comp⟩
  · exact Or.inl (trace_vector same _ row)
  · exact Or.inr ⟨pos,trace_ntt_compression same _ _ _ _ pos comp⟩

theorem trace_blind_product (c : NativeGoldRelationCandidates.Candidates) (h : blindProductChecks c p w) :
    blindProductChecks c q w := by
  rcases h with eqn | ⟨pos,hidden⟩ | ⟨pos,tail⟩
  · exact Or.inl (trace_equality same _ eqn)
  · exact Or.inr (Or.inl ⟨pos,trace_relation_hiding same _ _ pos hidden⟩)
  · exact Or.inr (Or.inr ⟨pos,trace_relation_tail same _ _ _ pos tail⟩)

theorem trace_linkage (M : Type) (b : Bundle) (dummy : Digest) (h : linkageChecks M b dummy p w) :
    linkageChecks M b dummy q w := by
  rcases h with ⟨pos,edge⟩ | ⟨pos,cycle⟩
  · exact Or.inl ⟨pos,trace_endpoint same _ _ _ _ edge⟩
  · exact Or.inr ⟨pos,trace_cyclic same _ _ _ _ cycle⟩

end
end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
