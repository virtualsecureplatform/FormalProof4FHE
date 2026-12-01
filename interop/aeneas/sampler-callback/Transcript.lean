namespace HasteBootsSamplerDiagnostic

open Aeneas Aeneas.Std hasteboots_sampler
open FormalProof4FHE.HasteBoots
open InputIndexedOracle (Input World)
open NativeTranscript (FieldPhase)

private theorem usize_fits (n : ℕ) (small : n ≤ 16) : n ≤ Usize.max := by
  rw [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> exact small.trans (by decide)

def toSlice (raw : Input) (small : raw.length ≤ 16) : Slice U8 :=
  ⟨raw.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte)), by
    rw [List.length_map]
    exact usize_fits _ small⟩

theorem decode_toSlice (raw : Input) (small : raw.length ≤ 16) :
    decodeBytes (toSlice raw small).val = TranscriptFrame.fromLittleEndian raw := by
  change decodeBytes (raw.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte))) = _
  induction raw with
  | nil => rfl
  | cons byte rest ih =>
    change byte.val + 256 * decodeBytes (rest.map (fun b => UScalar.mk (ty := .U8) (BitVec.ofFin b))) =
      byte.val + 256 * TranscriptFrame.fromLittleEndian rest
    rw [ih (by simpa only [List.length_cons] using Nat.le_trans (Nat.le_succ rest.length) small)]

def drawSlice (world : World) (phase : FieldPhase) (width : ℕ) (small : width ≤ 16) : Slice U8 :=
  toSlice (NativeTranscript.drawField world phase width).run.1.1
    ((InputIndexedOracle.bytes_length _ _ _ _).le.trans small)

def phaseCallback (world : World) (width : ℕ) (small : width ≤ 16) :
    MutSliceFnMut FieldPhase (Slice U8) Unit where
  FnOnceInst := ⟨fun phase _ => .ok ((), drawSlice world phase width small)⟩
  call_mut phase _ := .ok ((), (NativeTranscript.drawField world phase width).run.1.2,
    drawSlice world phase width small)

/-- The diagnostic callback performs the exact read in the canonical
transcript phase. Every completed canonical prefix produces a successful
retry trace with the same byte chunks and updated field phase. -/
theorem phase_callback_completed (sampler : CanonicalSampler) (world : World)
    (p fuel : ℕ) (phase : FieldPhase) (raw : Input)
    (pEq : sampler.p.val = p) (mask : sampler.mask.val = CanonicalByteSampler.nativeMask p)
    (width : sampler.bytes.val = CanonicalByteSampler.byteCount p)
    (fits : sampler.bytes ≤ 16#usize)
    (finished : (CanonicalTranscriptSampler.executePrefix p fuel phase world).1.accepted = some raw) :
    let outcome := (CanonicalTranscriptSampler.executePrefix p fuel phase world).1
    let small : CanonicalByteSampler.byteCount p ≤ 16 := width ▸ (UScalar.le_equiv _ _).mp fits
    ∃ (chunks : List (Slice U8)) (value : U128),
      SuccessfulReads (phaseCallback world (CanonicalByteSampler.byteCount p) small) sampler fits
        phase chunks value outcome.phase ∧
      chunks.map (fun chunk => chunk.val.map (fun byte => byte.bv.toFin)) = outcome.chunks ∧
      value.val = CanonicalTranscriptSampler.candidate p raw := by
  dsimp only
  let count := CanonicalByteSampler.byteCount p
  let small : count ≤ 16 := by
    change CanonicalByteSampler.byteCount p ≤ 16
    rw [← width]
    exact (UScalar.le_equiv _ _).mp fits
  induction fuel generalizing phase with
  | zero => simp [CanonicalTranscriptSampler.executePrefix, CanonicalTranscriptSampler.paused] at finished
  | succ fuel ih =>
    let step := (NativeTranscript.drawField world phase count).run
    let current := drawSlice world phase count small
    have currentWidth : current.length = sampler.bytes.val := by
      change (step.1.1.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte))).length = _
      rw [List.length_map, width]
      exact InputIndexedOracle.bytes_length _ _ _ _
    have returned : ∀ input, input.length = sampler.bytes.val →
        (phaseCallback world count small).call_mut phase input = .ok ((), step.1.2, current) := by
      intros
      rfl
    have scalar : (maskedValue sampler current (currentWidth.trans_le ((UScalar.le_equiv _ _).mp fits))).val =
        CanonicalTranscriptSampler.candidate p step.1.1 := by
      rw [maskedValue_nat, mask]
      have decoded : decodeBytes current.val = TranscriptFrame.fromLittleEndian step.1.1 :=
        decode_toSlice _ _
      rw [decoded]
      rfl
    have bytes : current.val.map (fun byte => byte.bv.toFin) = step.1.1 := by
      change List.map (fun byte : U8 => byte.bv.toFin)
        (step.1.1.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte))) = _
      rw [List.map_map]
      exact List.map_id _
    change (if CanonicalTranscriptSampler.candidate p step.1.1 < p then
      (CanonicalTranscriptSampler.completed step.1.1 step.1.2, step.2)
      else (CanonicalTranscriptSampler.prepend step.1.1
        (CanonicalTranscriptSampler.executePrefix p fuel step.1.2 world).1,
        step.2 ++ (CanonicalTranscriptSampler.executePrefix p fuel step.1.2 world).2)).1.accepted = some raw at finished
    have execution : CanonicalTranscriptSampler.executePrefix p (fuel + 1) phase world =
        if CanonicalTranscriptSampler.candidate p step.1.1 < p then
          (CanonicalTranscriptSampler.completed step.1.1 step.1.2, step.2)
        else (CanonicalTranscriptSampler.prepend step.1.1
          (CanonicalTranscriptSampler.executePrefix p fuel step.1.2 world).1,
          step.2 ++ (CanonicalTranscriptSampler.executePrefix p fuel step.1.2 world).2) := rfl
    rw [execution]
    by_cases good : CanonicalTranscriptSampler.candidate p step.1.1 < p
    · rw [ite_eq_left good] at finished ⊢
      have rawEq : step.1.1 = raw := Option.some.inj finished
      have below : maskedValue sampler current (currentWidth.trans_le ((UScalar.le_equiv _ _).mp fits)) < sampler.p := by
        apply (UScalar.lt_equiv _ _).mpr
        rwa [scalar, pEq]
      refine ⟨[current], _, SuccessfulReads.accepted phase step.1.2 current currentWidth returned below, ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, bytes, CanonicalTranscriptSampler.completed]
      · rwa [rawEq] at scalar
    · rw [ite_eq_right good] at finished ⊢
      obtain ⟨chunks, value, trace, rawLog, result⟩ := ih step.1.2 finished
      have above : ¬ maskedValue sampler current (currentWidth.trans_le ((UScalar.le_equiv _ _).mp fits)) < sampler.p := by
        intro below
        have natural := (UScalar.lt_equiv _ _).mp below
        rw [scalar, pEq] at natural
        exact good natural
      refine ⟨current :: chunks, value, SuccessfulReads.rejected phase step.1.2 current currentWidth returned above trace,
        ?_, result⟩
      simp only [List.map_cons, bytes, rawLog, CanonicalTranscriptSampler.prepend]

/-- On a completed canonical prefix the diagnostic sampler returns the
canonical numeric value and the phase reached by the same reader. -/
theorem phase_callback_sample (sampler : CanonicalSampler) (world : World)
    (p fuel : ℕ) (phase : FieldPhase) (raw : Input)
    (pEq : sampler.p.val = p) (mask : sampler.mask.val = CanonicalByteSampler.nativeMask p)
    (width : sampler.bytes.val = CanonicalByteSampler.byteCount p)
    (fits : sampler.bytes ≤ 16#usize)
    (finished : (CanonicalTranscriptSampler.executePrefix p fuel phase world).1.accepted = some raw) :
    let outcome := (CanonicalTranscriptSampler.executePrefix p fuel phase world).1
    let small : CanonicalByteSampler.byteCount p ≤ 16 := width ▸ (UScalar.le_equiv _ _).mp fits
    ∃ value : U128, CanonicalSampler.sample
        (phaseCallback world (CanonicalByteSampler.byteCount p) small) sampler phase =
          .ok (value, outcome.phase) ∧
      value.val = CanonicalTranscriptSampler.candidate p raw := by
  obtain ⟨_, value, trace, _, output⟩ :=
    phase_callback_completed sampler world p fuel phase raw pEq mask width fits finished
  exact ⟨value, sample_of_successful_reads trace, output⟩

/-- A successful diagnostic trace of the shared reader reconstructs
the canonical retry prefix at exactly the number of recorded chunks. -/
theorem phase_trace_replay (sampler : CanonicalSampler) (world : World)
    (p : ℕ) (pEq : sampler.p.val = p) (mask : sampler.mask.val = CanonicalByteSampler.nativeMask p)
    (width : sampler.bytes.val = CanonicalByteSampler.byteCount p)
    (fits : sampler.bytes ≤ 16#usize)
    {start final : FieldPhase} {chunks : List (Slice U8)} {value : U128}
    (trace : SuccessfulReads (phaseCallback world (CanonicalByteSampler.byteCount p)
      (width ▸ (UScalar.le_equiv _ _).mp fits)) sampler fits start chunks value final) :
    let outcome := (CanonicalTranscriptSampler.executePrefix p chunks.length start world).1
    ∃ raw, outcome.accepted = some raw ∧ outcome.phase = final ∧
      chunks.map (fun chunk => chunk.val.map (fun byte => byte.bv.toFin)) = outcome.chunks ∧
      value.val = CanonicalTranscriptSampler.candidate p raw := by
  let count := CanonicalByteSampler.byteCount p
  let small : count ≤ 16 := by
    change CanonicalByteSampler.byteCount p ≤ 16
    rw [← width]
    exact (UScalar.le_equiv _ _).mp fits
  let draw := fun phase => (NativeTranscript.drawField world phase count).run
  have read_facts (state next : FieldPhase) (slice : Slice U8)
      (sliceWidth : slice.length = sampler.bytes.val)
      (read : ∀ input, input.length = sampler.bytes.val →
        (phaseCallback world count small).call_mut state input = .ok ((), next, slice)) :
      (draw state).1.2 = next ∧ slice.val.map (fun byte => byte.bv.toFin) = (draw state).1.1 ∧
      (maskedValue sampler slice (sliceWidth.trans_le ((UScalar.le_equiv _ _).mp fits))).val =
        CanonicalTranscriptSampler.candidate p (draw state).1.1 := by
    have readResult : Result.ok ((), (draw state).1.2, drawSlice world state count small) =
        .ok ((), next, slice) := read slice sliceWidth
    injection readResult with tuple
    have nextEq : (draw state).1.2 = next := congrArg (fun t : Unit × FieldPhase × Slice U8 => t.2.1) tuple
    have sliceEq : drawSlice world state count small = slice :=
      congrArg (fun t : Unit × FieldPhase × Slice U8 => t.2.2) tuple
    refine ⟨nextEq, ?_, ?_⟩
    · rw [← sliceEq]
      change List.map (fun byte : U8 => byte.bv.toFin)
        ((draw state).1.1.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte))) = _
      rw [List.map_map]
      exact List.map_id _
    · rw [maskedValue_nat, mask, ← sliceEq]
      have decoded : decodeBytes (drawSlice world state count small).val =
          TranscriptFrame.fromLittleEndian (draw state).1.1 := decode_toSlice _ _
      rw [decoded]
      rfl
  have step (state : FieldPhase) (fuel : ℕ) :
      CanonicalTranscriptSampler.executePrefix p (fuel + 1) state world =
        if CanonicalTranscriptSampler.candidate p (draw state).1.1 < p then
          (CanonicalTranscriptSampler.completed (draw state).1.1 (draw state).1.2, (draw state).2)
        else (CanonicalTranscriptSampler.prepend (draw state).1.1
          (CanonicalTranscriptSampler.executePrefix p fuel (draw state).1.2 world).1,
          (draw state).2 ++ (CanonicalTranscriptSampler.executePrefix p fuel (draw state).1.2 world).2) := rfl
  dsimp only
  induction trace with
  | accepted state next slice sliceWidth read below =>
    obtain ⟨nextEq, bytes, scalar⟩ := read_facts state next slice sliceWidth read
    have good := (UScalar.lt_equiv _ _).mp below
    rw [scalar, pEq] at good
    rw [show [slice].length = 0 + 1 from rfl, step, ite_eq_left good]
    refine ⟨(draw state).1.1, rfl, nextEq, ?_, scalar⟩
    simp only [List.map_cons, List.map_nil, bytes, CanonicalTranscriptSampler.completed]
  | rejected state next slice sliceWidth read above rest ih =>
    obtain ⟨nextEq, bytes, scalar⟩ := read_facts state next slice sliceWidth read
    have bad : ¬ CanonicalTranscriptSampler.candidate p (draw state).1.1 < p := by
      intro under
      apply above
      apply (UScalar.lt_equiv _ _).mpr
      rwa [scalar, pEq]
    rw [List.length_cons, step, ite_eq_right bad, nextEq]
    obtain ⟨raw, accepted, finalPhase, rawLog, output⟩ := ih
    refine ⟨raw, accepted, finalPhase, ?_, output⟩
    simp only [List.map_cons, bytes, rawLog, CanonicalTranscriptSampler.prepend]

/-- The diagnostic sampler and the canonical transcript agree on
successful results and on the exact final phase. -/
theorem phase_callback_success_iff (sampler : CanonicalSampler) (world : World)
    (p : ℕ) (pEq : sampler.p.val = p) (mask : sampler.mask.val = CanonicalByteSampler.nativeMask p)
    (width : sampler.bytes.val = CanonicalByteSampler.byteCount p)
    (fits : sampler.bytes ≤ 16#usize) (start final : FieldPhase) (value : U128) :
    let small : CanonicalByteSampler.byteCount p ≤ 16 := width ▸ (UScalar.le_equiv _ _).mp fits
    CanonicalSampler.sample (phaseCallback world (CanonicalByteSampler.byteCount p) small) sampler start =
      .ok (value, final) ↔
      ∃ fuel raw,
        let outcome := (CanonicalTranscriptSampler.executePrefix p fuel start world).1
        outcome.accepted = some raw ∧ outcome.phase = final ∧
          value.val = CanonicalTranscriptSampler.candidate p raw := by
  intro small
  constructor
  · intro success
    have reader : ∀ phase, ∃ (next : FieldPhase) (raw : Slice U8), raw.length = sampler.bytes.val ∧
        ∀ input, input.length = sampler.bytes.val →
          (phaseCallback world (CanonicalByteSampler.byteCount p) small).call_mut phase input =
            .ok ((), next, raw) := by
      intro phase
      refine ⟨(NativeTranscript.drawField world phase (CanonicalByteSampler.byteCount p)).run.1.2,
        drawSlice world phase (CanonicalByteSampler.byteCount p) small, ?_, fun _ _ => rfl⟩
      change ((NativeTranscript.drawField world phase (CanonicalByteSampler.byteCount p)).run.1.1.map
        (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte))).length = _
      rw [List.length_map, width]
      exact InputIndexedOracle.bytes_length _ _ _ _
    obtain ⟨chunks, trace⟩ := (sample_success_iff fits reader start final value).mp success
    obtain ⟨raw, accepted, phase, _, output⟩ :=
      phase_trace_replay sampler world p pEq mask width fits trace
    exact ⟨chunks.length, raw, accepted, phase, output⟩
  · rintro ⟨fuel, raw, accepted, phase, output⟩
    obtain ⟨returned, success, exactValue⟩ :=
      phase_callback_sample sampler world p fuel start raw pEq mask width fits accepted
    have same : returned = value := UScalar.eq_of_val_eq (exactValue.trans output.symm)
    rw [same, phase] at success
    exact success

/-- Repeated calls to the diagnostic sampler share the same field reader. -/
def sampleCoefficients (sampler : CanonicalSampler) (callback : MutSliceFnMut FieldPhase (Slice U8) Unit) :
    ℕ → FieldPhase → Result (List U128 × FieldPhase)
  | 0, phase => .ok ([], phase)
  | count + 1, phase => do
      let (value, next) ← CanonicalSampler.sample callback sampler phase
      let (rest, final) ← sampleCoefficients sampler callback count next
      .ok (value :: rest, final)

/-- One fuel witness per coefficient suffices to describe a completed
canonical vector. Each witness counts rejected and accepted reads. -/
def completedCoefficients (p : ℕ) (world : World) : List ℕ → FieldPhase →
    Option (List ℕ × FieldPhase)
  | [], phase => some ([], phase)
  | fuel :: rest, phase => do
      let outcome := (CanonicalTranscriptSampler.executePrefix p fuel phase world).1
      let raw ← outcome.accepted
      let (tail, final) ← completedCoefficients p world rest outcome.phase
      some (CanonicalTranscriptSampler.candidate p raw :: tail, final)

theorem phase_callback_coefficients_iff (sampler : CanonicalSampler) (world : World)
    (p : ℕ) (pEq : sampler.p.val = p) (mask : sampler.mask.val = CanonicalByteSampler.nativeMask p)
    (width : sampler.bytes.val = CanonicalByteSampler.byteCount p)
    (fits : sampler.bytes ≤ 16#usize) (count : ℕ)
    (start final : FieldPhase) (values : List U128) :
    let small : CanonicalByteSampler.byteCount p ≤ 16 := width ▸ (UScalar.le_equiv _ _).mp fits
    sampleCoefficients sampler (phaseCallback world (CanonicalByteSampler.byteCount p) small) count start =
      .ok (values, final) ↔
      ∃ fuels : List ℕ, fuels.length = count ∧
        completedCoefficients p world fuels start = some (values.map UScalar.val, final) := by
  intro small
  let callback := phaseCallback world (CanonicalByteSampler.byteCount p) small
  change sampleCoefficients sampler callback count start = _ ↔ _
  induction count generalizing start final values with
  | zero =>
    constructor
    · intro success
      have equal : ([], start) = (values, final) := Result.ok.inj success
      cases equal
      exact ⟨[], rfl, rfl⟩
    · rintro ⟨fuels, length, completed⟩
      have empty : fuels = [] := List.length_eq_zero_iff.mp length
      subst fuels
      obtain ⟨noValues, samePhase⟩ := Prod.mk.inj (Option.some.inj completed)
      have valuesEmpty : values = [] := List.map_eq_nil_iff.mp noValues.symm
      subst values
      cases samePhase
      rfl
  | succ count ih =>
    constructor
    · intro success
      cases first : CanonicalSampler.sample callback sampler start with
      | fail error => simp [sampleCoefficients, first] at success
      | div => simp [sampleCoefficients, first] at success
      | ok pair =>
        obtain ⟨head, next⟩ := pair
        cases tail : sampleCoefficients sampler callback count next with
        | fail error => simp [sampleCoefficients, first, tail] at success
        | div => simp [sampleCoefficients, first, tail] at success
        | ok rest =>
          obtain ⟨rest, ending⟩ := rest
          have equal : (head :: rest, ending) = (values, final) := Result.ok.inj (by
            simpa only [sampleCoefficients, first, tail, bind_tc_ok] using success)
          obtain ⟨sameValues, sameFinal⟩ := Prod.mk.inj equal
          obtain ⟨fuel, raw, accepted, phase, output⟩ :=
            (phase_callback_success_iff sampler world p pEq mask width fits start next head).mp first
          obtain ⟨fuels, length, completed⟩ := (ih next ending rest).mp tail
          refine ⟨fuel :: fuels, by simp [length], ?_⟩
          simp only [completedCoefficients, accepted, Option.bind_eq_bind, Option.bind_some, phase, completed]
          rw [← output, ← sameValues, sameFinal]
          rfl
    · rintro ⟨fuels, length, completed⟩
      cases fuels with
      | nil => simp at length
      | cons fuel fuels =>
        have tailLength : fuels.length = count := Nat.succ.inj length
        let outcome := (CanonicalTranscriptSampler.executePrefix p fuel start world).1
        cases accepted : outcome.accepted with
        | none => simp [completedCoefficients, outcome, accepted] at completed
        | some raw =>
          cases tail : completedCoefficients p world fuels outcome.phase with
          | none => simp [completedCoefficients, outcome, accepted, tail] at completed
          | some rest =>
            obtain ⟨rest, ending⟩ := rest
            change (do
              let chunk ← outcome.accepted
              let (result, last) ← completedCoefficients p world fuels outcome.phase
              some (CanonicalTranscriptSampler.candidate p chunk :: result, last)) = _ at completed
            have equal : (CanonicalTranscriptSampler.candidate p raw :: rest, ending) =
                (values.map UScalar.val, final) := Option.some.inj (by
                  simpa only [accepted, Option.bind_eq_bind, Option.bind_some, tail] using completed)
            cases values with
            | nil => simp at equal
            | cons head values =>
              have heads := Prod.mk.inj equal
              have words := List.cons.inj heads.1
              have first := (phase_callback_success_iff sampler world p pEq mask width fits
                start outcome.phase head).mpr ⟨fuel, raw, accepted, rfl, words.1.symm⟩
              have later := (ih outcome.phase ending values).mpr ⟨fuels, tailLength, by rwa [← words.2]⟩
              change CanonicalSampler.sample callback sampler start = .ok (head, outcome.phase) at first
              simp only [sampleCoefficients, first, later, bind_tc_ok]
              rw [heads.2]

/-- The verifier's shared retry counter advances exactly one coefficient
during the observed attempts of a completed scalar prefix. -/
theorem field_vector_one_coefficient (p fuel : ℕ) (world : World)
    (state : NativeFieldVector.State) (raw : Input) (pending : state.remaining ≠ 0)
    (finished : (CanonicalTranscriptSampler.executePrefix p fuel state.phase world).1.accepted = some raw) :
    let scalar := CanonicalTranscriptSampler.executePrefix p fuel state.phase world
    NativeFieldVector.execute p scalar.1.chunks.length state world =
      (NativeFieldVector.advance p state scalar.1, scalar.2) := by
  dsimp only
  induction fuel generalizing state with
  | zero => simp [CanonicalTranscriptSampler.executePrefix, CanonicalTranscriptSampler.paused] at finished
  | succ fuel ih =>
    let draw := (NativeTranscript.drawField world state.phase (CanonicalByteSampler.byteCount p)).run
    let guard := CanonicalTranscriptSampler.candidate p draw.1.1 < p
    have scalarStep (fuel : ℕ) :
        CanonicalTranscriptSampler.executePrefix p (fuel + 1) state.phase world =
          if guard then (CanonicalTranscriptSampler.completed draw.1.1 draw.1.2, draw.2)
          else let tail := CanonicalTranscriptSampler.executePrefix p fuel draw.1.2 world
            (CanonicalTranscriptSampler.prepend draw.1.1 tail.1, draw.2 ++ tail.2) := rfl
    by_cases good : guard
    · rw [scalarStep, ite_eq_left good]
      change NativeFieldVector.execute p 1 state world = _
      rw [NativeFieldVector.execute, ite_eq_right pending, scalarStep, ite_eq_left good]
      simp [NativeFieldVector.execute]
    · rw [scalarStep, ite_eq_right good] at finished ⊢
      let trial := CanonicalTranscriptSampler.prepend draw.1.1 (CanonicalTranscriptSampler.paused draw.1.2)
      let next := NativeFieldVector.advance p state trial
      have nextPhase : next.phase = draw.1.2 := rfl
      have nextRemaining : next.remaining = state.remaining := rfl
      have one : (CanonicalTranscriptSampler.executePrefix p 1 state.phase world) = (trial, draw.2) := by
        rw [show 1 = 0 + 1 from rfl, scalarStep, ite_eq_right good]
        rfl
      let tail := CanonicalTranscriptSampler.executePrefix p fuel draw.1.2 world
      have accepted : tail.1.accepted = some raw := finished
      have runTail := ih next (nextRemaining ▸ pending) (by rw [nextPhase]; exact accepted)
      rw [nextPhase] at runTail
      have advance : NativeFieldVector.advance p next tail.1 =
          NativeFieldVector.advance p state (CanonicalTranscriptSampler.prepend draw.1.1 tail.1) := by
        simp only [next, trial, NativeFieldVector.advance, CanonicalTranscriptSampler.prepend,
          CanonicalTranscriptSampler.paused, accepted]
        congr 1
        exact List.append_assoc _ _ _
      change NativeFieldVector.execute p (tail.1.chunks.length + 1) state world = _
      rw [NativeFieldVector.execute, ite_eq_right pending, one]
      change ((NativeFieldVector.execute p tail.1.chunks.length next world).1,
        draw.2 ++ (NativeFieldVector.execute p tail.1.chunks.length next world).2) = _
      rw [runTail, advance]

/-- The raw chunks and oracle observations in a segmented vector run. -/
def coefficientTrace (p : ℕ) (world : World) : List ℕ → FieldPhase →
    List Input × List NativeTranscript.Observation
  | [], _ => ([], [])
  | fuel :: rest, phase =>
    let scalar := CanonicalTranscriptSampler.executePrefix p fuel phase world
    let tail := coefficientTrace p world rest scalar.1.phase
    (scalar.1.chunks ++ tail.1, scalar.2 ++ tail.2)

/-- All completed coefficients can be replayed with a single verifier
fuel bound, preserving the ordered values and final field phase. -/
theorem completed_coefficients_vector (p : ℕ) (world : World) (fuels : List ℕ)
    (state : NativeFieldVector.State) (values : List ℕ) (final : FieldPhase)
    (count : state.remaining = fuels.length)
    (completed : completedCoefficients p world fuels state.phase = some (values, final)) :
    ∃ fuel : ℕ,
      let outcome := (NativeFieldVector.execute p fuel state world).1
      let trace := coefficientTrace p world fuels state.phase
      outcome.remaining = 0 ∧ outcome.values = state.values ++ values ∧ outcome.phase = final ∧
      outcome.chunks = state.chunks ++ trace.1 ∧ (NativeFieldVector.execute p fuel state world).2 = trace.2 := by
  induction fuels generalizing state values final with
  | nil =>
    have same : ([], state.phase) = (values, final) := Option.some.inj completed
    obtain ⟨valueEq, phaseEq⟩ := Prod.mk.inj same
    exact ⟨0, count, by rw [← valueEq, List.append_nil]; rfl, phaseEq, (List.append_nil _).symm, rfl⟩
  | cons first fuels ih =>
    let scalar := CanonicalTranscriptSampler.executePrefix p first state.phase world
    cases found : scalar.1.accepted with
    | none =>
      have absent : (CanonicalTranscriptSampler.executePrefix p first state.phase world).1.accepted = none := found
      simp [completedCoefficients, absent] at completed
    | some raw =>
      let next := NativeFieldVector.advance p state scalar.1
      have pending : state.remaining ≠ 0 := by simp only [List.length_cons] at count; omega
      have one := field_vector_one_coefficient p first world state raw pending found
      have remaining : next.remaining = fuels.length := by
        simp only [next, NativeFieldVector.advance, found]
        simp only [List.length_cons] at count
        omega
      have append : next.values = state.values ++ [CanonicalTranscriptSampler.candidate p raw] := by
        simp only [next, NativeFieldVector.advance, found]
      have phase : next.phase = scalar.1.phase := by
        simp only [next, NativeFieldVector.advance, found]
      cases tail : completedCoefficients p world fuels next.phase with
      | none =>
        have absent : completedCoefficients p world fuels scalar.1.phase = none := phase ▸ tail
        have accepted : (CanonicalTranscriptSampler.executePrefix p first state.phase world).1.accepted = some raw := found
        have absent' : completedCoefficients p world fuels
            (CanonicalTranscriptSampler.executePrefix p first state.phase world).1.phase = none := absent
        simp [completedCoefficients, accepted, absent'] at completed
      | some pair =>
        obtain ⟨tailValues, endPhase⟩ := pair
        have accepted : (CanonicalTranscriptSampler.executePrefix p first state.phase world).1.accepted = some raw := found
        have tail' : completedCoefficients p world fuels
            (CanonicalTranscriptSampler.executePrefix p first state.phase world).1.phase = some (tailValues, endPhase) := phase ▸ tail
        have same : (CanonicalTranscriptSampler.candidate p raw :: tailValues, endPhase) = (values, final) :=
          Option.some.inj (by simpa [completedCoefficients, accepted, tail'] using completed)
        obtain ⟨valueEq, phaseEq⟩ := Prod.mk.inj same
        obtain ⟨fuel, done, valueTail, finished, chunksTail, logTail⟩ := ih next tailValues endPhase remaining tail
        have chunks : next.chunks = state.chunks ++ scalar.1.chunks := by
          simp only [next, NativeFieldVector.advance, found]
        refine ⟨scalar.1.chunks.length + fuel, ?_⟩
        rw [NativeFieldVector.execute_add, one]
        refine ⟨done, ?_, finished.trans phaseEq, ?_, ?_⟩
        · rw [valueTail, append, List.append_assoc, List.singleton_append, valueEq]
        · rw [chunksTail, chunks, List.append_assoc, phase]
          rfl
        · change scalar.2 ++ (NativeFieldVector.execute p fuel next world).2 =
            (coefficientTrace p world (first :: fuels) state.phase).2
          rw [logTail, phase]
          rfl

theorem diagnostic_coefficients_replay (sampler : CanonicalSampler) (world : World)
    (p : ℕ) (pEq : sampler.p.val = p) (mask : sampler.mask.val = CanonicalByteSampler.nativeMask p)
    (width : sampler.bytes.val = CanonicalByteSampler.byteCount p)
    (fits : sampler.bytes ≤ 16#usize) (count : ℕ)
    (start final : FieldPhase) (values : List U128)
    (success : sampleCoefficients sampler
      (phaseCallback world (CanonicalByteSampler.byteCount p) (width ▸ (UScalar.le_equiv _ _).mp fits))
      count start = .ok (values, final)) :
    ∃ fuel : ℕ,
      let outcome := (NativeFieldVector.execute p fuel (NativeFieldVector.initial start count) world).1
      outcome.remaining = 0 ∧ outcome.values = values.map UScalar.val ∧ outcome.phase = final := by
  obtain ⟨fuels, length, completed⟩ :=
    (phase_callback_coefficients_iff sampler world p pEq mask width fits count start final values).mp success
  obtain ⟨fuel, done, ordered, ending, _, _⟩ :=
    completed_coefficients_vector p world fuels (NativeFieldVector.initial start count)
      (values.map UScalar.val) final length.symm completed
  exact ⟨fuel, done, ordered, ending⟩

/-- A completed verifier vector splits into one completed retry prefix
per coefficient. Rejection extends the first prefix without advancing
the coefficient index. -/
theorem field_vector_completed_coefficients (p fuel : ℕ) (world : World)
    (state : NativeFieldVector.State)
    (complete : (NativeFieldVector.execute p fuel state world).1.remaining = 0) :
    let outcome := (NativeFieldVector.execute p fuel state world).1
    ∃ (fuels : List ℕ) (values : List ℕ), fuels.length = state.remaining ∧
      completedCoefficients p world fuels state.phase = some (values, outcome.phase) ∧
      outcome.values = state.values ++ values := by
  dsimp only
  induction fuel generalizing state with
  | zero =>
    exact ⟨[], [], complete.symm, rfl, (List.append_nil _).symm⟩
  | succ fuel ih =>
    by_cases done : state.remaining = 0
    · rw [NativeFieldVector.execute_complete _ _ _ _ done]
      exact ⟨[], [], done.symm, rfl, (List.append_nil _).symm⟩
    · simp only [NativeFieldVector.execute, ite_eq_right done] at complete ⊢
      let trial := CanonicalTranscriptSampler.executePrefix p 1 state.phase world
      let next := NativeFieldVector.advance p state trial.1
      obtain ⟨fuels, values, count, completed, ordered⟩ := ih next complete
      cases accepted : trial.1.accepted with
      | some raw =>
        have remaining : next.remaining = state.remaining - 1 := by
          simp only [next, NativeFieldVector.advance, accepted]
        have phase : next.phase = trial.1.phase := by
          simp only [next, NativeFieldVector.advance, accepted]
        have append : next.values = state.values ++ [CanonicalTranscriptSampler.candidate p raw] := by
          simp only [next, NativeFieldVector.advance, accepted]
        refine ⟨1 :: fuels, CanonicalTranscriptSampler.candidate p raw :: values, ?_, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · change (do
            let result ← trial.1.accepted
            let (tail, final) ← completedCoefficients p world fuels trial.1.phase
            some (CanonicalTranscriptSampler.candidate p result :: tail, final)) =
              some (_, (NativeFieldVector.execute p fuel next world).1.phase)
          simp only [accepted, Option.bind_eq_bind, Option.bind_some, ← phase, completed]
        · rw [ordered, append, List.append_assoc, List.singleton_append]
      | none =>
        have remaining : next.remaining = state.remaining := by
          simp only [next, NativeFieldVector.advance, accepted]
        have phase : next.phase = trial.1.phase := by
          simp only [next, NativeFieldVector.advance, accepted]
        have retained : next.values = state.values := by
          simp only [next, NativeFieldVector.advance, accepted]
        cases fuels with
        | nil => simp [remaining, done] at count
        | cons first rest =>
          let draw := (NativeTranscript.drawField world state.phase (CanonicalByteSampler.byteCount p)).run
          have rejected : ¬ CanonicalTranscriptSampler.candidate p draw.1.1 < p := by
            intro below
            have firstTrial : trial = (CanonicalTranscriptSampler.completed draw.1.1 draw.1.2, draw.2) := by
              change (if CanonicalTranscriptSampler.candidate p draw.1.1 < p then
                (CanonicalTranscriptSampler.completed draw.1.1 draw.1.2, draw.2)
                else _) = _
              rw [ite_eq_left below]
            rw [firstTrial, CanonicalTranscriptSampler.completed] at accepted
            contradiction
          have afterReject (extra : ℕ) :
              CanonicalTranscriptSampler.executePrefix p (extra + 1) state.phase world =
                let tail := CanonicalTranscriptSampler.executePrefix p extra draw.1.2 world
                (CanonicalTranscriptSampler.prepend draw.1.1 tail.1, draw.2 ++ tail.2) := by
            change (if CanonicalTranscriptSampler.candidate p draw.1.1 < p then _ else _) = _
            rw [ite_eq_right rejected]
          have nextPhase : next.phase = draw.1.2 := by
            rw [phase]
            change (CanonicalTranscriptSampler.executePrefix p (0 + 1) state.phase world).1.phase = _
            rw [afterReject]
            rfl
          refine ⟨(first + 1) :: rest, values, count.trans remaining, ?_, ordered.trans (by rw [retained])⟩
          unfold completedCoefficients
          rw [afterReject]
          simp only [CanonicalTranscriptSampler.prepend, ← nextPhase]
          exact completed

theorem diagnostic_coefficients_vector_iff (sampler : CanonicalSampler) (world : World)
    (p : ℕ) (pEq : sampler.p.val = p) (mask : sampler.mask.val = CanonicalByteSampler.nativeMask p)
    (width : sampler.bytes.val = CanonicalByteSampler.byteCount p)
    (fits : sampler.bytes ≤ 16#usize) (count : ℕ)
    (start final : FieldPhase) (values : List U128) :
    let small : CanonicalByteSampler.byteCount p ≤ 16 := width ▸ (UScalar.le_equiv _ _).mp fits
    sampleCoefficients sampler (phaseCallback world (CanonicalByteSampler.byteCount p) small) count start =
      .ok (values, final) ↔
      ∃ fuel : ℕ,
        let outcome := (NativeFieldVector.execute p fuel (NativeFieldVector.initial start count) world).1
        outcome.remaining = 0 ∧ outcome.values = values.map UScalar.val ∧ outcome.phase = final := by
  intro small
  constructor
  · exact diagnostic_coefficients_replay sampler world p pEq mask width fits count start final values
  · rintro ⟨fuel, done, ordered, ending⟩
    obtain ⟨fuels, words, length, completed, retained⟩ :=
      field_vector_completed_coefficients p fuel world (NativeFieldVector.initial start count) done
    change (NativeFieldVector.execute p fuel (NativeFieldVector.initial start count) world).1.values =
      [] ++ words at retained
    rw [List.nil_append] at retained
    refine (phase_callback_coefficients_iff sampler world p pEq mask width fits count start final values).mpr
      ⟨fuels, length, ?_⟩
    rwa [← retained, ordered, ending] at completed

/-- A completed diagnostic field request emits exactly the verifier's
receipt, including the digest query over every rejected and accepted
chunk. The Rust u128 receipt counter is exact under the length bound. -/
theorem diagnostic_field_request (sampler : CanonicalSampler) (world : World)
    (p : ℕ) (pEq : sampler.p.val = p) (mask : sampler.mask.val = CanonicalByteSampler.nativeMask p)
    (width : sampler.bytes.val = CanonicalByteSampler.byteCount p)
    (fits : sampler.bytes ≤ 16#usize) (count : ℕ)
    (parent : NativeTranscript.Transcript) (label : Input) (final : FieldPhase) (values : List U128)
    (length : final.consumed.length < 2 ^ 128)
    (success : sampleCoefficients sampler
      (phaseCallback world (CanonicalByteSampler.byteCount p) (width ▸ (UScalar.le_equiv _ _).mp fits))
      count (NativeTranscript.beginField parent label p count).run.1 = .ok (values, final)) :
    let started := (NativeTranscript.beginField parent label p count).run
    ∃ (fuels : List ℕ) (fuel : ℕ),
      let executed := NativeFieldVector.execute p fuel (NativeFieldVector.initial started.1 count) world
      let trace := coefficientTrace p world fuels started.1
      let recorded := (CanonicalTranscriptSampler.rustFieldReceipt world [] trace.1).run
      fuels.length = count ∧ completedCoefficients p world fuels started.1 = some (values.map UScalar.val, final) ∧
      executed.1.values = values.map UScalar.val ∧ executed.1.phase = final ∧
      executed.1.chunks = trace.1 ∧
      (OracleProgram.run (NativeFieldVector.request p fuel parent label count) world).run =
        (.finished executed.1 (NativeTranscript.absorb final.pending 5 final.label recorded.1),
          started.2 ++ (trace.2 ++ recorded.2)) := by
  intro started
  obtain ⟨fuels, countMatches, completed⟩ :=
    (phase_callback_coefficients_iff sampler world p pEq mask width fits count started.1 final values).mp success
  let initial := NativeFieldVector.initial started.1 count
  obtain ⟨fuel, complete, ordered, ending, rawChunks, logEq⟩ :=
    completed_coefficients_vector p world fuels initial (values.map UScalar.val) final countMatches.symm completed
  change (NativeFieldVector.execute p fuel initial world).1.values = [] ++ values.map UScalar.val at ordered
  change (NativeFieldVector.execute p fuel initial world).1.chunks = [] ++ (coefficientTrace p world fuels started.1).1 at rawChunks
  rw [List.nil_append] at ordered rawChunks
  let executed := NativeFieldVector.execute p fuel initial world
  have retained : executed.1.phase.consumed = executed.1.chunks.flatten := by
    have initRetains : NativeFieldVector.Retains [] initial := rfl
    have same := NativeFieldVector.retains p fuel [] initial world initRetains
    change executed.1.phase.consumed = [] ++ executed.1.chunks.flatten at same
    simpa only [List.nil_append] using same
  have fitsWord : 0 + executed.1.chunks.flatten.length < 2 ^ 128 := by
    rw [zero_add, ← retained]
    change executed.1.phase = final at ending
    rwa [ending]
  have receipt := CanonicalTranscriptSampler.rustFieldReceipt_eq world [] executed.1.chunks fitsWord
  rw [List.nil_append, ← retained] at receipt
  refine ⟨fuels, fuel, countMatches, completed, ordered, ending, rawChunks, ?_⟩
  rw [NativeFieldVector.run_request]
  change ((NativeFieldVector.driveExecute p fuel initial world).1,
    started.2 ++ (NativeFieldVector.driveExecute p fuel initial world).2) = _
  simp only [NativeFieldVector.driveExecute, NativeFieldVector.finishExecute]
  change executed.1.remaining = 0 at complete
  rw [ite_eq_left complete]
  simp only [NativeTranscript.finishField, ObservationReplay.run_bind, CanonicalTranscriptSampler.run_pure,
    List.append_nil]
  rw [← rawChunks, receipt, logEq]
  change executed.1.phase = final at ending
  rw [ending]
  rfl

private theorem decode_bitvec_bytes (bytes : List (BitVec 8)) :
    TranscriptFrame.fromLittleEndian (bytes.map BitVec.toFin) =
      (BitVec.fromLEBytes bytes).toNat := by
  have unpack := fromLEBytes_nat (bytes.map (fun byte => UScalar.mk (ty := .U8) byte))
  rw [List.map_map] at unpack
  change (BitVec.fromLEBytes (bytes.map id)).toNat =
    decodeBytes (bytes.map (fun byte => UScalar.mk (ty := .U8) byte)) at unpack
  rw [List.map_id] at unpack
  rw [unpack]
  clear unpack
  induction bytes with
  | nil => rfl
  | cons head rest ih =>
    change head.toNat + 256 * TranscriptFrame.fromLittleEndian (rest.map BitVec.toFin) =
      head.toNat + 256 * decodeBytes (rest.map (fun byte => UScalar.mk (ty := .U8) byte))
    rw [ih]

private theorem bitvec_le_bytes (n : ℕ) (word : BitVec (8 * n)) :
    word.toLEBytes.map BitVec.toFin = TranscriptFrame.littleEndian n word.toNat := by
  have complete := congrArg BitVec.toNat (BitVec.fromLEBytes_toLEBytes (by omega) word)
  rw [BitVec.toNat_cast] at complete
  have decoded := decode_bitvec_bytes word.toLEBytes
  rw [complete] at decoded
  have width : (word.toLEBytes.map BitVec.toFin).length = n := by
    rw [List.length_map, BitVec.toLEBytes_length]
    omega
  have restored := TranscriptFrame.littleEndian_fromLittleEndian (word.toLEBytes.map BitVec.toFin)
  rw [width, decoded] at restored
  exact restored.symm

/-- The fixed-width Rust byte encoders give the exact descriptor absorbed
at the start of a classical field request. -/
theorem field_descriptor_words (modulus : U128) (count : U64) :
    (core.num.U128.to_le_bytes modulus).val.map (fun byte => byte.bv.toFin) ++
      (core.num.U64.to_le_bytes count).val.map (fun byte => byte.bv.toFin) =
      TranscriptFrame.littleEndian 16 modulus.val ++ TranscriptFrame.littleEndian 8 count.val := by
  unfold core.num.U128.to_le_bytes core.num.U64.to_le_bytes
  rw [show ((modulus.bv.toLEBytes.map (fun byte : BitVec 8 => UScalar.mk (ty := .U8) byte)).map
      (fun byte => byte.bv.toFin)) = modulus.bv.toLEBytes.map BitVec.toFin by
        rw [List.map_map]; rfl,
      show ((count.bv.toLEBytes.map (fun byte : BitVec 8 => UScalar.mk (ty := .U8) byte)).map
      (fun byte => byte.bv.toFin)) = count.bv.toLEBytes.map BitVec.toFin by
        rw [List.map_map]; rfl,
      bitvec_le_bytes 16 modulus.bv, bitvec_le_bytes 8 count.bv]
  rfl

end HasteBootsSamplerDiagnostic
