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
def sampleCoefficients {State : Type} (sampler : CanonicalSampler)
    (callback : MutSliceFnMut State (Slice U8) Unit) : ℕ → State → Result (List U128 × State)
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

/-- A successful diagnostic callback collection for a linear query is a
completed draw of the modeled Goldilocks linear sampler at finite fuel. -/
theorem linear_query_callback_finished (sampler : CanonicalSampler) (world : World)
    (pEq : sampler.p.val = NativeFields.goldilocksModulus)
    (mask : sampler.mask.val = CanonicalByteSampler.nativeMask NativeFields.goldilocksModulus)
    (width : sampler.bytes.val = CanonicalByteSampler.byteCount NativeFields.goldilocksModulus)
    (fits : sampler.bytes ≤ 16#usize)
    (parent : NativeTranscript.Transcript) (columns : NativeUsizeMessage.Usize)
    (final : FieldPhase) (values : List U128) (receiptFits : final.consumed.length < 2^128)
    (success : sampleCoefficients sampler
      (phaseCallback world (CanonicalByteSampler.byteCount NativeFields.goldilocksModulus)
        (width ▸ (UScalar.le_equiv _ _).mp fits)) columns.val
      (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector
        (NativeGoldLinearSampling.request columns parent).label columns) = .ok (values, final)) :
    ∃ fuel state after,
      (OracleProgram.run (NativeGoldNttRelationSampling.sample fuel
        (NativeGoldLinearSampling.request columns parent)) world).run.1 = .finished state after ∧
      state.phase = final ∧ state.values = values.map UScalar.val ∧ state.values.length = columns.val := by
  let label := (NativeGoldLinearSampling.request columns parent).label
  let prepared := NativePrimeRequest.prepare parent .vector
  obtain ⟨fuels, fuel, _, _, ordered, phase, _, executed⟩ :=
    diagnostic_field_request sampler world NativeFields.goldilocksModulus pEq mask width fits columns.val
      prepared label final values receiptFits success
  let started := (NativeTranscript.beginField prepared label NativeFields.goldilocksModulus columns.val).run
  let state := (NativeFieldVector.execute NativeFields.goldilocksModulus fuel
    (NativeFieldVector.initial started.1 columns.val) world).1
  let trace := coefficientTrace NativeFields.goldilocksModulus world fuels started.1
  let recorded := (CanonicalTranscriptSampler.rustFieldReceipt world [] trace.1).run
  let after := NativeTranscript.absorb final.pending 5 final.label recorded.1
  have finished : (OracleProgram.run (NativePrimeRequest.request NativeFields.goldilocksModulus fuel
      parent .vector label columns) world).run.1 = .finished state after := by
    rw [NativePrimeRequest.request_eq_collector]
    exact congrArg Prod.fst executed
  have length := NativePrimeRequest.finished_length _ _ _ _ _ _ _ _ _ finished
  exact ⟨fuel, state, after, finished, phase, ordered, length⟩

def runLinearQueryCallback (world : World) (parent : NativeTranscript.Transcript)
    (columns : NativeUsizeMessage.Usize) : Result (List U128 × FieldPhase) := do
  let sampler ← CanonicalSampler.new 18446744069414584321#u128
  sampleCoefficients sampler
    (phaseCallback world (CanonicalByteSampler.byteCount NativeFields.goldilocksModulus) (by decide +kernel))
    columns.val (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector
      (NativeGoldLinearSampling.request columns parent).label columns)

theorem goldilocks_sampler_configuration :
    ∃ sampler, CanonicalSampler.new 18446744069414584321#u128 = .ok sampler ∧
      sampler.p.val = NativeFields.goldilocksModulus ∧
      sampler.mask.val = CanonicalByteSampler.nativeMask NativeFields.goldilocksModulus ∧
      sampler.bytes.val = CanonicalByteSampler.byteCount NativeFields.goldilocksModulus ∧
      sampler.bytes ≤ 16#usize := by
  let p := 18446744069414584321#u128
  have modulus : p.val = NativeFields.goldilocksModulus := rfl
  obtain ⟨sampler, constructed, selected, mask, bytes⟩ :=
    HasteBootsExtractedSamplerConstructor.constructor_exact p (by decide +kernel)
  have pEq : sampler.p.val = NativeFields.goldilocksModulus :=
    (congrArg UScalar.val selected).trans modulus
  have maskEq : sampler.mask.val = CanonicalByteSampler.nativeMask NativeFields.goldilocksModulus := by
    rw [mask, modulus, CanonicalByteSampler.nativeMask_eq]
    rfl
  have width : sampler.bytes.val = CanonicalByteSampler.byteCount NativeFields.goldilocksModulus := by
    rw [bytes, modulus]
    rfl
  have fits : sampler.bytes ≤ 16#usize := by
    apply (UScalar.le_equiv _ _).mpr
    change sampler.bytes.val ≤ 16
    rw [width]
    decide +kernel
  exact ⟨sampler, constructed, pEq, maskEq, width, fits⟩

/-- The extracted constructor supplies the Goldilocks mask and byte width
needed by the linear-query callback proof. -/
theorem constructed_linear_query_callback_finished (world : World) (parent : NativeTranscript.Transcript)
    (columns : NativeUsizeMessage.Usize) (final : FieldPhase) (values : List U128)
    (receiptFits : final.consumed.length < 2^128)
    (success : runLinearQueryCallback world parent columns = .ok (values, final)) :
    ∃ fuel state after,
      (OracleProgram.run (NativeGoldNttRelationSampling.sample fuel
        (NativeGoldLinearSampling.request columns parent)) world).run.1 = .finished state after ∧
      state.phase = final ∧ state.values = values.map UScalar.val ∧ state.values.length = columns.val := by
  obtain ⟨sampler, constructed, pEq, maskEq, width, fits⟩ := goldilocks_sampler_configuration
  apply linear_query_callback_finished sampler world pEq maskEq width fits parent columns final values receiptFits
  simpa only [runLinearQueryCallback, constructed, bind_tc_ok] using success

/-- A completed modeled linear draw also has a successful diagnostic
callback execution with the same values and final reader phase. -/
theorem constructed_linear_query_callback_iff (world : World) (parent : NativeTranscript.Transcript)
    (columns : NativeUsizeMessage.Usize) (final : FieldPhase) (values : List U128)
    (receiptFits : final.consumed.length < 2^128) :
    runLinearQueryCallback world parent columns = .ok (values, final) ↔
      ∃ fuel state after,
        (OracleProgram.run (NativeGoldNttRelationSampling.sample fuel
          (NativeGoldLinearSampling.request columns parent)) world).run.1 = .finished state after ∧
        state.phase = final ∧ state.values = values.map UScalar.val := by
  constructor
  · intro success
    obtain ⟨fuel, state, after, finished, phase, ordered, _⟩ :=
      constructed_linear_query_callback_finished world parent columns final values receiptFits success
    exact ⟨fuel, state, after, finished, phase, ordered⟩
  · rintro ⟨fuel, state, after, finished, phase, ordered⟩
    obtain ⟨sampler, constructed, pEq, maskEq, width, fits⟩ := goldilocks_sampler_configuration
    let start := NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector
      (NativeGoldLinearSampling.request columns parent).label columns
    let collected := (NativeFieldVector.execute NativeFields.goldilocksModulus fuel
      (NativeFieldVector.initial start columns.val) world).1
    have finalized : (NativeFieldVector.finishExecute world collected).1 = .finished state after := by
      simp only [NativeGoldNttRelationSampling.sample, NativePrimeRequest.request_eq_collector,
        NativeFieldVector.run_request, NativeFieldVector.driveExecute] at finished
      exact finished
    have complete : collected.remaining = 0 := by
      by_contra pending
      simp only [NativeFieldVector.finishExecute, ite_eq_right pending] at finalized
      cases finalized
    simp only [NativeFieldVector.finishExecute, complete, ite_true] at finalized
    obtain ⟨same, _⟩ := NativeFieldVector.Status.finished.inj finalized
    subst state
    have callback := (diagnostic_coefficients_vector_iff sampler world NativeFields.goldilocksModulus
      pEq maskEq width fits columns.val start final values).mpr ⟨fuel, complete, ordered, phase⟩
    simpa only [runLinearQueryCallback, constructed, bind_tc_ok] using callback

/-- If one-shot SHAKE prefixes agree on overlapping bytes, their suffix
after the reader offset is exactly the corresponding interval in the world. -/
theorem shake_prefix_interval (world : World) (squeeze : Input → Nat → Input)
    (prefixLength : ∀ input length, (squeeze input length).length = length)
    (coherent : ∀ input first last, first ≤ last → (squeeze input last).take first = squeeze input first)
    (byteAt : ∀ input position, (squeeze input (position + 1))[position]? =
      some (world (.inl (input, position))))
    (input : Input) (offset count : Nat) :
    InputIndexedOracle.bytes world input offset count = (squeeze input (offset + count)).drop offset := by
  apply List.ext_getElem
  · rw [InputIndexedOracle.bytes_length, List.length_drop, prefixLength]
    omega
  · intro i inRead inDrop
    have inside : i < count := by simpa only [InputIndexedOracle.bytes_length] using inRead
    have same := congrArg (fun bytes : Input => bytes[offset + i]?)
      (coherent input (offset + i + 1) (offset + count) (by omega))
    change (((squeeze input (offset + count)).take (offset + i + 1))[offset + i]?) =
      (squeeze input (offset + i + 1))[offset + i]? at same
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self _), byteAt] at same
    have inPrefix : offset + i < (squeeze input (offset + count)).length := by rw [prefixLength]; omega
    rw [List.getElem?_eq_getElem inPrefix] at same
    simp only [InputIndexedOracle.bytes, InputIndexedOracle.block, InputIndexedOracle.shake,
      List.getElem_ofFn, List.getElem_drop]
    exact (Option.some.inj same).symm

/-- An incremental read represented by a one-shot squeeze fills the callback
buffer and advances the consumed prefix by exactly the same bytes. -/
theorem phase_callback_from_shake_prefix (world : World) (squeeze : Input → Nat → Input)
    (prefixLength : ∀ input length, (squeeze input length).length = length)
    (coherent : ∀ input first last, first ≤ last → (squeeze input last).take first = squeeze input first)
    (byteAt : ∀ input position, (squeeze input (position + 1))[position]? =
      some (world (.inl (input, position))))
    (phase : FieldPhase) (width : Nat) (small : width ≤ 16) (buffer : Slice U8) :
    let chunk := (squeeze phase.pending.input (phase.consumed.length + width)).drop phase.consumed.length
    (phaseCallback world width small).call_mut phase buffer =
      .ok ((), {phase with consumed := phase.consumed ++ chunk},
        toSlice chunk (by simp only [chunk, List.length_drop, prefixLength]; omega)) := by
  have read := shake_prefix_interval world squeeze prefixLength coherent byteAt
    phase.pending.input phase.consumed.length width
  simp only [phaseCallback, drawSlice, NativeTranscript.drawField, WriterT.run_mk, read]

/-- A buffered read splits at the end of the cached suffix. The first
portion comes from that suffix and the second from newly generated blocks.
The generated prefix is related to the same stream at the next block offset. -/
theorem buffered_shake_read (world : World) (input : Input) (offset count available : Nat)
    (cached generated : Input)
    (cacheEq : cached = InputIndexedOracle.bytes world input offset available)
    (generateEq : generated =
      InputIndexedOracle.bytes world input (offset + min count available)
        (count - min count available)) :
    cached.take (min count available) ++ generated =
      InputIndexedOracle.bytes world input offset count := by
  let fromCache := min count available
  have cacheSplit : fromCache + (available - fromCache) = available :=
    Nat.add_sub_of_le (Nat.min_le_right _ _)
  have outputSplit : fromCache + (count - fromCache) = count :=
    Nat.add_sub_of_le (Nat.min_le_left _ _)
  have cachedPrefix : cached.take fromCache = InputIndexedOracle.bytes world input offset fromCache := by
    have splitBytes := (congrArg (InputIndexedOracle.bytes world input offset) cacheSplit).symm.trans
      (InputIndexedOracle.bytes_append world input offset fromCache (available - fromCache))
    rw [cacheEq, splitBytes]
    simpa only [InputIndexedOracle.bytes_length] using
      (List.take_left (l₁ := InputIndexedOracle.bytes world input offset fromCache)
        (l₂ := InputIndexedOracle.bytes world input (offset + fromCache) (available - fromCache)))
  change cached.take fromCache ++ generated = _
  rw [cachedPrefix, generateEq, ← InputIndexedOracle.bytes_append, outputSplit]

/-- The read divides the cached suffix and any complete newly generated
blocks into the requested output and the suffix retained for the next read. -/
theorem buffered_shake_read_partition (world : World) (input : Input)
    (offset count available generatedCount : Nat) (cached generated : Input)
    (cacheEq : cached = InputIndexedOracle.bytes world input offset available)
    (generateEq : generated =
      InputIndexedOracle.bytes world input (offset + available) generatedCount)
    (enough : count ≤ available + generatedCount) :
    ((cached ++ generated).take count, (cached ++ generated).drop count) =
      (InputIndexedOracle.bytes world input offset count,
        InputIndexedOracle.bytes world input (offset + count) (available + generatedCount - count)) := by
  have split : count + (available + generatedCount - count) = available + generatedCount :=
    Nat.add_sub_of_le enough
  have chunks : cached ++ generated = InputIndexedOracle.bytes world input offset count ++
      InputIndexedOracle.bytes world input (offset + count) (available + generatedCount - count) := by
    rw [cacheEq, generateEq, ← InputIndexedOracle.bytes_append]
    exact (congrArg (InputIndexedOracle.bytes world input offset) split).symm.trans
      (InputIndexedOracle.bytes_append world input offset count (available + generatedCount - count))
  rw [chunks]
  apply Prod.ext
  · simpa only [InputIndexedOracle.bytes_length] using
      (List.take_left (l₁ := InputIndexedOracle.bytes world input offset count)
        (l₂ := InputIndexedOracle.bytes world input (offset + count) (available + generatedCount - count)))
  · simpa only [InputIndexedOracle.bytes_length] using
      (List.drop_left (l₁ := InputIndexedOracle.bytes world input offset count)
        (l₂ := InputIndexedOracle.bytes world input (offset + count) (available + generatedCount - count)))

/-- The pinned SHAKE256 buffer emits full 136-byte blocks and generates one
additional block only for a nonempty partial read. The unused bytes of that
block, or of the old cache on a cache hit, form the next cached suffix. -/
theorem buffered_shake256_step (world : World) (input : Input)
    (offset count available : Nat) (cached generated : Input)
    (cacheEq : cached = InputIndexedOracle.bytes world input offset available)
    (cacheBound : available < 136)
    (generateEq : generated = InputIndexedOracle.bytes world input (offset + available)
      (136 * ((count - available) / 136 + if (count - available) % 136 = 0 then 0 else 1))) :
    let fresh := 136 * ((count - available) / 136 + if (count - available) % 136 = 0 then 0 else 1)
    let output := (cached ++ generated).take count
    let suffix := (cached ++ generated).drop count
    output = InputIndexedOracle.bytes world input offset count ∧
      suffix = InputIndexedOracle.bytes world input (offset + count) (available + fresh - count) ∧
      suffix.length < 136 ∧ (offset + count) + suffix.length = (offset + available) + fresh := by
  let rest := count - available
  let fresh := 136 * (rest / 136 + if rest % 136 = 0 then 0 else 1)
  have decomposition := Nat.mod_add_div rest 136
  have remainderBound := Nat.mod_lt rest (by decide : 0 < 136)
  have bounds : count ≤ available + fresh ∧ available + fresh - count < 136 := by
    by_cases aligned : rest % 136 = 0
    · simp only [fresh, ite_eq_left aligned, Nat.add_zero]
      dsimp only [rest] at decomposition aligned
      omega
    · simp only [fresh, ite_eq_right aligned]
      dsimp only [rest] at decomposition aligned remainderBound
      omega
  have partition := buffered_shake_read_partition world input offset count available fresh
    cached generated cacheEq generateEq bounds.1
  have outEq := congrArg Prod.fst partition
  have suffixEq := congrArg Prod.snd partition
  change _ ∧ _ ∧ _ ∧ (offset + count) + ((cached ++ generated).drop count).length =
    (offset + available) + fresh
  refine ⟨outEq, suffixEq, ?_, ?_⟩
  · rw [show (cached ++ generated).drop count = _ from suffixEq, InputIndexedOracle.bytes_length]
    exact bounds.2
  · rw [show (cached ++ generated).drop count = _ from suffixEq, InputIndexedOracle.bytes_length]
    omega

/-- The digest wrapper calls the reader core once for each requested block,
in slice order, threading the same mutable core state through the loop. -/
def shake256ReadBlocks {State : Type} (readBlock : State → Input × State) :
    Nat → State → Input × State
  | 0, state => ([], state)
  | n + 1, state =>
    let (block, next) := readBlock state
    let (rest, final) := shake256ReadBlocks readBlock n next
    (block ++ rest, final)

/-- A one-block refinement lifts to the entire block generation loop,
including the core state needed by the next buffered read. -/
theorem shake256_read_blocks_refinement {State : Type} (readBlock : State → Input × State)
    (world : World) (input : Input) (coreAt : Nat → State → Prop)
    (step : ∀ offset state, coreAt offset state →
      (readBlock state).1 = InputIndexedOracle.bytes world input offset 136 ∧
      coreAt (offset + 136) (readBlock state).2)
    (blocks offset : Nat) (state : State) (initial : coreAt offset state) :
    (shake256ReadBlocks readBlock blocks state).1 =
      InputIndexedOracle.bytes world input offset (136 * blocks) ∧
    coreAt (offset + 136 * blocks) (shake256ReadBlocks readBlock blocks state).2 := by
  induction blocks generalizing offset state with
  | zero => simpa [shake256ReadBlocks, InputIndexedOracle.bytes] using initial
  | succ blocks ih =>
    obtain ⟨blockEq, next⟩ := step offset state initial
    obtain ⟨restEq, final⟩ := ih (offset + 136) (readBlock state).2 next
    have size : 136 * (blocks + 1) = 136 + 136 * blocks := by omega
    change (readBlock state).1 ++ (shake256ReadBlocks readBlock blocks (readBlock state).2).1 = _ ∧
      coreAt _ (shake256ReadBlocks readBlock blocks (readBlock state).2).2
    constructor
    · rw [size, InputIndexedOracle.bytes_append, blockEq, restEq]
    · simpa only [size, ← Nat.add_assoc] using final

/-- One buffered call preserves the cache and core invariants together.
The next generation offset includes the unread suffix of the last block. -/
theorem shake256_buffered_core_refinement {State : Type} (readBlock : State → Input × State)
    (world : World) (input : Input) (coreAt : Nat → State → Prop)
    (step : ∀ offset state, coreAt offset state →
      (readBlock state).1 = InputIndexedOracle.bytes world input offset 136 ∧
      coreAt (offset + 136) (readBlock state).2)
    (offset count available : Nat) (cached : Input) (state : State)
    (cacheEq : cached = InputIndexedOracle.bytes world input offset available)
    (cacheBound : available < 136) (initial : coreAt (offset + available) state) :
    let rest := count - available
    let blocks := rest / 136 + if rest % 136 = 0 then 0 else 1
    let generated := shake256ReadBlocks readBlock blocks state
    let output := (cached ++ generated.1).take count
    let suffix := (cached ++ generated.1).drop count
    output = InputIndexedOracle.bytes world input offset count ∧
      suffix = InputIndexedOracle.bytes world input (offset + count) suffix.length ∧
      suffix.length < 136 ∧ coreAt ((offset + count) + suffix.length) generated.2 := by
  let rest := count - available
  let blocks := rest / 136 + if rest % 136 = 0 then 0 else 1
  let generated := shake256ReadBlocks readBlock blocks state
  obtain ⟨generateEq, coreEq⟩ := shake256_read_blocks_refinement readBlock world input coreAt step
    blocks (offset + available) state initial
  obtain ⟨outputEq, suffixEq, short, cursorEq⟩ :=
    buffered_shake256_step world input offset count available cached generated.1
      cacheEq cacheBound generateEq
  refine ⟨outputEq, ?_, short, ?_⟩
  · have lengthEq := (congrArg List.length suffixEq).trans
      (InputIndexedOracle.bytes_length world input (offset + count) _)
    exact suffixEq.trans (congrArg (InputIndexedOracle.bytes world input (offset + count)) lengthEq.symm)
  · change coreAt ((offset + count) + ((cached ++ generated.1).drop count).length) generated.2
    rw [cursorEq]
    exact coreEq

/-- SHAKE squeezes the current rate bytes before applying the next permutation. -/
def shake256CoreState {State : Type} (permute : State → State) (initial : State) : Nat → State
  | 0 => initial
  | n + 1 => permute (shake256CoreState permute initial n)

/-- The deterministic world determined by the finalized SHAKE states and a
given SHA-512 interpretation. SHAKE coordinates select a block and a lane. -/
def shake256CoreWorld {State : Type} (finalize : Input → State) (permute : State → State)
    (emit : State → Fin 136 → InputIndexedOracle.Byte)
    (digest : Input → Fin 64 → InputIndexedOracle.Byte) : World
  | .inl (input, position) =>
    emit (shake256CoreState permute (finalize input) (position / 136))
      ⟨position % 136, Nat.mod_lt _ (by decide)⟩
  | .inr (input, position) => digest input position

/-- The source-shaped read operation satisfies the one-block contract in
the deterministic world, with the core positioned at the next block. -/
theorem shake256_core_world_step {State : Type} (finalize : Input → State)
    (permute : State → State) (emit : State → Fin 136 → InputIndexedOracle.Byte)
    (digest : Input → Fin 64 → InputIndexedOracle.Byte)
    (input : Input) (offset : Nat) (state : State)
    (atBlock : ∃ block, offset = 136 * block ∧
      state = shake256CoreState permute (finalize input) block) :
    List.ofFn (emit state) =
      InputIndexedOracle.bytes (shake256CoreWorld finalize permute emit digest) input offset 136 ∧
    ∃ block, offset + 136 = 136 * block ∧
      permute state = shake256CoreState permute (finalize input) block := by
  obtain ⟨block, rfl, rfl⟩ := atBlock
  constructor
  · unfold InputIndexedOracle.bytes
    congr 1
    funext index
    have quotient : (136 * block + index.val) / 136 = block := by omega
    have remainder : (136 * block + index.val) % 136 = index.val := by omega
    have sameIndex : (⟨(136 * block + index.val) % 136, Nat.mod_lt _ (by decide)⟩ : Fin 136) =
        index := Fin.ext remainder
    simp only [InputIndexedOracle.block, InputIndexedOracle.shake, shake256CoreWorld,
      quotient, sameIndex]
  · exact ⟨block + 1, by omega, rfl⟩

/-- SHAKE256 serializes the first 17 lanes of the 25-lane Rust state. Each
eight-byte output chunk is a complete little-endian word. -/
def shake256RustRateBytes (state : Fin 25 → U64) : Input :=
  (List.ofFn fun lane : Fin 17 =>
    (core.num.U64.to_le_bytes (state ⟨lane.val, by omega⟩)).val.map
      (fun byte => byte.bv.toFin)).flatten

theorem shake256_rust_rate_bytes (state : Fin 25 → U64) :
    shake256RustRateBytes state =
      (List.ofFn fun lane : Fin 17 =>
        TranscriptFrame.littleEndian 8 (state ⟨lane.val, by omega⟩).val).flatten := by
  unfold shake256RustRateBytes
  congr 1
  congr 1
  funext lane
  let word := state ⟨lane.val, by omega⟩
  change (core.num.U64.to_le_bytes word).val.map (fun byte => byte.bv.toFin) =
    TranscriptFrame.littleEndian 8 word.val
  unfold core.num.U64.to_le_bytes
  rw [List.map_map]
  exact bitvec_le_bytes 8 word.bv

theorem shake256_rust_rate_length (state : Fin 25 → U64) :
    (shake256RustRateBytes state).length = 136 := by
  simp [shake256_rust_rate_bytes, TranscriptFrame.littleEndian_length]

def shake256RustRateByte (state : Fin 25 → U64) (index : Fin 136) : InputIndexedOracle.Byte :=
  (shake256RustRateBytes state)[index.val]'(by rw [shake256_rust_rate_length]; exact index.isLt)

theorem shake256_rust_rate_ofFn (state : Fin 25 → U64) :
    List.ofFn (shake256RustRateByte state) = shake256RustRateBytes state := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, shake256_rust_rate_length]
  · intro index _ _
    simp only [List.getElem_ofFn, shake256RustRateByte]

/-- Instantiate the buffered reader with the rate-lane serializer and the
finalized state orbit. The core relation uses the generation cursor, which
can be ahead of the consumption cursor by the length of the cached suffix. -/
theorem shake256_rust_buffered_step
    (finalize : Input → (Fin 25 → U64)) (permute : (Fin 25 → U64) → (Fin 25 → U64))
    (digest : Input → Fin 64 → InputIndexedOracle.Byte)
    (input : Input) (offset count available : Nat) (cached : Input) (state : Fin 25 → U64)
    (cacheEq : cached = InputIndexedOracle.bytes
      (shake256CoreWorld finalize permute shake256RustRateByte digest) input offset available)
    (cacheBound : available < 136)
    (initial : ∃ block, offset + available = 136 * block ∧
      state = shake256CoreState permute (finalize input) block) :
    let world := shake256CoreWorld finalize permute shake256RustRateByte digest
    let rest := count - available
    let blocks := rest / 136 + if rest % 136 = 0 then 0 else 1
    let generated := shake256ReadBlocks (fun s => (shake256RustRateBytes s, permute s)) blocks state
    let output := (cached ++ generated.1).take count
    let suffix := (cached ++ generated.1).drop count
    output = InputIndexedOracle.bytes world input offset count ∧
      suffix = InputIndexedOracle.bytes world input (offset + count) suffix.length ∧
      suffix.length < 136 ∧
      ∃ block, (offset + count) + suffix.length = 136 * block ∧
        generated.2 = shake256CoreState permute (finalize input) block := by
  let world := shake256CoreWorld finalize permute shake256RustRateByte digest
  let coreAt (position : Nat) (s : Fin 25 → U64) :=
    ∃ block, position = 136 * block ∧ s = shake256CoreState permute (finalize input) block
  let readBlock (s : Fin 25 → U64) := (shake256RustRateBytes s, permute s)
  have step (position : Nat) (s : Fin 25 → U64) (located : coreAt position s) :
      (readBlock s).1 = InputIndexedOracle.bytes world input position 136 ∧
      coreAt (position + 136) (readBlock s).2 := by
    simpa only [shake256_rust_rate_ofFn] using
      shake256_core_world_step finalize permute shake256RustRateByte digest input position s located
  exact shake256_buffered_core_refinement readBlock world input coreAt step
    offset count available cached state cacheEq cacheBound initial

/-- Seventeen full output chunks cover exactly the SHAKE256 rate. Running
the extracted copy at each chunk yields the bytes used by the reader model. -/
theorem shake256_rate_from_lane_copies (state : Fin 25 → U64) (chunks : List (Slice U8))
    (count : chunks.length = 17) (width : ∀ chunk ∈ chunks, chunk.length = 8) :
    let lanes := List.ofFn fun lane : Fin 17 => state ⟨lane.val, by omega⟩
    ∃ result, (chunks.zip lanes).mapM (fun pair => shake_lane.copy_lane pair.1 pair.2) = .ok result ∧
      (result.map fun chunk => chunk.val.map (fun byte => byte.bv.toFin)).flatten =
        shake256RustRateBytes state := by
  let lanes := List.ofFn fun lane : Fin 17 => state ⟨lane.val, by omega⟩
  have same : chunks.length = lanes.length := count.trans List.length_ofFn.symm
  obtain ⟨result, success, contents⟩ := shake_lane.copy_full_chunks chunks lanes same width
  refine ⟨result, success, ?_⟩
  have bytes := congrArg (fun rows : List (List U8) =>
    (rows.map (List.map (fun byte => byte.bv.toFin))).flatten) contents
  simpa only [List.map_map, Function.comp_def, lanes, List.map_ofFn, shake256RustRateBytes] using bytes

/-- Starting with a contiguous output buffer, the ordered copies on its
indexed eight-byte windows yield the exact modeled rate bytes. -/
theorem shake256_rate_from_output_slice (state : Fin 25 → U64) (out : Slice U8)
    (size : out.length = 136) :
    let chunks := List.ofFn (shake_lane.rateChunk out)
    let lanes := List.ofFn fun lane : Fin 17 => state ⟨lane.val, by omega⟩
    ∃ result, (chunks.zip lanes).mapM (fun pair => shake_lane.copy_lane pair.1 pair.2) = .ok result ∧
      (result.map fun chunk => chunk.val.map (fun byte => byte.bv.toFin)).flatten =
        shake256RustRateBytes state := by
  apply shake256_rate_from_lane_copies state _ List.length_ofFn
  intro chunk present
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp present
  exact shake_lane.rate_chunk_length out size index

/-- A complete absorption chunk converts to an array without error, and
the extracted Rust expression XORs the little-endian word into the lane. -/
theorem shake_absorb_lane_array (lane : U64) (chunk : Slice U8) (width : chunk.length = 8) :
    shake_absorb.absorb_lane lane chunk = .ok
      (lane ^^^ core.num.U64.from_le_bytes (Array.make 8#usize chunk.val width)) := by
  have lengthEq : chunk.length = (8#usize : Usize).val := width
  simp only [shake_absorb.absorb_lane, core.array.TryFromArrayCopySlice.try_from, lengthEq,
    dite_true, bind_tc_ok, core.result.Result.unwrap, lift]
  rfl

theorem shake_absorb_lane_exact (lane : U64) (chunk : Slice U8) (width : chunk.length = 8) :
    ∃ word : U64, shake_absorb.absorb_lane lane chunk = .ok (lane ^^^ word) ∧
      word.val = decodeBytes chunk.val := by
  let bytes := Array.make 8#usize chunk.val width
  refine ⟨core.num.U64.from_le_bytes bytes, shake_absorb_lane_array lane chunk width, ?_⟩
  change ((BitVec.fromLEBytes (bytes.val.map U8.bv)).cast (by simp [Array.length_eq])).toNat = _
  rw [BitVec.toNat_cast]
  exact fromLEBytes_nat chunk.val

/-- The pre-permutation state for an entire rate block. The input XOR
touches only the rate lanes, leaving the eight capacity lanes intact. -/
def shake256AbsorbedLanes (state : Fin 25 → U64) (block : Slice U8) (size : block.length = 136)
    (lane : Fin 25) : U64 :=
  if rate : lane.val < 17 then
    let chunk := shake_lane.rateChunk block ⟨lane.val, rate⟩
    state lane ^^^ core.num.U64.from_le_bytes
      (Array.make 8#usize chunk.val (shake_lane.rate_chunk_length block size _))
  else state lane

theorem shake256_absorb_rate_exact (state : Fin 25 → U64) (block : Slice U8)
    (size : block.length = 136) :
    let execute := fun lane : Fin 25 =>
      if rate : lane.val < 17 then shake_absorb.absorb_lane (state lane) (shake_lane.rateChunk block ⟨lane.val, rate⟩)
      else .ok (state lane)
    (List.ofFn (fun lane : Fin 25 => lane)).mapM execute =
      .ok (List.ofFn (shake256AbsorbedLanes state block size)) := by
  intro execute
  have exactLane (lane : Fin 25) : execute lane = .ok (shake256AbsorbedLanes state block size lane) := by
    by_cases rate : lane.val < 17
    · simpa only [execute, shake256AbsorbedLanes, dite_eq_left rate] using
        shake_absorb_lane_array (state lane) (shake_lane.rateChunk block ⟨lane.val, rate⟩)
          (shake_lane.rate_chunk_length block size ⟨lane.val, rate⟩)
    · simp only [execute, shake256AbsorbedLanes, dite_eq_right rate]
  have outputList : (List.ofFn (fun lane : Fin 25 => lane)).map (shake256AbsorbedLanes state block size) =
      List.ofFn (shake256AbsorbedLanes state block size) := by
    simp only [List.map_ofFn, Function.comp_def]
  rw [← outputList]
  generalize (List.ofFn (fun lane : Fin 25 => lane)) = lanes
  induction lanes with
  | nil => rfl
  | cons lane lanes ih =>
    simp only [List.mapM_cons, List.map_cons, exactLane, ih, bind_tc_ok, pure]

abbrev KeccakWords := { words : _root_.Array (BitVec 64) // words.size = 25 }

private def packKeccakState (state : KeccakFixed24.State) : KeccakWords :=
  ⟨_root_.Array.ofFn state, _root_.Array.size_ofFn⟩

private def viewKeccakState (words : KeccakWords) : KeccakFixed24.State :=
  fun lane => words.val[lane.val]'(by rw [words.property]; exact lane.isLt)

private theorem view_pack_keccak_state (state : KeccakFixed24.State) :
    viewKeccakState (packKeccakState state) = state := by
  funext lane
  simp only [viewKeccakState, packKeccakState, _root_.Array.getElem_ofFn]

private theorem pack_view_keccak_state (words : KeccakWords) :
    packKeccakState (viewKeccakState words) = words := by
  apply Subtype.ext
  apply _root_.Array.ext
  · simp only [packKeccakState, _root_.Array.size_ofFn, words.property]
  · intro index left right
    simp only [packKeccakState, _root_.Array.getElem_ofFn, viewKeccakState]

private def keccakFold (round : KeccakFixed24.State → BitVec 64 → KeccakFixed24.State)
    (constants : List (BitVec 64)) (state : KeccakFixed24.State) : KeccakFixed24.State :=
  viewKeccakState (constants.foldl
    (fun previous rc => packKeccakState (round (viewKeccakState previous) rc))
    (packKeccakState state))

private theorem view_keccak_fold (round : KeccakFixed24.State → BitVec 64 → KeccakFixed24.State)
    (constants : List (BitVec 64)) (words : KeccakWords) :
    viewKeccakState (constants.foldl
      (fun previous rc => packKeccakState (round (viewKeccakState previous) rc)) words) =
      constants.foldl round (viewKeccakState words) := by
  induction constants generalizing words with
  | nil => simp only [List.foldl_nil]
  | cons rc rest ih =>
    simp only [List.foldl_cons, ih, view_pack_keccak_state]

private theorem keccak_fold_eq (round : KeccakFixed24.State → BitVec 64 → KeccakFixed24.State)
    (constants : List (BitVec 64)) (state : KeccakFixed24.State) :
    keccakFold round constants state = constants.foldl round state := by
  simp only [keccakFold, view_keccak_fold, view_pack_keccak_state]

/-- The permutation recovered from the pinned x86-64 Keccak loop, applied
to the same scalar lane representation used by the extracted SHAKE code. -/
def shake256KeccakPermute (state : Fin 25 → U64) : Fin 25 → U64 :=
  let words := keccakFold KeccakFixed24.llvmRound KeccakFixed24.llvmConstants (fun i => (state i).bv)
  fun lane => UScalar.mk (ty := .U64) (words lane)

def shake256KeccakReference (state : Fin 25 → U64) : Fin 25 → U64 :=
  let words := keccakFold KeccakFixed24.referenceRound KeccakFixed24.referenceConstants (fun i => (state i).bv)
  fun lane => UScalar.mk (ty := .U64) (words lane)

theorem shake256_keccak_permutation_eq : shake256KeccakPermute = shake256KeccakReference := by
  funext state lane
  simp only [shake256KeccakPermute, shake256KeccakReference, keccak_fold_eq]
  exact congrArg (fun lanes => UScalar.mk (ty := .U64) (lanes lane))
    (KeccakFixed24.permutation_eq (fun i => (state i).bv))

/-- Substituting the audited Keccak permutation into the SHAKE core
preserves all modeled stream coordinates, across any number of blocks. -/
theorem shake256_keccak_world_eq (finalize : Input → (Fin 25 → U64))
    (digest : Input → Fin 64 → InputIndexedOracle.Byte) :
    shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest =
      shake256CoreWorld finalize shake256KeccakReference shake256RustRateByte digest := by
  rw [shake256_keccak_permutation_eq]

/-- The last SHAKE block is padded, XORed into the rate, and permuted once
before its state is available to the reader. -/
def shake256FinalizeRateBlock (state : Fin 25 → U64) (block : Array U8 136#usize)
    (pos : Usize) : Result (Fin 25 → U64) := do
  let padded ← shake_pad.shake_padding (shake_pad.zeroedTail block pos) pos
  pure (shake256KeccakPermute
    (shake256AbsorbedLanes state padded.to_slice (by rw [Array.length_to_slice]; decide)))

theorem shake256_finalize_rate_block_exact (state : Fin 25 → U64) (block : Array U8 136#usize)
    (pos : Usize) (inside : pos.val < 136) :
    let padded := Array.make 136#usize (shake_pad.finalBlockBytes block pos) (by
      rw [shake_pad.finalBlockBytes, List.length_ofFn]
      decide)
    shake256FinalizeRateBlock state block pos = .ok (shake256KeccakReference
      (shake256AbsorbedLanes state padded.to_slice (by rw [Array.length_to_slice]; decide))) := by
  intro expected
  obtain ⟨padded, success, contents⟩ := shake_pad.shake_final_block block pos inside
  have exactBlock : padded = expected := Subtype.ext contents
  subst padded
  simp only [shake256FinalizeRateBlock, success, bind_tc_ok, pure, shake256_keccak_permutation_eq]

private def shake256FullBlock (bytes : List U8) (full : 136 ≤ bytes.length) :
    Array U8 136#usize :=
  Array.make 136#usize (bytes.take 136) (by rw [List.length_take, Nat.min_eq_left full]; decide)

private def shake256AbsorbBlock (permute : (Fin 25 → U64) → (Fin 25 → U64))
    (state : Fin 25 → U64) (block : Array U8 136#usize) : Fin 25 → U64 :=
  permute (shake256AbsorbedLanes state block.to_slice (by rw [Array.length_to_slice]; decide))

/-- Consume complete rate blocks in order and retain the partial block for
finalization. A block-aligned input leaves an empty remainder. -/
def shake256AbsorbBlocks (permute : (Fin 25 → U64) → (Fin 25 → U64))
    (state : Fin 25 → U64) (bytes : List U8) :
    (Fin 25 → U64) × { tail : List U8 // tail.length < 136 } :=
  if full : 136 ≤ bytes.length then
    let next := shake256AbsorbBlock permute state (shake256FullBlock bytes full)
    shake256AbsorbBlocks permute next (bytes.drop 136)
  else (state, ⟨bytes, Nat.lt_of_not_ge full⟩)
termination_by bytes.length
decreasing_by rw [List.length_drop]; omega

private theorem shake256_cursor_fits (n : Nat) (short : n < 136) :
    n < 2 ^ UScalarTy.Usize.numBits := by
  rw [UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with width | width
  · exact short.trans (by rw [width]; decide)
  · exact short.trans (by rw [width]; decide)

def shake256RemainderBlock (tail : { tail : List U8 // tail.length < 136 }) : Array U8 136#usize :=
  Array.make 136#usize (tail.val ++ List.replicate (136 - tail.val.length) 0#u8) (by
    rw [List.length_append, List.length_replicate, Nat.add_sub_of_le tail.property.le]
    decide)

/-- Model the SHAKE256 absorb and finalize path from the all-zero state. -/
def shake256FinalizeInput (bytes : List U8) : Result (Fin 25 → U64) :=
  let (state, tail) := shake256AbsorbBlocks shake256KeccakPermute (fun _ => 0#u64) bytes
  let cursor := Usize.ofNatCore tail.val.length (shake256_cursor_fits _ tail.property)
  shake256FinalizeRateBlock state (shake256RemainderBlock tail) cursor

def shake256ReferenceFinalize (bytes : List U8) : Fin 25 → U64 :=
    let (state, tail) := shake256AbsorbBlocks shake256KeccakReference (fun _ => 0#u64) bytes
    let cursor := Usize.ofNatCore tail.val.length (shake256_cursor_fits _ tail.property)
    let padded := Array.make 136#usize (shake_pad.finalBlockBytes (shake256RemainderBlock tail) cursor) (by
      rw [shake_pad.finalBlockBytes, List.length_ofFn]
      decide)
    shake256KeccakReference (shake256AbsorbedLanes state padded.to_slice (by rw [Array.length_to_slice]; decide))

/-- The whole-input model finalizes at any input length, including exact
multiples of the rate, and returns the reference state. -/
theorem shake256_finalize_input_exact (bytes : List U8) :
    shake256FinalizeInput bytes = .ok (shake256ReferenceFinalize bytes) := by
  unfold shake256FinalizeInput shake256ReferenceFinalize
  rw [shake256_keccak_permutation_eq]
  generalize shake256AbsorbBlocks shake256KeccakReference (fun _ => 0#u64) bytes = absorbed
  obtain ⟨state, tail⟩ := absorbed
  apply shake256_finalize_rate_block_exact
  rw [Usize.ofNatCore_val_eq]
  exact tail.property

/-- Feeding a second update with the first update's retained suffix
produces exactly the complete blocks and suffix of the concatenation. -/
theorem shake256_absorb_blocks_append (permute : (Fin 25 → U64) → (Fin 25 → U64))
    (state : Fin 25 → U64) (first second : List U8) :
    let absorbed := shake256AbsorbBlocks permute state first
    shake256AbsorbBlocks permute absorbed.1 (absorbed.2.val ++ second) =
      shake256AbsorbBlocks permute state (first ++ second) := by
  dsimp only
  rw [shake256AbsorbBlocks.eq_def permute state first]
  by_cases full : 136 ≤ first.length
  · have joinedFull : 136 ≤ (first ++ second).length := by rw [List.length_append]; omega
    have sameBlock : shake256FullBlock (first ++ second) joinedFull = shake256FullBlock first full :=
      Subtype.ext (List.take_append_of_le_length full)
    rw [dite_eq_left full, shake256AbsorbBlocks.eq_def permute state (first ++ second),
      dite_eq_left joinedFull]
    simp only [sameBlock, List.drop_append_of_le_length full]
    exact shake256_absorb_blocks_append permute _ (first.drop 136) second
  · simp only [dite_eq_right full]
termination_by first.length
decreasing_by rw [List.length_drop]; omega

/-- The result of successive updates depends only on their concatenation.
Empty updates and a boundary exactly at the end of a block are included. -/
theorem shake256_absorb_updates (permute : (Fin 25 → U64) → (Fin 25 → U64))
    (state : Fin 25 → U64) (prefixBytes : List U8) (updates : List (List U8)) :
    updates.foldl
        (fun previous chunk => shake256AbsorbBlocks permute previous.1 (previous.2.val ++ chunk))
        (shake256AbsorbBlocks permute state prefixBytes) =
      shake256AbsorbBlocks permute state (prefixBytes ++ updates.flatten) := by
  induction updates generalizing prefixBytes with
  | nil => simp only [List.foldl_nil, List.flatten_nil, List.append_nil]
  | cons chunk updates ih =>
    simp only [List.foldl_cons, List.flatten_cons]
    rw [shake256_absorb_blocks_append permute state prefixBytes chunk, ih, List.append_assoc]

/-- Finalizing an oracle input and reading from its fresh, empty cache
produces the corresponding prefix of the deterministic SHAKE stream. -/
theorem shake256_finalize_then_read (input : Input)
    (digest : Input → Fin 64 → InputIndexedOracle.Byte) (count : Nat) :
    let encode := fun data : Input => data.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte))
    let finalize := fun data : Input => shake256ReferenceFinalize (encode data)
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    let start := finalize input
    let blocks := count / 136 + if count % 136 = 0 then 0 else 1
    let generated := shake256ReadBlocks (fun s => (shake256RustRateBytes s, shake256KeccakPermute s)) blocks start
    shake256FinalizeInput (encode input) = .ok start ∧
      generated.1.take count = InputIndexedOracle.bytes world input 0 count ∧
      (generated.1.drop count).length < 136 := by
  intro encode finalize world start blocks generated
  have empty : ([] : Input) = InputIndexedOracle.bytes world input 0 0 := rfl
  have atStart : ∃ block, 0 + 0 = 136 * block ∧
      start = shake256CoreState shake256KeccakPermute (finalize input) block :=
    ⟨0, rfl, rfl⟩
  obtain ⟨outputEq, _, short, _⟩ := shake256_rust_buffered_step finalize shake256KeccakPermute digest
    input 0 count 0 [] start empty (by decide) atStart
  exact ⟨shake256_finalize_input_exact (encode input), outputEq, short⟩

abbrev Shake256Reader := Input × (Fin 25 → U64)

private def shake256ReadBufferedWith {State : Type} (readBlock : State → Input × State)
    (reader : Input × State) (count : Nat) : Input × (Input × State) :=
  let remaining := count - reader.1.length
  let blocks := remaining / 136 + if remaining % 136 = 0 then 0 else 1
  let generated := shake256ReadBlocks readBlock blocks reader.2
  let bytes := reader.1 ++ generated.1
  (bytes.take count, bytes.drop count, generated.2)

def shake256ReadBuffered (reader : Shake256Reader) (count : Nat) : Input × Shake256Reader :=
  shake256ReadBufferedWith (fun s => (shake256RustRateBytes s, shake256KeccakPermute s)) reader count

private def keccakScalarView (words : KeccakWords) (lane : Fin 25) : U64 :=
  UScalar.mk (ty := .U64) (viewKeccakState words lane)

def packKeccakScalars (state : Fin 25 → U64) : KeccakWords :=
  packKeccakState (fun lane => (state lane).bv)

private theorem scalar_view_pack (state : Fin 25 → U64) :
    keccakScalarView (packKeccakScalars state) = state := by
  funext lane
  simp only [keccakScalarView, packKeccakScalars, view_pack_keccak_state]

private def keccakPermutePacked (words : KeccakWords) : KeccakWords :=
  KeccakFixed24.llvmConstants.foldl
    (fun previous rc => packKeccakState (KeccakFixed24.llvmRound (viewKeccakState previous) rc)) words

private theorem keccak_permute_packed_view (words : KeccakWords) :
    keccakScalarView (keccakPermutePacked words) = shake256KeccakPermute (keccakScalarView words) := by
  funext lane
  simp only [keccakScalarView, keccakPermutePacked, view_keccak_fold, shake256KeccakPermute, keccak_fold_eq]

private def keccakReadPacked (words : KeccakWords) : Input × KeccakWords :=
  (shake256RustRateBytes (keccakScalarView words), keccakPermutePacked words)

private theorem keccak_read_blocks_packed (count : Nat) (words : KeccakWords) :
    Prod.map id keccakScalarView (shake256ReadBlocks keccakReadPacked count words) =
      shake256ReadBlocks (fun s => (shake256RustRateBytes s, shake256KeccakPermute s))
        count (keccakScalarView words) := by
  induction count generalizing words with
  | zero => rfl
  | succ count ih =>
    let next := keccakPermutePacked words
    have rest := ih next
    have bytesEq := congrArg Prod.fst rest
    have stateEq := congrArg Prod.snd rest
    change (shake256RustRateBytes (keccakScalarView words) ++
      (shake256ReadBlocks keccakReadPacked count next).1,
      keccakScalarView (shake256ReadBlocks keccakReadPacked count next).2) =
      (shake256RustRateBytes (keccakScalarView words) ++ _ , _)
    simp only [Prod.map, id, next, keccak_permute_packed_view] at bytesEq stateEq
    rw [bytesEq, stateEq]

/-- Packing the core at the end of each block preserves the complete
read result and avoids reevaluating earlier permutations through closures. -/
theorem shake256_packed_read_eq (cached : Input) (words : KeccakWords) (count : Nat) :
    Prod.map id (Prod.map id keccakScalarView) (shake256ReadBufferedWith keccakReadPacked (cached, words) count) =
      shake256ReadBuffered (cached, keccakScalarView words) count := by
  let remaining := count - cached.length
  let blocks := remaining / 136 + if remaining % 136 = 0 then 0 else 1
  have step := keccak_read_blocks_packed blocks words
  have bytesEq := congrArg Prod.fst step
  have stateEq := congrArg Prod.snd step
  simp only [Prod.map, id] at bytesEq stateEq
  change (((cached ++ (shake256ReadBlocks keccakReadPacked blocks words).1).take count),
    ((cached ++ (shake256ReadBlocks keccakReadPacked blocks words).1).drop count),
    keccakScalarView (shake256ReadBlocks keccakReadPacked blocks words).2) = _
  rw [bytesEq, stateEq]
  rfl

private def shake256AbsorbPackedBlock (words : KeccakWords) (block : Array U8 136#usize) : KeccakWords :=
  keccakPermutePacked (packKeccakScalars (shake256AbsorbedLanes (keccakScalarView words)
    block.to_slice (by rw [Array.length_to_slice]; decide)))

private theorem shake256_absorb_packed_block_view (words : KeccakWords) (block : Array U8 136#usize) :
    keccakScalarView (shake256AbsorbPackedBlock words block) =
      shake256AbsorbBlock shake256KeccakPermute (keccakScalarView words) block := by
  simp only [shake256AbsorbPackedBlock, keccak_permute_packed_view, scalar_view_pack, shake256AbsorbBlock]

def shake256AbsorbPackedBlocks (words : KeccakWords) (bytes : List U8) :
    KeccakWords × { tail : List U8 // tail.length < 136 } :=
  if full : 136 ≤ bytes.length then
    shake256AbsorbPackedBlocks (shake256AbsorbPackedBlock words (shake256FullBlock bytes full))
      (bytes.drop 136)
  else (words, ⟨bytes, Nat.lt_of_not_ge full⟩)
termination_by bytes.length
decreasing_by rw [List.length_drop]; omega

/-- The compiled update appends a short input in place. A long input
first fills a pending block when needed, then enters the complete-block loop. -/
def shake256VerifierUpdate
    (state : KeccakWords × {tail : List U8 // tail.length < 136}) (input : List U8) :
    KeccakWords × {tail : List U8 // tail.length < 136} :=
  let rem := 136 - state.2.val.length
  if fits : input.length < rem then
    (state.1, ⟨state.2.val ++ input, by
      have room := state.2.property
      rw [List.length_append]
      omega⟩)
  else if state.2.val = [] then
    shake256AbsorbPackedBlocks state.1 input
  else
    let first := state.2.val ++ input.take rem
    have width : first.length = 136 := by
      have room := state.2.property
      have enough : rem ≤ input.length := Nat.le_of_not_gt fits
      simp only [first, List.length_append, List.length_take, Nat.min_eq_left enough]
      omega
    let words := shake256AbsorbPackedBlock state.1 (shake256FullBlock first (Nat.le_of_eq width.symm))
    shake256AbsorbPackedBlocks words (input.drop rem)

theorem shake256_verifier_update_exact
    (state : KeccakWords × {tail : List U8 // tail.length < 136}) (input : List U8) :
    shake256VerifierUpdate state input =
      shake256AbsorbPackedBlocks state.1 (state.2.val ++ input) := by
  let rem := 136 - state.2.val.length
  have room := state.2.property
  by_cases fits : input.length < rem
  · change input.length < 136 - state.2.val.length at fits
    have small : ¬ 136 ≤ (state.2.val ++ input).length := by
      rw [List.length_append]
      omega
    rw [shake256AbsorbPackedBlocks.eq_def state.1 (state.2.val ++ input)]
    simp only [shake256VerifierUpdate, dite_eq_left fits, dite_eq_right small]
  · change ¬ input.length < 136 - state.2.val.length at fits
    by_cases empty : state.2.val = []
    · unfold shake256VerifierUpdate
      rw [dite_eq_right fits, ite_eq_left empty, empty, List.nil_append]
    · unfold shake256VerifierUpdate
      rw [dite_eq_right fits, ite_eq_right empty]
      let first := state.2.val ++ input.take rem
      have enough : rem ≤ input.length := Nat.le_of_not_gt fits
      have width : first.length = 136 := by
        simp only [first, List.length_append, List.length_take, Nat.min_eq_left enough]
        omega
      have joined : state.2.val ++ input = first ++ input.drop rem := by
        simp only [first, List.append_assoc, List.take_append_drop]
      rw [joined, shake256AbsorbPackedBlocks.eq_def state.1 (first ++ input.drop rem)]
      have full : 136 ≤ (first ++ input.drop rem).length := by
        rw [List.length_append, width]
        omega
      rw [dite_eq_left full]
      have sameBlock : shake256FullBlock (first ++ input.drop rem) full =
          shake256FullBlock first (Nat.le_of_eq width.symm) :=
        Subtype.ext (List.take_append_of_le_length (Nat.le_of_eq width.symm))
      have dropped : (first ++ input.drop rem).drop 136 = input.drop rem := by
        rw [← width, List.drop_append_length]
      rw [sameBlock, dropped]

private theorem shake256_absorb_packed_view (words : KeccakWords) (bytes : List U8) :
    Prod.map keccakScalarView id (shake256AbsorbPackedBlocks words bytes) =
      shake256AbsorbBlocks shake256KeccakPermute (keccakScalarView words) bytes := by
  rw [shake256AbsorbPackedBlocks.eq_def words bytes,
    shake256AbsorbBlocks.eq_def shake256KeccakPermute (keccakScalarView words) bytes]
  by_cases full : 136 ≤ bytes.length
  · simp only [dite_eq_left full, ← shake256_absorb_packed_block_view]
    exact shake256_absorb_packed_view (shake256AbsorbPackedBlock words (shake256FullBlock bytes full))
      (bytes.drop 136)
  · simp only [dite_eq_right full, Prod.map, id]
termination_by bytes.length
decreasing_by rw [List.length_drop]; omega

/-- Feed another native update through the retained packed absorb state.
The packed state and remainder agree with a single concatenated update. -/
theorem shake256_absorb_packed_append (words : KeccakWords) (first second : List U8) :
    let absorbed := shake256AbsorbPackedBlocks words first
    shake256AbsorbPackedBlocks absorbed.1 (absorbed.2.val ++ second) =
      shake256AbsorbPackedBlocks words (first ++ second) := by
  intro absorbed
  let next := shake256AbsorbPackedBlocks absorbed.1 (absorbed.2.val ++ second)
  let complete := shake256AbsorbPackedBlocks words (first ++ second)
  have initial := shake256_absorb_packed_view words first
  have abstract := shake256_absorb_blocks_append shake256KeccakPermute (keccakScalarView words) first second
  dsimp only at abstract
  rw [← initial] at abstract
  change shake256AbsorbBlocks shake256KeccakPermute (keccakScalarView absorbed.1)
    (absorbed.2.val ++ second) =
      shake256AbsorbBlocks shake256KeccakPermute (keccakScalarView words) (first ++ second) at abstract
  have viewEq : Prod.map keccakScalarView id next = Prod.map keccakScalarView id complete :=
    (shake256_absorb_packed_view absorbed.1 (absorbed.2.val ++ second)).trans
      (abstract.trans (shake256_absorb_packed_view words (first ++ second)).symm)
  apply Prod.ext
  · have lanes := congrArg (fun value => packKeccakScalars value.1) viewEq
    change packKeccakState (viewKeccakState next.1) = packKeccakState (viewKeccakState complete.1) at lanes
    simpa only [pack_view_keccak_state] using lanes
  · have tailEq := congrArg Prod.snd viewEq
    exact tailEq

private def shake256PackedUpdates :
    List (List U8) → (KeccakWords × { tail : List U8 // tail.length < 136 }) →
      KeccakWords × { tail : List U8 // tail.length < 136 }
  | [], state => state
  | chunk :: chunks, state =>
    shake256PackedUpdates chunks (shake256AbsorbPackedBlocks state.1 (state.2.val ++ chunk))

private theorem shake256_packed_updates_exact (words : KeccakWords) (initial : List U8)
    (chunks : List (List U8)) :
    shake256PackedUpdates chunks (shake256AbsorbPackedBlocks words initial) =
      shake256AbsorbPackedBlocks words (initial ++ chunks.flatten) := by
  induction chunks generalizing initial with
  | nil => rw [shake256PackedUpdates, List.flatten_nil, List.append_nil]
  | cons chunk chunks ih =>
    have joined := shake256_absorb_packed_append words initial chunk
    dsimp only at joined
    rw [shake256PackedUpdates, joined, ih, List.flatten_cons, List.append_assoc]

def shake256FinalizePackedState
    (state : KeccakWords × { tail : List U8 // tail.length < 136 }) : Result KeccakWords := do
  let (words, tail) := state
  let cursor := Usize.ofNatCore tail.val.length (shake256_cursor_fits _ tail.property)
  let padded ← shake_pad.shake_padding (shake_pad.zeroedTail (shake256RemainderBlock tail) cursor) cursor
  pure (shake256AbsorbPackedBlock words padded)

def shake256FinalizePacked (bytes : List U8) : Result KeccakWords :=
  shake256FinalizePackedState (shake256AbsorbPackedBlocks (packKeccakScalars (fun _ => 0#u64)) bytes)

/-- The native digest can absorb the domain first and each raw candidate
separately, with the same finalized state as one contiguous input. -/
def shake256FinalizeChunksPacked (initial : List U8) (chunks : List (List U8)) : Result KeccakWords :=
  shake256FinalizePackedState (shake256PackedUpdates chunks
    (shake256AbsorbPackedBlocks (packKeccakScalars (fun _ => 0#u64)) initial))

theorem shake256_finalize_chunks_packed_exact (initial : List U8) (chunks : List (List U8)) :
    shake256FinalizeChunksPacked initial chunks = shake256FinalizePacked (initial ++ chunks.flatten) := by
  unfold shake256FinalizeChunksPacked shake256FinalizePacked
  rw [shake256_packed_updates_exact]

/-- Persisting all lanes at the absorption boundaries preserves the
finalized state that seeds the reader. -/
theorem shake256_finalize_packed_eq (bytes : List U8) :
    keccakScalarView <$> shake256FinalizePacked bytes = shake256FinalizeInput bytes := by
  have absorb := shake256_absorb_packed_view (packKeccakScalars (fun _ => 0#u64)) bytes
  have projected := absorb
  rw [scalar_view_pack] at projected
  unfold shake256FinalizePacked shake256FinalizePackedState shake256FinalizeInput
  rw [← projected]
  cases shake256AbsorbPackedBlocks (packKeccakScalars (fun _ => 0#u64)) bytes with
  | mk words tail =>
    simp only [Prod.map, id, shake256FinalizeRateBlock]
    cases shake_pad.shake_padding _ _ <;>
      simp [shake256_absorb_packed_block_view, shake256AbsorbBlock]

def shake256ReadMany : List Nat → Shake256Reader → Input × Shake256Reader
  | [], reader => ([], reader)
  | count :: counts, reader =>
    let (first, next) := shake256ReadBuffered reader count
    let (rest, final) := shake256ReadMany counts next
    (first ++ rest, final)

/-- Every read request advances the same stream. Internal overproduction
only affects the retained suffix and the core's generation cursor. -/
theorem shake256_read_many (finalize : Input → (Fin 25 → U64))
    (digest : Input → Fin 64 → InputIndexedOracle.Byte)
    (input : Input) (counts : List Nat) (offset : Nat) (reader : Shake256Reader)
    (cacheEq : reader.1 = InputIndexedOracle.bytes
      (shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest)
      input offset reader.1.length)
    (cacheBound : reader.1.length < 136)
    (initial : ∃ block, offset + reader.1.length = 136 * block ∧
      reader.2 = shake256CoreState shake256KeccakPermute (finalize input) block) :
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    let outcome := shake256ReadMany counts reader
    outcome.1 = InputIndexedOracle.bytes world input offset counts.sum ∧
      outcome.2.1 = InputIndexedOracle.bytes world input (offset + counts.sum) outcome.2.1.length ∧
      outcome.2.1.length < 136 ∧
      ∃ block, (offset + counts.sum) + outcome.2.1.length = 136 * block ∧
        outcome.2.2 = shake256CoreState shake256KeccakPermute (finalize input) block := by
  induction counts generalizing offset reader with
  | nil => simpa [shake256ReadMany, InputIndexedOracle.bytes] using And.intro cacheEq (And.intro cacheBound initial)
  | cons count counts ih =>
    let first := shake256ReadBuffered reader count
    obtain ⟨outputEq, suffixEq, short, advanced⟩ :=
      shake256_rust_buffered_step finalize shake256KeccakPermute digest input offset count
        reader.1.length reader.1 reader.2 cacheEq cacheBound initial
    have firstOutput : first.1 = _ := outputEq
    obtain ⟨restOutput, restSuffix, restBound, restCore⟩ :=
      ih (offset + count) first.2 suffixEq short advanced
    change first.1 ++ (shake256ReadMany counts first.2).1 = _ ∧ _
    refine ⟨?_, ?_, restBound, ?_⟩
    · rw [firstOutput, restOutput, List.sum_cons, InputIndexedOracle.bytes_append]
    · simpa only [shake256ReadMany, List.sum_cons, Nat.add_assoc] using restSuffix
    · simpa only [shake256ReadMany, List.sum_cons, Nat.add_assoc] using restCore

/-- The buffered SHAKE model implements a field callback read. The bytes
returned to the sampler are exactly the bytes added to its receipt buffer. -/
theorem shake256_buffered_phase_callback (finalize : Input → (Fin 25 → U64))
    (digest : Input → Fin 64 → InputIndexedOracle.Byte) (phase : FieldPhase) (reader : Shake256Reader)
    (width : Nat) (small : width ≤ 16) (buffer : Slice U8)
    (cacheEq : reader.1 = InputIndexedOracle.bytes
      (shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest)
      phase.pending.input phase.consumed.length reader.1.length)
    (cacheBound : reader.1.length < 136)
    (initial : ∃ block, phase.consumed.length + reader.1.length = 136 * block ∧
      reader.2 = shake256CoreState shake256KeccakPermute (finalize phase.pending.input) block) :
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    let read := shake256ReadBuffered reader width
    let nextPhase := {phase with consumed := phase.consumed ++ read.1}
    (phaseCallback world width small).call_mut phase buffer =
      .ok ((), nextPhase, toSlice read.1 (by
        change (List.take width _).length ≤ 16
        rw [List.length_take]
        exact (Nat.min_le_left _ _).trans small)) ∧
    read.2.1 = InputIndexedOracle.bytes world nextPhase.pending.input nextPhase.consumed.length
      read.2.1.length ∧ read.2.1.length < 136 ∧
    ∃ block, nextPhase.consumed.length + read.2.1.length = 136 * block ∧
      read.2.2 = shake256CoreState shake256KeccakPermute (finalize nextPhase.pending.input) block := by
  intro world read nextPhase
  obtain ⟨outputEq, suffixEq, short, advanced⟩ :=
    shake256_rust_buffered_step finalize shake256KeccakPermute digest phase.pending.input
      phase.consumed.length width reader.1.length reader.1 reader.2 cacheEq cacheBound initial
  have bytesEq : read.1 = InputIndexedOracle.bytes world phase.pending.input phase.consumed.length width :=
    outputEq
  have consumedSize : nextPhase.consumed.length = phase.consumed.length + width := by
    change (phase.consumed ++ read.1).length = _
    rw [List.length_append, bytesEq, InputIndexedOracle.bytes_length]
  refine ⟨?_, ?_, short, ?_⟩
  · simp only [phaseCallback, drawSlice, NativeTranscript.drawField, WriterT.run_mk, bytesEq, nextPhase]
  · rw [consumedSize]
    exact suffixEq
  · rw [consumedSize]
    exact advanced

structure BufferedFieldPhase (finalize : Input → (Fin 25 → U64))
    (digest : Input → Fin 64 → InputIndexedOracle.Byte) where
  phase : FieldPhase
  reader : Shake256Reader
  cacheEq : reader.1 = InputIndexedOracle.bytes
    (shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest)
    phase.pending.input phase.consumed.length reader.1.length
  short : reader.1.length < 136
  coreAt : ∃ block, phase.consumed.length + reader.1.length = 136 * block ∧
    reader.2 = shake256CoreState shake256KeccakPermute (finalize phase.pending.input) block

/-- The sampler callback threads the unread suffix and Keccak core through
rejection attempts, alongside the transcript's receipt bytes. -/
def bufferedFieldStep {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (width : Nat) (small : width ≤ 16) (start : BufferedFieldPhase finalize digest) (buffer : Slice U8) :
    BufferedFieldPhase finalize digest × Slice U8 :=
  let read := shake256ReadBuffered start.reader width
  let next := {start.phase with consumed := start.phase.consumed ++ read.1}
  let agrees := shake256_buffered_phase_callback finalize digest start.phase start.reader width small buffer
    start.cacheEq start.short start.coreAt
  let raw := toSlice read.1 (by
    change (List.take width _).length ≤ 16
    rw [List.length_take]
    exact (Nat.min_le_left _ _).trans small)
  (⟨next, read.2, agrees.2.1, agrees.2.2.1, agrees.2.2.2⟩, raw)

def bufferedFieldCallback (finalize : Input → (Fin 25 → U64))
    (digest : Input → Fin 64 → InputIndexedOracle.Byte)
    (width : Nat) (small : width ≤ 16) :
    MutSliceFnMut (BufferedFieldPhase finalize digest) (Slice U8) Unit where
  FnOnceInst := ⟨fun start buffer => .ok ((), (bufferedFieldStep width small start buffer).2)⟩
  call_mut start buffer :=
    let (next, raw) := bufferedFieldStep width small start buffer
    .ok ((), next, raw)

theorem buffered_field_step_projection {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (width : Nat) (small : width ≤ 16) (start : BufferedFieldPhase finalize digest) (buffer : Slice U8) :
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    let result := bufferedFieldStep width small start buffer
    (phaseCallback world width small).call_mut start.phase buffer =
      .ok ((), result.1.phase, result.2) :=
  (shake256_buffered_phase_callback finalize digest start.phase start.reader width small buffer
    start.cacheEq start.short start.coreAt).1

private theorem buffered_field_step_width {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (width : Nat) (small : width ≤ 16) (start : BufferedFieldPhase finalize digest) (buffer : Slice U8) :
    (bufferedFieldStep width small start buffer).2.length = width := by
  have output := (shake256_rust_buffered_step finalize shake256KeccakPermute digest start.phase.pending.input
    start.phase.consumed.length width start.reader.1.length start.reader.1 start.reader.2
    start.cacheEq start.short start.coreAt).1
  have bytesEq : (shake256ReadBuffered start.reader width).1 = _ := output
  change ((shake256ReadBuffered start.reader width).1.map _).length = width
  rw [List.length_map, bytesEq, InputIndexedOracle.bytes_length]

/-- Every successful buffered rejection trace projects to the existing
field-model trace with the same ordered chunks and accepted value. -/
theorem buffered_field_trace_projection {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (start final : BufferedFieldPhase finalize digest) (chunks : List (Slice U8)) (value : U128) :
    let small := (UScalar.le_equiv _ _).mp fits
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    SuccessfulReads (bufferedFieldCallback finalize digest sampler.bytes.val small) sampler fits start chunks value final →
    SuccessfulReads (phaseCallback world sampler.bytes.val small) sampler fits start.phase chunks value final.phase := by
  intro small world trace
  have step (current next : BufferedFieldPhase finalize digest) (buffer raw : Slice U8)
      (observed : (bufferedFieldCallback finalize digest sampler.bytes.val small).call_mut current buffer =
        .ok ((), next, raw)) :
      (phaseCallback world sampler.bytes.val small).call_mut current.phase buffer =
        .ok ((), next.phase, raw) := by
    let result := bufferedFieldStep sampler.bytes.val small current buffer
    have pairEq : ((), result.1, result.2) = ((), next, raw) := Result.ok.inj observed
    have nextEq := congrArg (fun result : Unit × BufferedFieldPhase finalize digest × Slice U8 => result.2.1.phase) pairEq
    have rawEq := congrArg (fun result : Unit × BufferedFieldPhase finalize digest × Slice U8 => result.2.2) pairEq
    change result.1.phase = next.phase at nextEq
    change result.2 = raw at rawEq
    rw [← nextEq, ← rawEq]
    exact buffered_field_step_projection sampler.bytes.val small current buffer
  induction trace with
  | accepted current next raw width read below =>
    exact .accepted current.phase next.phase raw width (fun buffer h => step current next buffer raw (read buffer h)) below
  | rejected current next raw width read above _ ih =>
    exact .rejected current.phase next.phase raw width (fun buffer h => step current next buffer raw (read buffer h)) above ih

/-- A successful execution of the extracted sampler using the buffered
model gives the same value and projected final phase as the oracle callback. -/
theorem buffered_field_sample_projection {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (start final : BufferedFieldPhase finalize digest) (value : U128) :
    let small := (UScalar.le_equiv _ _).mp fits
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    CanonicalSampler.sample (bufferedFieldCallback finalize digest sampler.bytes.val small) sampler start =
      .ok (value, final) →
    CanonicalSampler.sample (phaseCallback world sampler.bytes.val small) sampler start.phase =
      .ok (value, final.phase) := by
  intro small world success
  have reader (state : BufferedFieldPhase finalize digest) :
      ∃ next raw, raw.length = sampler.bytes.val ∧ ∀ input, input.length = sampler.bytes.val →
        (bufferedFieldCallback finalize digest sampler.bytes.val small).call_mut state input = .ok ((), next, raw) := by
    let empty := toSlice [] (by decide)
    let result := bufferedFieldStep sampler.bytes.val small state empty
    exact ⟨result.1, result.2, buffered_field_step_width sampler.bytes.val small state empty, fun _ _ => rfl⟩
  obtain ⟨chunks, trace⟩ := (sample_success_iff fits reader start final value).mp success
  exact sample_of_successful_reads (buffered_field_trace_projection sampler fits start final chunks value trace)

/-- A finite oracle trace lifts through all of its rejected attempts from
any buffered state refining its starting field phase. -/
theorem buffered_field_trace_lift {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (initial final : FieldPhase) (chunks : List (Slice U8)) (value : U128)
    (start : BufferedFieldPhase finalize digest) :
    let small := (UScalar.le_equiv _ _).mp fits
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    SuccessfulReads (phaseCallback world sampler.bytes.val small) sampler fits initial chunks value final →
    start.phase = initial →
    ∃ finish : BufferedFieldPhase finalize digest, finish.phase = final ∧
      SuccessfulReads (bufferedFieldCallback finalize digest sampler.bytes.val small)
        sampler fits start chunks value finish := by
  intro small world trace
  have step (buffered : BufferedFieldPhase finalize digest) (phase next : FieldPhase) (raw : Slice U8)
      (project : buffered.phase = phase)
      (observe : ∀ buffer, buffer.length = sampler.bytes.val →
        (phaseCallback world sampler.bytes.val small).call_mut phase buffer = .ok ((), next, raw)) :
      ∃ finished : BufferedFieldPhase finalize digest, finished.phase = next ∧
        ∀ buffer, buffer.length = sampler.bytes.val →
          (bufferedFieldCallback finalize digest sampler.bytes.val small).call_mut buffered buffer =
            .ok ((), finished, raw) := by
    let scratch := toSlice (List.replicate sampler.bytes.val 0) (by rw [List.length_replicate]; exact small)
    have scratchWidth : scratch.length = sampler.bytes.val := by
      change ((List.replicate sampler.bytes.val (0 : InputIndexedOracle.Byte)).map _).length = _
      rw [List.length_map, List.length_replicate]
    let result := bufferedFieldStep sampler.bytes.val small buffered scratch
    have projection := buffered_field_step_projection sampler.bytes.val small buffered scratch
    change (phaseCallback world sampler.bytes.val small).call_mut buffered.phase scratch =
      .ok ((), result.1.phase, result.2) at projection
    rw [project, observe scratch scratchWidth] at projection
    have pairEq : ((), next, raw) = ((), result.1.phase, result.2) := Result.ok.inj projection
    have nextEq : next = result.1.phase := congrArg (fun pair : Unit × FieldPhase × Slice U8 => pair.2.1) pairEq
    have rawEq : raw = result.2 := congrArg (fun pair : Unit × FieldPhase × Slice U8 => pair.2.2) pairEq
    refine ⟨result.1, nextEq.symm, ?_⟩
    intro buffer _
    rw [rawEq]
    rfl
  induction trace generalizing start with
  | accepted current next raw width observe below =>
    intro initialEq
    obtain ⟨finished, finalEq, read⟩ := step start current next raw initialEq observe
    exact ⟨finished, finalEq, .accepted start finished raw width read below⟩
  | rejected current next raw width observe above _ ih =>
    intro initialEq
    obtain ⟨middle, middleEq, read⟩ := step start current next raw initialEq observe
    obtain ⟨finished, finalEq, rest⟩ := ih middle middleEq
    exact ⟨finished, finalEq, .rejected start middle raw width read above rest⟩

/-- The extracted sampler with buffered SHAKE has exactly the successful
values and projected final phases of the field callback. -/
theorem buffered_field_sample_iff {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (start : BufferedFieldPhase finalize digest) (final : FieldPhase) (value : U128) :
    let small := (UScalar.le_equiv _ _).mp fits
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    CanonicalSampler.sample (phaseCallback world sampler.bytes.val small) sampler start.phase =
      .ok (value, final) ↔
    ∃ finish : BufferedFieldPhase finalize digest, finish.phase = final ∧
      CanonicalSampler.sample (bufferedFieldCallback finalize digest sampler.bytes.val small) sampler start =
        .ok (value, finish) := by
  intro small world
  constructor
  · intro success
    have reader (phase : FieldPhase) :
        ∃ next raw, raw.length = sampler.bytes.val ∧ ∀ input, input.length = sampler.bytes.val →
          (phaseCallback world sampler.bytes.val small).call_mut phase input = .ok ((), next, raw) := by
      refine ⟨(NativeTranscript.drawField world phase sampler.bytes.val).run.1.2,
        drawSlice world phase sampler.bytes.val small, ?_, fun _ _ => rfl⟩
      change ((NativeTranscript.drawField world phase sampler.bytes.val).run.1.1.map
        (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte))).length = _
      rw [List.length_map]
      exact InputIndexedOracle.bytes_length _ _ _ _
    obtain ⟨chunks, trace⟩ := (sample_success_iff fits reader start.phase final value).mp success
    obtain ⟨finish, project, lifted⟩ :=
      buffered_field_trace_lift sampler fits start.phase final chunks value start trace rfl
    exact ⟨finish, project, sample_of_successful_reads lifted⟩
  · rintro ⟨finish, project, success⟩
    rw [← project]
    exact buffered_field_sample_projection sampler fits start finish value success

/-- The native eager buffer uses cursor zero for an empty cache. A nonzero
cursor denotes the unread suffix of its last generated 136-byte block. -/
def shake256CachedBytes (cursor : Nat) : Nat :=
  if cursor = 0 then 0 else 136 - cursor

/-- The LLVM reader zero-extends its byte cursor before subtracting it
from the rate, then truncates the final remainder back to a byte. -/
theorem shake256_native_offset_words (cursor : BitVec 8) (remaining : BitVec 64)
    (valid : cursor.toNat < 136) :
    ((136 : BitVec 64) - cursor.setWidth 64).toNat = 136 - cursor.toNat ∧
      ((remaining % (136 : BitVec 64)).setWidth 8).toNat = remaining.toNat % 136 := by
  have widened : (cursor.setWidth 64).toNat = cursor.toNat :=
    BitVec.toNat_setWidth_of_le (by decide)
  have rateWord : (136 : BitVec 64).toNat = 136 := rfl
  have remainder : (remaining % (136 : BitVec 64)).toNat = remaining.toNat % 136 := by
    simp [BitVec.toNat_umod]
  constructor
  · rw [BitVec.toNat_sub_of_le, widened, rateWord]
    change (cursor.setWidth 64).toNat ≤ (136 : BitVec 64).toNat
    rw [widened, rateWord]
    omega
  · rw [BitVec.toNat_setWidth, remainder]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 136)) (by decide))

theorem shake256_native_cache_hit_word (cursor : BitVec 8) (count : BitVec 64)
    (hit : count.toNat < shake256CachedBytes cursor.toNat) :
    (cursor + count.setWidth 8).toNat = cursor.toNat + count.toNat := by
  have bound : cursor.toNat + count.toNat < 136 := by
    unfold shake256CachedBytes at hit
    split at hit <;> omega
  have narrow : (count.setWidth 8).toNat = count.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, narrow]
  exact Nat.mod_eq_of_lt (by omega)

/-- The native loop stops at the output pointer advanced by the full
block prefix, and the tail copy uses the exact remaining byte count. -/
theorem shake256_native_loop_words (remaining : BitVec 64) :
    let tail := remaining % (136 : BitVec 64)
    let whole := remaining - tail
    whole.toNat = 136 * (remaining.toNat / 136) ∧ tail.toNat = remaining.toNat % 136 := by
  intro tail whole
  have tailEq : tail.toNat = remaining.toNat % 136 := by
    simp [tail, BitVec.toNat_umod]
  refine ⟨?_, tailEq⟩
  change (remaining - tail).toNat = _
  rw [BitVec.toNat_sub_of_le]
  · rw [tailEq]
    have decomposition := Nat.mod_add_div remaining.toNat 136
    omega
  · change tail.toNat ≤ remaining.toNat
    rw [tailEq]
    exact Nat.mod_le _ _

def shake256NativePrefixWord (cursor : BitVec 8) (count : BitVec 64) : BitVec 64 :=
  let room := (136 : BitVec 64) - cursor.setWidth 64
  if cursor = 0 then 0 else if count < room then count else room

/-- The two incoming edges of the full-block loop determine the exact
number of bytes already copied from the cache and the remaining length. -/
theorem shake256_native_prefix_words (cursor : BitVec 8) (count : BitVec 64)
    (valid : cursor.toNat < 136) :
    let copied := shake256NativePrefixWord cursor count
    copied.toNat = min count.toNat (shake256CachedBytes cursor.toNat) ∧
      (count - copied).toNat = count.toNat - min count.toNat (shake256CachedBytes cursor.toNat) := by
  intro copied
  let room := (136 : BitVec 64) - cursor.setWidth 64
  have copiedWord : copied = if cursor = 0 then 0 else if count < room then count else room := rfl
  have roomEq : room.toNat = 136 - cursor.toNat :=
    (shake256_native_offset_words cursor count valid).1
  have copiedEq : copied.toNat = min count.toNat (shake256CachedBytes cursor.toNat) := by
    by_cases empty : cursor = 0
    · subst cursor
      simp [copiedWord, shake256CachedBytes]
    · have nonzero : cursor.toNat ≠ 0 := by
        intro zero
        apply empty
        apply BitVec.eq_of_toNat_eq
        exact zero
      by_cases hit : count < room
      · have hitNat : count.toNat < 136 - cursor.toNat := by
          change count.toNat < room.toNat at hit
          rwa [roomEq] at hit
        rw [copiedWord, ite_eq_right empty, ite_eq_left hit, shake256CachedBytes, ite_eq_right nonzero,
          Nat.min_eq_left (Nat.le_of_lt hitNat)]
      · have drained : 136 - cursor.toNat ≤ count.toNat := by
          change ¬ count.toNat < room.toNat at hit
          rw [roomEq] at hit
          exact Nat.le_of_not_gt hit
        rw [copiedWord, ite_eq_right empty, ite_eq_right hit, shake256CachedBytes, ite_eq_right nonzero,
          Nat.min_eq_right drained, roomEq]
  refine ⟨copiedEq, ?_⟩
  rw [BitVec.toNat_sub_of_le, copiedEq]
  change copied.toNat ≤ count.toNat
  rw [copiedEq]
  exact Nat.min_le_left _ _

/-- The cached copy, every complete block write, and the final partial
write stay inside their respective source and destination regions. -/
theorem shake256_native_copy_bounds (cursor count : Nat) (valid : cursor < 136) :
    let cached := min count (shake256CachedBytes cursor)
    let remaining := count - cached
    let whole := remaining / 136
    let leftover := remaining % 136
    cursor + cached ≤ 136 ∧
      (∀ i, i < whole → cached + 136 * i + 136 ≤ count) ∧
      cached + 136 * whole + leftover = count ∧ leftover < 136 := by
  intro cached remaining whole leftover
  have cachedLe : cached ≤ count := Nat.min_le_left _ _
  have sourceBound : cached ≤ 136 - cursor := by
    refine Nat.le_trans (Nat.min_le_right _ _) ?_
    unfold shake256CachedBytes
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  have sum : leftover + 136 * whole = remaining := Nat.mod_add_div _ _
  have remainder : cached + remaining = count := Nat.add_sub_of_le cachedLe
  refine ⟨by omega, ?_, by omega, Nat.mod_lt _ (by decide)⟩
  intro i block
  omega

/-- The compiled reader's word-sized offsets account for every output
byte, and each complete-block copy ends within the caller's slice. -/
theorem shake256_native_word_copy_bounds (cursor : BitVec 8) (count : BitVec 64)
    (valid : cursor.toNat < 136) :
    let copied := shake256NativePrefixWord cursor count
    let remaining := count - copied
    let tail := remaining % (136 : BitVec 64)
    let whole := remaining - tail
    cursor.toNat + copied.toNat ≤ 136 ∧
      (∀ i, i < remaining.toNat / 136 → copied.toNat + 136 * i + 136 ≤ count.toNat) ∧
      copied.toNat + whole.toNat + tail.toNat = count.toNat ∧
      (tail.setWidth 8).toNat = tail.toNat := by
  intro copied remaining tail whole
  obtain ⟨copiedEq, remainingEq⟩ := shake256_native_prefix_words cursor count valid
  change copied.toNat = _ at copiedEq
  change remaining.toNat = _ at remainingEq
  obtain ⟨wholeEq, tailEq⟩ := shake256_native_loop_words remaining
  change whole.toNat = _ at wholeEq
  change tail.toNat = _ at tailEq
  obtain ⟨source, block, full, _⟩ := shake256_native_copy_bounds cursor.toNat count.toNat valid
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [copiedEq]
    exact source
  · rw [copiedEq, remainingEq]
    exact block
  · rw [wholeEq, tailEq, copiedEq, remainingEq]
    exact full
  · exact (shake256_native_offset_words cursor remaining valid).2.trans tailEq.symm

/-- The final byte store selects the cache-hit sum or the remainder of
the bytes left after the cached prefix. -/
theorem shake256_native_next_cursor_word (cursor : BitVec 8) (count : BitVec 64)
    (valid : cursor.toNat < 136) :
    let room := (136 : BitVec 64) - cursor.setWidth 64
    let remaining := count - shake256NativePrefixWord cursor count
    let next := if cursor ≠ 0 ∧ count < room then cursor + count.setWidth 8
      else (remaining % (136 : BitVec 64)).setWidth 8
    next.toNat = if count.toNat < shake256CachedBytes cursor.toNat then cursor.toNat + count.toNat
      else (count.toNat - shake256CachedBytes cursor.toNat) % 136 := by
  intro room remaining next
  have roomEq : room.toNat = 136 - cursor.toNat :=
    (shake256_native_offset_words cursor count valid).1
  have compare : (cursor ≠ 0 ∧ count < room) ↔ count.toNat < shake256CachedBytes cursor.toNat := by
    by_cases empty : cursor = 0
    · subst cursor
      simp [shake256CachedBytes]
    · have nonzero : cursor.toNat ≠ 0 := by
        intro zero
        exact empty (BitVec.eq_of_toNat_eq zero)
      rw [and_iff_right empty, shake256CachedBytes, ite_eq_right nonzero]
      change (count.toNat < room.toNat) ↔ count.toNat < 136 - cursor.toNat
      rw [roomEq]
  change (if cursor ≠ 0 ∧ count < room then cursor + count.setWidth 8
    else (remaining % (136 : BitVec 64)).setWidth 8).toNat = _
  by_cases hit : count.toNat < shake256CachedBytes cursor.toNat
  · rw [ite_eq_left (compare.mpr hit), ite_eq_left hit]
    exact shake256_native_cache_hit_word cursor count hit
  · rw [ite_eq_right (fun h => hit (compare.mp h)), ite_eq_right hit]
    have remainder : remaining.toNat = count.toNat - shake256CachedBytes cursor.toNat := by
      simpa only [Nat.min_eq_right (Nat.le_of_not_gt hit)] using
        (shake256_native_prefix_words cursor count valid).2
    exact (shake256_native_offset_words cursor remaining valid).2.trans
      (congrArg (fun n => n % 136) remainder)

theorem shake256_native_cursor_step (cursor count : Nat) (valid : cursor < 136) :
    let available := shake256CachedBytes cursor
    let remaining := count - available
    let blocks := remaining / 136 + if remaining % 136 = 0 then 0 else 1
    let next := if cursor ≠ 0 ∧ count < available then cursor + count else remaining % 136
    next < 136 ∧ shake256CachedBytes next = available + 136 * blocks - count := by
  dsimp only
  by_cases hit : cursor ≠ 0 ∧ count < shake256CachedBytes cursor
  · have available : shake256CachedBytes cursor = 136 - cursor := by
      simp only [shake256CachedBytes, ite_eq_right hit.1]
    have none : count - shake256CachedBytes cursor = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hit.2)
    have nextNonzero : cursor + count ≠ 0 := by omega
    have retained : shake256CachedBytes (cursor + count) = 136 - (cursor + count) :=
      ite_eq_right nextNonzero
    rw [ite_eq_left hit, none, available, retained]
    simp only [Nat.zero_div, Nat.zero_mod, ite_true, Nat.add_zero, Nat.mul_zero]
    rw [available] at hit
    omega
  · let remaining := count - shake256CachedBytes cursor
    have drained : shake256CachedBytes cursor ≤ count := by
      by_cases empty : cursor = 0
      · simp [shake256CachedBytes, empty]
      · exact Nat.le_of_not_gt (fun h => hit ⟨empty, h⟩)
    have modulus := Nat.mod_add_div remaining 136
    have bounded := Nat.mod_lt remaining (by decide : 0 < 136)
    have restored : shake256CachedBytes cursor + remaining = count := Nat.add_sub_of_le drained
    change (if cursor ≠ 0 ∧ count < shake256CachedBytes cursor then cursor + count else remaining % 136) < 136 ∧
      shake256CachedBytes
        (if cursor ≠ 0 ∧ count < shake256CachedBytes cursor then cursor + count else remaining % 136) = _
    rw [ite_eq_right hit]
    refine ⟨bounded, ?_⟩
    change shake256CachedBytes (remaining % 136) = shake256CachedBytes cursor +
      136 * (remaining / 136 + if remaining % 136 = 0 then 0 else 1) - count
    by_cases aligned : remaining % 136 = 0
    · have retained : shake256CachedBytes (remaining % 136) = 0 := by rw [aligned]; rfl
      rw [retained, ite_eq_left aligned]
      simp only [Nat.add_zero]
      omega
    · have retained : shake256CachedBytes (remaining % 136) = 136 - remaining % 136 :=
        ite_eq_right aligned
      rw [retained, ite_eq_right aligned]
      omega

/-- The native copies write the prefix of the cached-plus-generated
stream. Its retained suffix is either the unread part of the old cache,
empty, or the unread part of the last newly generated block. -/
theorem shake256_native_reader_copies (cache generated : Input) (count : Nat)
    (generatedSize : generated.length = 136 * ((count - cache.length) / 136 +
      if (count - cache.length) % 136 = 0 then 0 else 1)) :
    let remaining := count - cache.length
    let leftover := remaining % 136
    let whole := remaining - leftover
    cache.take count ++ generated.take remaining = (cache ++ generated).take count ∧
      (if count < cache.length then cache.drop count
       else if leftover = 0 then [] else (generated.drop whole).drop leftover) =
        (cache ++ generated).drop count := by
  intro remaining leftover whole
  refine ⟨by rw [List.take_append], ?_⟩
  by_cases hit : count < cache.length
  · have noRemaining : remaining = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hit)
    have zeroSize : generated.length = 0 := by
      change generated.length = 136 * (remaining / 136 + if remaining % 136 = 0 then 0 else 1)
        at generatedSize
      simpa [noRemaining] using generatedSize
    have empty := List.length_eq_zero_iff.mp zeroSize
    simp only [ite_eq_left hit, empty, List.append_nil]
  · have drained : cache.length ≤ count := Nat.le_of_not_gt hit
    rw [ite_eq_right hit, List.drop_append, List.drop_of_length_le drained, List.nil_append]
    change (if leftover = 0 then [] else (generated.drop whole).drop leftover) = generated.drop remaining
    by_cases aligned : leftover = 0
    · have size : generated.length = remaining := by
        change generated.length = 136 * (remaining / 136 + if leftover = 0 then 0 else 1) at generatedSize
        rw [ite_eq_left aligned, Nat.add_zero] at generatedSize
        have decomposition : leftover + 136 * (remaining / 136) = remaining := Nat.mod_add_div _ _
        omega
      rw [ite_eq_left aligned, List.drop_of_length_le (Nat.le_of_eq size)]
    · have leftoverLe : leftover ≤ remaining := Nat.mod_le _ _
      have countEq : whole + leftover = remaining := by change (remaining - leftover) + leftover = _; omega
      rw [ite_eq_right aligned, List.drop_drop, countEq]

def shake256CacheView (block : Input) (cursor : Nat) : Input :=
  if cursor = 0 then [] else block.drop cursor

theorem shake256_cache_view_length (block : Input) (size : block.length = 136) (cursor : Nat) :
    (shake256CacheView block cursor).length = shake256CachedBytes cursor := by
  unfold shake256CacheView shake256CachedBytes
  split <;> simp [List.length_drop, size]

/-- Store the last generated block only when the read consumes a partial
block. A cache hit leaves its old block intact and advances its cursor. -/
def shake256NativeCopies (block : Input) (cursor count : Nat) (generated : Input) :
    Input × Input × Nat :=
  let cache := shake256CacheView block cursor
  let remaining := count - cache.length
  let leftover := remaining % 136
  let output := cache.take count ++ generated.take remaining
  if count < cache.length then
    (output, block, cursor + count)
  else if leftover = 0 then
    (output, block, 0)
  else
    (output, generated.drop (remaining - leftover), leftover)

/-- Projecting the byte copy and stored-block update from the native
representation gives the same output and unread suffix as the abstract
reader, independently of what was left in an empty cache's old block. -/
theorem shake256_native_copies_projection (block generated : Input) (cursor count : Nat)
    (generatedSize : generated.length =
      let remaining := count - (shake256CacheView block cursor).length
      136 * (remaining / 136 + if remaining % 136 = 0 then 0 else 1)) :
    let cache := shake256CacheView block cursor
    let result := shake256NativeCopies block cursor count generated
    result.1 = (cache ++ generated).take count ∧
      shake256CacheView result.2.1 result.2.2 = (cache ++ generated).drop count := by
  intro cache result
  obtain ⟨outputEq, suffixEq⟩ := shake256_native_reader_copies cache generated count generatedSize
  let remaining := count - cache.length
  let leftover := remaining % 136
  let output := cache.take count ++ generated.take remaining
  change (if count < cache.length then cache.drop count
    else if leftover = 0 then [] else (generated.drop (remaining - leftover)).drop leftover) =
    (cache ++ generated).drop count at suffixEq
  have resultEq : result = if count < cache.length then (output, block, cursor + count)
      else if leftover = 0 then (output, block, 0)
      else (output, generated.drop (remaining - leftover), leftover) := rfl
  by_cases hit : count < cache.length
  · have hasCache : cursor ≠ 0 := by
      intro zero
      simp [cache, shake256CacheView, zero] at hit
    have nonzero : cursor + count ≠ 0 := by omega
    have cacheView : cache = block.drop cursor := ite_eq_right hasCache
    simp only [ite_eq_left hit] at suffixEq
    rw [resultEq, ite_eq_left hit]
    refine ⟨outputEq, ?_⟩
    change shake256CacheView block (cursor + count) = _
    rw [show shake256CacheView block (cursor + count) = block.drop (cursor + count) from ite_eq_right nonzero]
    rw [cacheView, List.drop_drop] at suffixEq
    rw [cacheView]
    exact suffixEq
  · by_cases aligned : leftover = 0
    · simp only [ite_eq_right hit, ite_eq_left aligned] at suffixEq
      rw [resultEq, ite_eq_right hit, ite_eq_left aligned]
      exact ⟨outputEq, suffixEq⟩
    · simp only [ite_eq_right hit, ite_eq_right aligned] at suffixEq
      rw [resultEq, ite_eq_right hit, ite_eq_right aligned]
      refine ⟨outputEq, ?_⟩
      change shake256CacheView (generated.drop (remaining - leftover)) leftover = _
      rw [show shake256CacheView (generated.drop (remaining - leftover)) leftover = _ from ite_eq_right aligned]
      exact suffixEq

structure NativeShakeReader where
  stored : Input
  cursor : Nat
  words : KeccakWords

def NativeShakeReader.project (reader : NativeShakeReader) : Shake256Reader :=
  (shake256CacheView reader.stored reader.cursor, keccakScalarView reader.words)

/-- Byte layout of the locked x86-64 reader. The permutation's capacity
bytes and the alignment padding are supplied separately from its copy regions. -/
def shake256NativeLayout (reader : NativeShakeReader) (capacity padding : Input) : Input :=
  shake256RustRateBytes (keccakScalarView reader.words) ++ capacity ++
    TranscriptFrame.littleEndian 8 24 ++ reader.stored ++
    TranscriptFrame.littleEndian 1 reader.cursor ++ padding

private theorem shake256_layout_region (before bytes after : Input) (offset size : Nat)
    (offsetEq : before.length = offset) (sizeEq : bytes.length = size) :
    ((before ++ bytes ++ after).drop offset).take size = bytes := by
  rw [List.append_assoc, ← offsetEq, List.drop_left, ← sizeEq, List.take_left]

theorem shake256_native_layout_regions (reader : NativeShakeReader) (capacity padding : Input)
    (capacitySize : capacity.length = 64) (cacheSize : reader.stored.length = 136)
    (paddingSize : padding.length = 7) :
    let memory := shake256NativeLayout reader capacity padding
    memory.length = 352 ∧
      memory.take 136 = shake256RustRateBytes (keccakScalarView reader.words) ∧
      (memory.drop 200).take 8 = TranscriptFrame.littleEndian 8 24 ∧
      (memory.drop 208).take 136 = reader.stored ∧
      (memory.drop 344).take 1 = TranscriptFrame.littleEndian 1 reader.cursor := by
  intro memory
  let rate := shake256RustRateBytes (keccakScalarView reader.words)
  let rounds := TranscriptFrame.littleEndian 8 24
  let cursor := TranscriptFrame.littleEndian 1 reader.cursor
  have rateSize : rate.length = 136 := shake256_rust_rate_length _
  have roundsSize : rounds.length = 8 := TranscriptFrame.littleEndian_length _ _
  have cursorSize : cursor.length = 1 := TranscriptFrame.littleEndian_length _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (rate ++ capacity ++ rounds ++ reader.stored ++ cursor ++ padding).length = _
    simp only [List.length_append, rateSize, capacitySize, roundsSize, cacheSize, cursorSize, paddingSize]
  · change (rate ++ capacity ++ rounds ++ reader.stored ++ cursor ++ padding).take 136 = rate
    rw [← rateSize]
    simp only [List.append_assoc, List.take_left]
  · simpa only [memory, shake256NativeLayout, List.append_assoc] using
      shake256_layout_region (rate ++ capacity) rounds (reader.stored ++ cursor ++ padding)
        200 8 (by rw [List.length_append, rateSize, capacitySize]) roundsSize
  · simpa only [memory, shake256NativeLayout, List.append_assoc] using
      shake256_layout_region (rate ++ capacity ++ rounds) reader.stored (cursor ++ padding)
        208 136 (by rw [List.length_append, List.length_append, rateSize, capacitySize, roundsSize]) cacheSize
  · simpa only [memory, shake256NativeLayout, List.append_assoc] using
      shake256_layout_region (rate ++ capacity ++ rounds ++ reader.stored) cursor padding
        344 1 (by simp only [List.length_append, rateSize, capacitySize, roundsSize, cacheSize]) cursorSize

def shake256NativeCapacityBytes (reader : NativeShakeReader) : Input :=
  (List.ofFn fun lane : Fin 8 =>
    TranscriptFrame.littleEndian 8 (keccakScalarView reader.words (Fin.natAdd 17 lane)).val).flatten

theorem shake256_native_capacity_length (reader : NativeShakeReader) :
    (shake256NativeCapacityBytes reader).length = 64 := by
  simp [shake256NativeCapacityBytes, TranscriptFrame.littleEndian_length]

/-- The permutation receives all 25 words in memory order. The rate
copy takes the first 17 words from the same serialized state. -/
theorem shake256_native_layout_lanes (reader : NativeShakeReader) (padding : Input) :
    (shake256NativeLayout reader (shake256NativeCapacityBytes reader) padding).take 200 =
      (List.ofFn fun lane : Fin 25 =>
        TranscriptFrame.littleEndian 8 (keccakScalarView reader.words lane).val).flatten := by
  let rate := shake256RustRateBytes (keccakScalarView reader.words)
  let capacity := shake256NativeCapacityBytes reader
  have size : (rate ++ capacity).length = 200 := by
    rw [List.length_append, shake256_rust_rate_length, shake256_native_capacity_length]
  have cut : (shake256NativeLayout reader capacity padding).take 200 = rate ++ capacity := by
    simpa only [shake256NativeLayout, rate, List.nil_append, List.drop_zero, List.append_assoc] using
      shake256_layout_region [] (rate ++ capacity)
        (TranscriptFrame.littleEndian 8 24 ++ reader.stored ++
          TranscriptFrame.littleEndian 1 reader.cursor ++ padding) 0 200 rfl size
  rw [cut]
  change shake256RustRateBytes _ ++ shake256NativeCapacityBytes reader =
    (List.ofFn fun lane : Fin (17 + 8) =>
      TranscriptFrame.littleEndian 8 (keccakScalarView reader.words lane).val).flatten
  simp only [List.ofFn_add, List.flatten_append, shake256_rust_rate_bytes, shake256NativeCapacityBytes,
    Fin.castLE]

private theorem shake256_flatten_lane {n : Nat} (lanes : Fin n → Input)
    (size : ∀ lane, (lanes lane).length = 8) (lane : Fin n) :
    (((List.ofFn lanes).flatten).drop (8 * lane.val)).take 8 = lanes lane := by
  induction n with
  | zero => exact Fin.elim0 lane
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) lane
    · change (((List.ofFn lanes).flatten).drop 0).take 8 = lanes 0
      rw [List.drop_zero, List.ofFn_succ, List.flatten_cons, ← size 0, List.take_left]
    · let rest := (List.ofFn fun index : Fin n => lanes index.succ).flatten
      have skip : (lanes 0 ++ rest).drop 8 = rest := by rw [← size 0, List.drop_left]
      change ((List.ofFn lanes).flatten.drop (8 * (i.val + 1))).take 8 = lanes i.succ
      rw [List.ofFn_succ, List.flatten_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm (8 * i.val) 8,
        ← List.drop_drop, skip]
      exact ih (fun index => lanes index.succ) (fun index => size index.succ) i

/-- An eight-byte load at any of the 25 permutation offsets decodes to
the same lane as the packed state. -/
theorem shake256_native_layout_load_lane (reader : NativeShakeReader) (padding : Input) (lane : Fin 25) :
    let memory := shake256NativeLayout reader (shake256NativeCapacityBytes reader) padding
    TranscriptFrame.fromLittleEndian (((memory.take 200).drop (8 * lane.val)).take 8) =
      (keccakScalarView reader.words lane).val := by
  intro memory
  rw [show memory.take 200 = _ from shake256_native_layout_lanes reader padding]
  rw [shake256_flatten_lane _ (fun _ => TranscriptFrame.littleEndian_length _ _) lane]
  apply TranscriptFrame.fromLittleEndian_littleEndian
  exact (keccakScalarView reader.words lane).bv.isLt

theorem shake256_native_layout_round_count (reader : NativeShakeReader) (padding : Input)
    (cacheSize : reader.stored.length = 136) (paddingSize : padding.length = 7) :
    let memory := shake256NativeLayout reader (shake256NativeCapacityBytes reader) padding
    TranscriptFrame.fromLittleEndian ((memory.drop 200).take 8) = 24 := by
  intro memory
  rw [(shake256_native_layout_regions reader _ padding
    (shake256_native_capacity_length reader) cacheSize paddingSize).2.2.1]
  exact TranscriptFrame.fromLittleEndian_littleEndian 8 24 (by decide)

/-- Writing the permutation's 200-byte state leaves the round-count,
cache, cursor, and padding bytes intact. -/
theorem shake256_native_layout_replace_lanes (reader : NativeShakeReader) (padding : Input)
    (newWords : KeccakWords) :
    let memory := shake256NativeLayout reader (shake256NativeCapacityBytes reader) padding
    let next := { reader with words := newWords }
    let lanes := (List.ofFn fun lane : Fin 25 =>
      TranscriptFrame.littleEndian 8 (keccakScalarView newWords lane).val).flatten
    lanes ++ memory.drop 200 = shake256NativeLayout next (shake256NativeCapacityBytes next) padding := by
  intro memory next lanes
  have suffix (state : NativeShakeReader) :
      (shake256NativeLayout state (shake256NativeCapacityBytes state) padding).drop 200 =
        TranscriptFrame.littleEndian 8 24 ++ state.stored ++
          TranscriptFrame.littleEndian 1 state.cursor ++ padding := by
    let core := shake256RustRateBytes (keccakScalarView state.words) ++ shake256NativeCapacityBytes state
    have coreSize : core.length = 200 := by
      change (shake256RustRateBytes (keccakScalarView state.words) ++
        shake256NativeCapacityBytes state).length = 200
      rw [List.length_append, shake256_rust_rate_length, shake256_native_capacity_length]
    rw [← coreSize]
    simpa only [shake256NativeLayout, core, List.append_assoc] using
      (List.drop_left (l₁ := core) (l₂ := TranscriptFrame.littleEndian 8 24 ++ state.stored ++
        TranscriptFrame.littleEndian 1 state.cursor ++ padding))
  have unchanged : memory.drop 200 =
      (shake256NativeLayout next (shake256NativeCapacityBytes next) padding).drop 200 :=
    (suffix reader).trans (suffix next).symm
  rw [unchanged, ← show (shake256NativeLayout next (shake256NativeCapacityBytes next) padding).take 200 =
    lanes from shake256_native_layout_lanes next padding, List.take_append_drop]

/-- Memory effects of one native squeeze block in the fixed 24-round
reader, with the output copy taken before the state mutation. -/
def shake256NativeMemoryBlock (memory : Input) : Option (Input × Input) :=
  if TranscriptFrame.fromLittleEndian ((memory.drop 200).take 8) = 24 then
    let lanes : KeccakFixed24.State := fun lane =>
      BitVec.ofNat 64 (TranscriptFrame.fromLittleEndian (((memory.take 200).drop (8 * lane.val)).take 8))
    let updated := keccakPermutePacked (packKeccakState lanes)
    let encoded := (List.ofFn fun lane : Fin 25 =>
      TranscriptFrame.littleEndian 8 (viewKeccakState updated lane).toNat).flatten
    some (memory.take 136, encoded ++ memory.drop 200)
  else none

theorem shake256_native_memory_block_exact (reader : NativeShakeReader) (padding : Input)
    (cacheSize : reader.stored.length = 136) (paddingSize : padding.length = 7) :
    let memory := shake256NativeLayout reader (shake256NativeCapacityBytes reader) padding
    let next := { reader with words := keccakPermutePacked reader.words }
    shake256NativeMemoryBlock memory =
      some ((keccakReadPacked reader.words).1,
        shake256NativeLayout next (shake256NativeCapacityBytes next) padding) := by
  intro memory next
  have decoded : (fun lane : Fin 25 =>
      BitVec.ofNat 64 (TranscriptFrame.fromLittleEndian (((memory.take 200).drop (8 * lane.val)).take 8))) =
      viewKeccakState reader.words := by
    funext lane
    rw [shake256_native_layout_load_lane reader padding lane]
    change BitVec.ofNat 64 (viewKeccakState reader.words lane).toNat = _
    simp
  have rate := (shake256_native_layout_regions reader _ padding
    (shake256_native_capacity_length reader) cacheSize paddingSize).2.1
  unfold shake256NativeMemoryBlock
  rw [ite_eq_left (shake256_native_layout_round_count reader padding cacheSize paddingSize)]
  dsimp only
  rw [decoded, pack_view_keccak_state, rate]
  exact congrArg (fun bytes => some ((keccakReadPacked reader.words).1, bytes))
    (shake256_native_layout_replace_lanes reader padding next.words)

def shake256NativeMemoryBlocks : Nat → Input → Option (Input × Input)
  | 0, memory => some ([], memory)
  | count + 1, memory => do
    let (first, next) ← shake256NativeMemoryBlock memory
    let (rest, final) ← shake256NativeMemoryBlocks count next
    pure (first ++ rest, final)

/-- A run of native squeeze blocks preserves the reader layout and
produces the same stream and final lanes as the packed block loop. -/
theorem shake256_native_memory_blocks_exact (count : Nat) (reader : NativeShakeReader)
    (padding : Input) (cacheSize : reader.stored.length = 136) (paddingSize : padding.length = 7) :
    let memory := shake256NativeLayout reader (shake256NativeCapacityBytes reader) padding
    let generated := shake256ReadBlocks keccakReadPacked count reader.words
    let next := { reader with words := generated.2 }
    shake256NativeMemoryBlocks count memory =
      some (generated.1, shake256NativeLayout next (shake256NativeCapacityBytes next) padding) := by
  induction count generalizing reader with
  | zero => rfl
  | succ count ih =>
    let next := { reader with words := keccakPermutePacked reader.words }
    have first := shake256_native_memory_block_exact reader padding cacheSize paddingSize
    have rest := ih next cacheSize
    simp only [shake256NativeMemoryBlocks, first, Option.bind_eq_bind', Option.bind_some, pure,
      shake256ReadBlocks]
    change (shake256NativeMemoryBlocks count
      (shake256NativeLayout next (shake256NativeCapacityBytes next) padding)).bind _ = _
    dsimp only at rest
    simp only [rest, Option.bind_some, next, keccakReadPacked]

/-- Replace the cache and cursor region while keeping the permutation
state, round count, and trailing padding. -/
def shake256NativeMemoryCache (memory stored : Input) (cursor : Nat) : Input :=
  memory.take 208 ++ stored ++ TranscriptFrame.littleEndian 1 cursor ++ memory.drop 345

theorem shake256_native_memory_cache_exact (reader : NativeShakeReader) (padding stored : Input)
    (cursor : Nat) (cacheSize : reader.stored.length = 136) :
    let memory := shake256NativeLayout reader (shake256NativeCapacityBytes reader) padding
    let next := { reader with stored := stored, cursor := cursor }
    shake256NativeMemoryCache memory stored cursor =
      shake256NativeLayout next (shake256NativeCapacityBytes next) padding := by
  intro memory next
  let core := shake256RustRateBytes (keccakScalarView reader.words) ++
    shake256NativeCapacityBytes reader ++ TranscriptFrame.littleEndian 8 24
  let cached := TranscriptFrame.littleEndian 1 reader.cursor
  have coreSize : core.length = 208 := by
    simp only [core, List.length_append, shake256_rust_rate_length, shake256_native_capacity_length,
      TranscriptFrame.littleEndian_length]
  have objectSize : (core ++ reader.stored ++ cached).length = 345 := by
    simp only [List.length_append, coreSize, cacheSize, cached, TranscriptFrame.littleEndian_length]
  have atHead : memory.take 208 = core := by
    rw [← coreSize]
    simpa only [memory, shake256NativeLayout, core, cached, List.append_assoc] using
      (List.take_left (l₁ := core) (l₂ := reader.stored ++ cached ++ padding))
  have atEnd : memory.drop 345 = padding := by
    rw [← objectSize]
    exact (List.drop_left (l₁ := core ++ reader.stored ++ cached) (l₂ := padding))
  unfold shake256NativeMemoryCache
  rw [atHead, atEnd]
  rfl

def shake256NativeFinalize (bytes : List U8) : Result NativeShakeReader :=
  (fun words => ⟨List.replicate 136 0, 0, words⟩) <$> shake256FinalizePacked bytes

/-- The modeled finalized reader starts with no unread bytes and the
same squeezing state as the abstract SHAKE256 finalizer. -/
theorem shake256_native_finalize_projection (bytes : List U8) :
    NativeShakeReader.project <$> shake256NativeFinalize bytes =
      (fun words => (([] : Input), words)) <$> shake256FinalizeInput bytes := by
  rw [← shake256_finalize_packed_eq bytes]
  unfold shake256NativeFinalize
  cases shake256FinalizePacked bytes <;> rfl

/-- Generate exactly the complete blocks consumed by the native copy
branches and retain the same mutable core for the next request. -/
def shake256NativeRead (reader : NativeShakeReader) (count : Nat) : Input × NativeShakeReader :=
  let remaining := count - reader.project.1.length
  let blocks := remaining / 136 + if remaining % 136 = 0 then 0 else 1
  let generated := shake256ReadBlocks keccakReadPacked blocks reader.words
  let copies := shake256NativeCopies reader.stored reader.cursor count generated.1
  (copies.1, ⟨copies.2.1, copies.2.2, generated.2⟩)

/-- A read whose inputs and updated state are byte representations of
the reader object. The block loop mutates the core before the cache is stored. -/
def shake256NativeMemoryRead (memory : Input) (count : Nat) : Option (Input × Input) := do
  let stored := (memory.drop 208).take 136
  let cursor := TranscriptFrame.fromLittleEndian ((memory.drop 344).take 1)
  let remaining := count - (shake256CacheView stored cursor).length
  let blocks := remaining / 136 + if remaining % 136 = 0 then 0 else 1
  let (generated, updated) ← shake256NativeMemoryBlocks blocks memory
  let copies := shake256NativeCopies stored cursor count generated
  pure (copies.1, shake256NativeMemoryCache updated copies.2.1 copies.2.2)

theorem shake256_native_memory_read_exact (reader : NativeShakeReader) (padding : Input) (count : Nat)
    (cacheSize : reader.stored.length = 136) (paddingSize : padding.length = 7)
    (cursorValid : reader.cursor < 136) :
    let memory := shake256NativeLayout reader (shake256NativeCapacityBytes reader) padding
    let result := shake256NativeRead reader count
    shake256NativeMemoryRead memory count =
      some (result.1, shake256NativeLayout result.2 (shake256NativeCapacityBytes result.2) padding) := by
  intro memory result
  have regions := shake256_native_layout_regions reader _ padding
    (shake256_native_capacity_length reader) cacheSize paddingSize
  have cacheEq : (memory.drop 208).take 136 = reader.stored := regions.2.2.2.1
  have cursorEq : TranscriptFrame.fromLittleEndian ((memory.drop 344).take 1) = reader.cursor :=
    (congrArg TranscriptFrame.fromLittleEndian regions.2.2.2.2).trans
      (TranscriptFrame.fromLittleEndian_littleEndian 1 reader.cursor (by omega))
  let remaining := count - reader.project.1.length
  let blocks := remaining / 136 + if remaining % 136 = 0 then 0 else 1
  let generated := shake256ReadBlocks keccakReadPacked blocks reader.words
  let next := { reader with words := generated.2 }
  let copies := shake256NativeCopies reader.stored reader.cursor count generated.1
  have iterate : shake256NativeMemoryBlocks blocks memory =
      some (generated.1, shake256NativeLayout next (shake256NativeCapacityBytes next) padding) :=
    shake256_native_memory_blocks_exact blocks reader padding cacheSize paddingSize
  unfold shake256NativeMemoryRead
  dsimp only
  rw [cacheEq, cursorEq]
  change (shake256NativeMemoryBlocks blocks memory).bind _ = _
  rw [iterate, Option.bind_some]
  exact congrArg (fun bytes => some (copies.1, bytes))
    (shake256_native_memory_cache_exact next padding copies.2.1 copies.2.2 cacheSize)

/-- The modeled cache update stores the same cursor byte as the compiled
reader's final store, for a reader with the native block layout. -/
theorem shake256_native_read_cursor_exact (reader : NativeShakeReader) (cursor : BitVec 8)
    (count : BitVec 64) (size : reader.stored.length = 136)
    (cursorEq : cursor.toNat = reader.cursor) (valid : cursor.toNat < 136) :
    let room := (136 : BitVec 64) - cursor.setWidth 64
    let remaining := count - shake256NativePrefixWord cursor count
    let next := if cursor ≠ 0 ∧ count < room then cursor + count.setWidth 8
      else (remaining % (136 : BitVec 64)).setWidth 8
    next.toNat = (shake256NativeRead reader count.toNat).2.cursor := by
  intro room remaining next
  rw [show next.toNat = _ from shake256_native_next_cursor_word cursor count valid, cursorEq]
  let cache := reader.project.1
  have cacheLength : cache.length = shake256CachedBytes reader.cursor :=
    shake256_cache_view_length reader.stored size reader.cursor
  rw [← cacheLength]
  let countRemaining := count.toNat - cache.length
  let leftover := countRemaining % 136
  let blocks := countRemaining / 136 + if leftover = 0 then 0 else 1
  let generated := (shake256ReadBlocks keccakReadPacked blocks reader.words).1
  let bytes := cache.take count.toNat ++ generated.take countRemaining
  change (if count.toNat < cache.length then reader.cursor + count.toNat else leftover) =
    (if count.toNat < cache.length then (bytes, reader.stored, reader.cursor + count.toNat)
      else if leftover = 0 then (bytes, reader.stored, 0)
      else (bytes, generated.drop (countRemaining - leftover), leftover)).2.2
  by_cases hit : count.toNat < cache.length
  · rw [ite_eq_left hit, ite_eq_left hit]
  · rw [ite_eq_right hit, ite_eq_right hit]
    by_cases aligned : leftover = 0
    · rw [ite_eq_left aligned, aligned]
    · rw [ite_eq_right aligned]

private theorem shake256_packed_blocks_length (words : KeccakWords) (count : Nat) :
    (shake256ReadBlocks keccakReadPacked count words).1.length = 136 * count := by
  induction count generalizing words with
  | zero => rfl
  | succ count ih =>
    change (shake256RustRateBytes (keccakScalarView words) ++
      (shake256ReadBlocks keccakReadPacked count (keccakPermutePacked words)).1).length = _
    rw [List.length_append, shake256_rust_rate_length, ih]
    omega

private theorem shake256_read_blocks_split {State : Type} (readBlock : State → Input × State)
    (whole tail : Nat) (state : State) :
    let first := shake256ReadBlocks readBlock whole state
    let last := shake256ReadBlocks readBlock tail first.2
    shake256ReadBlocks readBlock (whole + tail) state = (first.1 ++ last.1, last.2) := by
  induction whole generalizing state with
  | zero =>
    rw [Nat.zero_add]
    change shake256ReadBlocks readBlock tail state =
      ([] ++ (shake256ReadBlocks readBlock tail state).1, (shake256ReadBlocks readBlock tail state).2)
    rw [List.nil_append]
  | succ whole ih =>
    rw [Nat.succ_add]
    let next := readBlock state
    let first := shake256ReadBlocks readBlock whole next.2
    let last := shake256ReadBlocks readBlock tail first.2
    change (next.1 ++ (shake256ReadBlocks readBlock (whole + tail) next.2).1,
      (shake256ReadBlocks readBlock (whole + tail) next.2).2) =
      ((next.1 ++ first.1) ++ last.1, last.2)
    rw [ih, List.append_assoc]

/-- A block copy overwrites the current output slice prefix and advances
the destination to that firstReads's end for the next iteration. -/
private def shake256WriteBlocks {State : Type} (readBlock : State → Input × State) :
    Nat → Input → State → Input × State
  | 0, output, state => (output, state)
  | n + 1, output, state =>
    let block := readBlock state
    let rest := shake256WriteBlocks readBlock n (output.drop block.1.length) block.2
    (block.1 ++ rest.1, rest.2)

theorem shake256_write_blocks_exact {State : Type} (readBlock : State → Input × State)
    (blocks : Nat) (output : Input) (state : State) :
    let generated := shake256ReadBlocks readBlock blocks state
    shake256WriteBlocks readBlock blocks output state =
      (generated.1 ++ output.drop generated.1.length, generated.2) := by
  induction blocks generalizing output state with
  | zero => rfl
  | succ n ih =>
    let block := readBlock state
    let rest := shake256ReadBlocks readBlock n block.2
    let wrote := shake256WriteBlocks readBlock n (output.drop block.1.length) block.2
    change (block.1 ++ wrote.1, wrote.2) =
      ((block.1 ++ rest.1) ++ output.drop (block.1 ++ rest.1).length, rest.2)
    have wroteEq : wrote = (rest.1 ++ (output.drop block.1.length).drop rest.1.length, rest.2) :=
      ih _ _
    rw [wroteEq, List.length_append, List.drop_drop, List.append_assoc]

/-- The complete-block loop writes exactly the generated prefix when
the destination is its own output region. The returned core seeds the tail. -/
theorem shake256_write_packed_region (words : KeccakWords) (blocks : Nat) (output : Input)
    (size : output.length = 136 * blocks) :
    shake256WriteBlocks keccakReadPacked blocks output words =
      shake256ReadBlocks keccakReadPacked blocks words := by
  rw [shake256_write_blocks_exact]
  have enough : output.length ≤ (shake256ReadBlocks keccakReadPacked blocks words).1.length := by
    rw [shake256_packed_blocks_length]
    exact Nat.le_of_eq size
  rw [List.drop_of_length_le enough, List.append_nil]

/-- Separate the complete output-block loop from the final partial
block, as in the compiled reader. -/
theorem shake256_native_read_split (reader : NativeShakeReader) (count : Nat) :
    let remaining := count - reader.project.1.length
    let leftover := remaining % 136
    let whole := shake256ReadBlocks keccakReadPacked (remaining / 136) reader.words
    let tail := if leftover = 0 then ([], whole.2) else keccakReadPacked whole.2
    let copies := shake256NativeCopies reader.stored reader.cursor count (whole.1 ++ tail.1)
    shake256NativeRead reader count = (copies.1, ⟨copies.2.1, copies.2.2, tail.2⟩) := by
  intro remaining leftover whole tail copies
  have split := shake256_read_blocks_split keccakReadPacked (remaining / 136)
    (if leftover = 0 then 0 else 1) reader.words
  have tailEq : shake256ReadBlocks keccakReadPacked (if leftover = 0 then 0 else 1) whole.2 = tail := by
    by_cases aligned : leftover = 0
    · rw [ite_eq_left aligned]
      exact (ite_eq_left aligned).symm
    · rw [ite_eq_right aligned]
      change ((keccakReadPacked whole.2).1 ++ [], (keccakReadPacked whole.2).2) = tail
      rw [List.append_nil]
      exact (ite_eq_right aligned).symm
  change _ = (whole.1 ++ (shake256ReadBlocks keccakReadPacked
    (if leftover = 0 then 0 else 1) whole.2).1,
    (shake256ReadBlocks keccakReadPacked (if leftover = 0 then 0 else 1) whole.2).2) at split
  rw [tailEq] at split
  exact congrArg (fun generated : Input × KeccakWords =>
    let stored := shake256NativeCopies reader.stored reader.cursor count generated.1
    (stored.1, NativeShakeReader.mk stored.2.1 stored.2.2 generated.2)) split

/-- Write the cached prefix, the complete blocks, and the partial tail
into their corresponding regions of the caller's output. -/
def shake256NativeWrite (reader : NativeShakeReader) (output : Input) : Input × NativeShakeReader :=
  let cache := reader.project.1
  let cachedBytes := cache.take output.length
  let remaining := output.length - cache.length
  let leftover := remaining % 136
  let blocks := remaining / 136
  let destination := (output.drop cachedBytes.length).take (136 * blocks)
  let whole := shake256WriteBlocks keccakReadPacked blocks destination reader.words
  let tail := if leftover = 0 then ([], whole.2) else keccakReadPacked whole.2
  let stored := shake256NativeCopies reader.stored reader.cursor output.length (whole.1 ++ tail.1)
  (cachedBytes ++ whole.1 ++ tail.1.take leftover, ⟨stored.2.1, stored.2.2, tail.2⟩)

theorem shake256_native_write_exact (reader : NativeShakeReader) (output : Input) :
    shake256NativeWrite reader output = shake256NativeRead reader output.length := by
  let cache := reader.project.1
  let cachedBytes := cache.take output.length
  let remaining := output.length - cache.length
  let leftover := remaining % 136
  let blocks := remaining / 136
  let destination := (output.drop cachedBytes.length).take (136 * blocks)
  have partition : leftover + 136 * blocks = remaining := Nat.mod_add_div _ _
  have region : destination.length = 136 * blocks := by
    change ((output.drop cachedBytes.length).take (136 * blocks)).length = _
    rw [List.length_take, List.length_drop]
    apply Nat.min_eq_left
    have prefixBound : cachedBytes.length ≤ cache.length := by
      change (cache.take output.length).length ≤ _
      rw [List.length_take]
      exact Nat.min_le_right _ _
    have fullFits : 136 * blocks ≤ output.length - cache.length := by
      change 136 * blocks ≤ remaining
      omega
    omega
  have wholeEq := shake256_write_packed_region reader.words blocks destination region
  have split := shake256_native_read_split reader output.length
  let whole := shake256ReadBlocks keccakReadPacked blocks reader.words
  let tail := if leftover = 0 then ([], whole.2) else keccakReadPacked whole.2
  let stored := shake256NativeCopies reader.stored reader.cursor output.length (whole.1 ++ tail.1)
  have memoryEq : shake256NativeWrite reader output =
      (cachedBytes ++ whole.1 ++ tail.1.take leftover,
        NativeShakeReader.mk stored.2.1 stored.2.2 tail.2) :=
    congrArg (fun region : Input × KeccakWords =>
      let final := if leftover = 0 then ([], region.2) else keccakReadPacked region.2
      let stored := shake256NativeCopies reader.stored reader.cursor output.length (region.1 ++ final.1)
      (cachedBytes ++ region.1 ++ final.1.take leftover,
        NativeShakeReader.mk stored.2.1 stored.2.2 final.2)) wholeEq
  rw [memoryEq, split]
  change (cachedBytes ++ whole.1 ++ tail.1.take leftover,
    NativeShakeReader.mk stored.2.1 stored.2.2 tail.2) =
    (stored.1, NativeShakeReader.mk stored.2.1 stored.2.2 tail.2)
  apply Prod.ext
  · have fullLength : whole.1.length = 136 * blocks := shake256_packed_blocks_length reader.words blocks
    have subtract : remaining - whole.1.length = leftover := by rw [fullLength]; omega
    have fullFits : whole.1.length ≤ remaining := by rw [fullLength]; omega
    have bytes : stored.1 = cachedBytes ++ (whole.1 ++ tail.1).take remaining := by
      let bytes := cachedBytes ++ (whole.1 ++ tail.1).take remaining
      change (if output.length < cache.length then (bytes, reader.stored, reader.cursor + output.length)
        else if leftover = 0 then (bytes, reader.stored, 0)
        else (bytes, (whole.1 ++ tail.1).drop (remaining - leftover), leftover)).1 = bytes
      by_cases hit : output.length < cache.length
      · exact congrArg Prod.fst (ite_eq_left hit)
      · rw [ite_eq_right hit]
        by_cases aligned : leftover = 0
        · exact congrArg Prod.fst (ite_eq_left aligned)
        · exact congrArg Prod.fst (ite_eq_right aligned)
    change _ = stored.1
    rw [bytes, List.take_append, List.take_of_length_le fullFits, subtract, List.append_assoc]
  · rfl

/-- The full stored-block transition refines the buffered reader state:
output bytes, retained suffix, and the state for generating the next block. -/
theorem shake256_native_read_projection (reader : NativeShakeReader) (count : Nat) :
    Prod.map id NativeShakeReader.project (shake256NativeRead reader count) =
      shake256ReadBuffered reader.project count := by
  let cache := shake256CacheView reader.stored reader.cursor
  let remaining := count - cache.length
  let blocks := remaining / 136 + if remaining % 136 = 0 then 0 else 1
  let generated := shake256ReadBlocks keccakReadPacked blocks reader.words
  let copies := shake256NativeCopies reader.stored reader.cursor count generated.1
  obtain ⟨outputEq, cacheEq⟩ := shake256_native_copies_projection reader.stored generated.1
    reader.cursor count (shake256_packed_blocks_length reader.words blocks)
  have memoryEq :
      Prod.map id NativeShakeReader.project (shake256NativeRead reader count) =
        Prod.map id (Prod.map id keccakScalarView)
          (shake256ReadBufferedWith keccakReadPacked (cache, reader.words) count) := by
    change (copies.1, shake256CacheView copies.2.1 copies.2.2, keccakScalarView generated.2) =
      ((cache ++ generated.1).take count, (cache ++ generated.1).drop count, keccakScalarView generated.2)
    rw [outputEq, cacheEq]
  exact memoryEq.trans (shake256_packed_read_eq cache reader.words count)

theorem shake256_native_write_projection (reader : NativeShakeReader) (output : Input) :
    Prod.map id NativeShakeReader.project (shake256NativeWrite reader output) =
      shake256ReadBuffered reader.project output.length := by
  rw [shake256_native_write_exact]
  exact shake256_native_read_projection reader output.length

/-- The modeled read preserves the fixed-size storage and the cursor range
assumed by the native reader's load and copy instructions. -/
theorem shake256_native_read_storage (reader : NativeShakeReader) (count : Nat)
    (size : reader.stored.length = 136) :
    let next := (shake256NativeRead reader count).2
    next.stored.length = 136 ∧ next.cursor < 136 := by
  let cache := shake256CacheView reader.stored reader.cursor
  let remaining := count - cache.length
  let leftover := remaining % 136
  let blocks := remaining / 136 + if leftover = 0 then 0 else 1
  let generated := (shake256ReadBlocks keccakReadPacked blocks reader.words).1
  let output := cache.take count ++ generated.take remaining
  let copies := shake256NativeCopies reader.stored reader.cursor count generated
  change copies.2.1.length = 136 ∧ copies.2.2 < 136
  have copiesEq : copies = if count < cache.length then (output, reader.stored, reader.cursor + count)
    else if leftover = 0 then (output, reader.stored, 0)
    else (output, generated.drop (remaining - leftover), leftover) := rfl
  rw [copiesEq]
  by_cases hit : count < cache.length
  · have nonzero : reader.cursor ≠ 0 := by
      intro zero
      simp [cache, shake256CacheView, zero] at hit
    have cacheLength : cache.length = 136 - reader.cursor := by
      simp [cache, shake256CacheView, nonzero, List.length_drop, size]
    rw [ite_eq_left hit]
    exact ⟨size, show reader.cursor + count < 136 by omega⟩
  · rw [ite_eq_right hit]
    by_cases aligned : leftover = 0
    · rw [ite_eq_left aligned]
      exact ⟨size, show 0 < 136 by decide⟩
    · rw [ite_eq_right aligned]
      have cursorBound : leftover < 136 := Nat.mod_lt _ (by decide)
      have sizeGenerated : generated.length = 136 * blocks := shake256_packed_blocks_length reader.words blocks
      have blockCount : blocks = remaining / 136 + 1 := by simp [blocks, aligned]
      have decomposition : leftover + 136 * (remaining / 136) = remaining := Nat.mod_add_div _ _
      constructor
      · change (generated.drop (remaining - leftover)).length = 136
        rw [List.length_drop, sizeGenerated, blockCount]
        omega
      · exact cursorBound

/-- Project a serialized read to the buffered reader while retaining its
serialized successor for the next read. -/
theorem shake256_native_memory_read_projection (reader : NativeShakeReader) (padding : Input)
    (count : Nat) (cacheSize : reader.stored.length = 136) (paddingSize : padding.length = 7)
    (cursorValid : reader.cursor < 136) :
    ∃ next : NativeShakeReader,
      shake256NativeMemoryRead (shake256NativeLayout reader (shake256NativeCapacityBytes reader) padding) count =
        some ((shake256ReadBuffered reader.project count).1,
          shake256NativeLayout next (shake256NativeCapacityBytes next) padding) ∧
      next.project = (shake256ReadBuffered reader.project count).2 ∧
      next.stored.length = 136 ∧ next.cursor < 136 := by
  let result := shake256NativeRead reader count
  have memory := shake256_native_memory_read_exact reader padding count cacheSize paddingSize cursorValid
  have projected := shake256_native_read_projection reader count
  have bytes : result.1 = (shake256ReadBuffered reader.project count).1 := congrArg Prod.fst projected
  have state : result.2.project = (shake256ReadBuffered reader.project count).2 := congrArg Prod.snd projected
  refine ⟨result.2, ?_, state, shake256_native_read_storage reader count cacheSize⟩
  change _ = some (result.1, _) at memory
  exact memory.trans (congrArg (fun out => some (out, _)) bytes)

def shake256NativeMemoryReads : List Nat → Input → Option (Input × Input)
  | [], memory => some ([], memory)
  | count :: counts, memory => do
    let (bytes, next) ← shake256NativeMemoryRead memory count
    let (rest, final) ← shake256NativeMemoryReads counts next
    pure (bytes ++ rest, final)

theorem shake256_native_memory_reads_append (left right : List Nat)
    (start middle final first rest : Input)
    (firstReads : shake256NativeMemoryReads left start = some (first, middle))
    (suffix : shake256NativeMemoryReads right middle = some (rest, final)) :
    shake256NativeMemoryReads (left ++ right) start = some (first ++ rest, final) := by
  induction left generalizing start first with
  | nil =>
    have equal : ([], start) = (first, middle) := Option.some.inj firstReads
    obtain ⟨firstEq, startEq⟩ := Prod.mk.inj equal
    simpa [← firstEq, startEq] using suffix
  | cons width widths ih =>
    cases read : shake256NativeMemoryRead start width with
    | none => simp [shake256NativeMemoryReads, read] at firstReads
    | some pair =>
      obtain ⟨head, next⟩ := pair
      cases tail : shake256NativeMemoryReads widths next with
      | none => simp [shake256NativeMemoryReads, read, tail] at firstReads
      | some pair =>
        obtain ⟨pending, ending⟩ := pair
        have equal : (head ++ pending, ending) = (first, middle) := Option.some.inj (by
          simpa [shake256NativeMemoryReads, read, tail] using firstReads)
        obtain ⟨firstEq, endingEq⟩ := Prod.mk.inj equal
        have joined := ih next pending (endingEq ▸ tail)
        simp [shake256NativeMemoryReads, read, joined, ← firstEq, List.append_assoc]

/-- The serialized state can be passed directly into subsequent calls.
The projected output and final state agree with the buffered sequence. -/
theorem shake256_native_memory_reads_projection (counts : List Nat) (reader : NativeShakeReader)
    (padding : Input) (cacheSize : reader.stored.length = 136) (paddingSize : padding.length = 7)
    (cursorValid : reader.cursor < 136) :
    ∃ next : NativeShakeReader,
      shake256NativeMemoryReads counts (shake256NativeLayout reader (shake256NativeCapacityBytes reader) padding) =
        some ((shake256ReadMany counts reader.project).1,
          shake256NativeLayout next (shake256NativeCapacityBytes next) padding) ∧
      next.project = (shake256ReadMany counts reader.project).2 ∧
      next.stored.length = 136 ∧ next.cursor < 136 := by
  induction counts generalizing reader with
  | nil => exact ⟨reader, rfl, rfl, cacheSize, cursorValid⟩
  | cons count counts ih =>
    obtain ⟨next, first, nextEq, size, valid⟩ :=
      shake256_native_memory_read_projection reader padding count cacheSize paddingSize cursorValid
    obtain ⟨final, rest, finalEq, finalSize, finalValid⟩ := ih next size valid
    rw [nextEq] at rest finalEq
    refine ⟨final, ?_, finalEq, finalSize, finalValid⟩
    simp only [shake256NativeMemoryReads, first, Option.bind_eq_bind', Option.bind_some, pure]
    rw [rest, Option.bind_some, shake256ReadMany]

structure NativeFieldPhase (finalize : Input → (Fin 25 → U64))
    (digest : Input → Fin 64 → InputIndexedOracle.Byte) where
  buffered : BufferedFieldPhase finalize digest
  reader : NativeShakeReader
  readerEq : reader.project = buffered.reader

/-- Start the native sampler at the beginning of the framed field stream. -/
def nativeFieldStart (finalize : Input → (Fin 25 → U64))
    (digest : Input → Fin 64 → InputIndexedOracle.Byte)
    (phase : FieldPhase) (empty : phase.consumed = [])
    (reader : NativeShakeReader)
    (seed : shake256NativeFinalize (phase.pending.input.map (fun byte =>
      UScalar.mk (ty := .U8) (BitVec.ofFin byte))) = .ok reader)
    (stateEq : shake256FinalizeInput (phase.pending.input.map (fun byte =>
      UScalar.mk (ty := .U8) (BitVec.ofFin byte))) = .ok (finalize phase.pending.input)) :
    NativeFieldPhase finalize digest := by
  have initialized := shake256_native_finalize_projection (phase.pending.input.map (fun byte =>
    UScalar.mk (ty := .U8) (BitVec.ofFin byte)))
  rw [seed, stateEq] at initialized
  have project : reader.project = (([] : Input), finalize phase.pending.input) :=
    Result.ok.inj initialized
  refine ⟨⟨phase, ([], finalize phase.pending.input), ?_, show 0 < 136 by decide, ?_⟩, reader, project⟩
  · rfl
  · exact ⟨0, by simp [empty], rfl⟩

/-- A fresh framed field phase can start from the packed Rust-shaped
finalizer with an empty, correctly sized reader cache. -/
theorem native_field_start_reference (digest : Input → Fin 64 → InputIndexedOracle.Byte)
    (phase : FieldPhase) (empty : phase.consumed = []) :
    let encode := fun bytes : Input => bytes.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte))
    let finalize := fun bytes => shake256ReferenceFinalize (encode bytes)
    ∃ start : NativeFieldPhase finalize digest, start.buffered.phase = phase ∧
      shake256NativeFinalize (encode phase.pending.input) = .ok start.reader ∧
      start.reader.stored.length = 136 ∧ start.reader.cursor = 0 := by
  intro encode finalize
  have reference := shake256_finalize_input_exact (encode phase.pending.input)
  have packed := shake256_finalize_packed_eq (encode phase.pending.input)
  rw [reference] at packed
  cases status : shake256FinalizePacked (encode phase.pending.input) with
  | fail error =>
    have impossible : Result.fail error = Result.ok (shake256ReferenceFinalize (encode phase.pending.input)) :=
      (congrArg (fun result : Result KeccakWords => keccakScalarView <$> result) status).symm.trans packed
    cases impossible
  | div =>
    have impossible : Result.div = Result.ok (shake256ReferenceFinalize (encode phase.pending.input)) :=
      (congrArg (fun result : Result KeccakWords => keccakScalarView <$> result) status).symm.trans packed
    cases impossible
  | ok words =>
    let reader : NativeShakeReader := ⟨List.replicate 136 0, 0, words⟩
    have seed : shake256NativeFinalize (encode phase.pending.input) = .ok reader :=
      congrArg (fun result : Result KeccakWords =>
        (fun words => (⟨List.replicate 136 0, 0, words⟩ : NativeShakeReader)) <$> result) status
    exact ⟨nativeFieldStart finalize digest phase empty reader seed reference, rfl, seed,
      List.length_replicate, rfl⟩

/-- Preserve the sampler's buffered invariant while advancing the stored-block reader. -/
def nativeFieldStep {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (width : Nat) (small : width ≤ 16) (start : NativeFieldPhase finalize digest) (buffer : Slice U8) :
    NativeFieldPhase finalize digest × Slice U8 :=
  let read := shake256NativeWrite start.reader (List.replicate width 0)
  let buffered := bufferedFieldStep width small start.buffered buffer
  have readEq : Prod.map id NativeShakeReader.project read =
      shake256ReadBuffered start.buffered.reader width := by
    simpa only [List.length_replicate, start.readerEq] using
      shake256_native_write_projection start.reader (List.replicate width 0)
  let raw := toSlice read.1 (by
    rw [show read.1 = (shake256ReadBuffered start.buffered.reader width).1 from congrArg Prod.fst readEq]
    change (List.take width _).length ≤ 16
    rw [List.length_take]
    exact (Nat.min_le_left _ _).trans small)
  (⟨buffered.1, read.2, congrArg Prod.snd readEq⟩, raw)

theorem native_field_step_projection {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (width : Nat) (small : width ≤ 16) (start : NativeFieldPhase finalize digest) (buffer : Slice U8) :
    Prod.map NativeFieldPhase.buffered id (nativeFieldStep width small start buffer) =
      bufferedFieldStep width small start.buffered buffer := by
  have readEq := shake256_native_write_projection start.reader (List.replicate width 0)
  rw [List.length_replicate, start.readerEq] at readEq
  have bytesEq := congrArg Prod.fst readEq
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact congrArg (List.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte))) bytesEq

/-- The actual destination's contents are irrelevant when its length
matches the sampler width. -/
theorem native_field_destination_exact (reader : NativeShakeReader) (buffer : Slice U8)
    (width : Nat) (size : buffer.length = width) :
    shake256NativeWrite reader (buffer.val.map (fun byte => byte.bv.toFin)) =
      shake256NativeWrite reader (List.replicate width 0) := by
  rw [shake256_native_write_exact, shake256_native_write_exact, List.length_map, List.length_replicate]
  rw [show buffer.val.length = width from size]

/-- In the specialized Goldilocks callback, the loaded candidate may
contain arbitrary upper bytes. The 64-bit mask and unsigned comparison
select exactly the candidates in the base field. -/
theorem goldilocks_compiled_candidate (loaded : BitVec 128) :
    let candidate := loaded &&& (18446744073709551615 : BitVec 128)
    candidate.toNat = loaded.toNat % 2^64 ∧
      (candidate < (18446744069414584321 : BitVec 128) ↔
        loaded.toNat % 2^64 < NativeFields.goldilocksModulus) := by
  have lowBits : (loaded &&& (18446744073709551615 : BitVec 128)).toNat =
      loaded.toNat % 2^64 := by
    have mask : (18446744073709551615 : BitVec 128) = BitVec.ofNat 128 (2^64 - 1) := rfl
    rw [mask, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2^64 - 1 < 2^128),
      Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨lowBits, ?_⟩
  change (loaded &&& (18446744073709551615 : BitVec 128)).toNat < NativeFields.goldilocksModulus ↔ _
  rw [lowBits]

private theorem goldilocks_chunk_length (chunks : List Input) (width : ∀ chunk ∈ chunks, chunk.length = 8) :
    chunks.flatten.length = 8 * chunks.length := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
    have exactWidth : chunk.length = 8 := width chunk List.mem_cons_self
    have tailWidth : ∀ bytes ∈ rest, bytes.length = 8 :=
      fun bytes member => width bytes (List.mem_cons_of_mem _ member)
    rw [List.flatten_cons, List.length_append, exactWidth, ih tailWidth, List.length_cons]
    omega

/-- The specialized callback's constant eight-byte counter increment
agrees with the receipt counter for every attempted Goldilocks draw. -/
theorem goldilocks_compiled_receipt_count (initial : BitVec 128) (chunks : List Input)
    (width : ∀ chunk ∈ chunks, chunk.length = 8) (fits : initial.toNat + 8 * chunks.length < 2^128) :
    ((chunks.foldl (fun length _ => length + (8 : BitVec 128)) initial).toNat) =
      initial.toNat + 8 * chunks.length := by
  have counter (attempts : List Input) (sizes : ∀ chunk ∈ attempts, chunk.length = 8) (value : BitVec 128) :
      attempts.foldl (fun length _ => length + (8 : BitVec 128)) value =
        CanonicalTranscriptSampler.rustConsumedLength value attempts := by
    induction attempts generalizing value with
    | nil => rfl
    | cons chunk rest ih =>
      have exactWidth : chunk.length = 8 := sizes chunk (List.mem_cons_self)
      have tailWidth : ∀ bytes ∈ rest, bytes.length = 8 :=
        fun bytes member => sizes bytes (List.mem_cons_of_mem _ member)
      simp only [CanonicalTranscriptSampler.rustConsumedLength, List.foldl_cons, exactWidth]
      exact ih tailWidth _
  have bytes := goldilocks_chunk_length chunks width
  rw [counter chunks width]
  have bound : initial.toNat + chunks.flatten.length < 2^128 := by rwa [bytes]
  rw [CanonicalTranscriptSampler.rustConsumedLength_eq initial chunks bound, bytes]

/-- The little-endian i128 store followed by the 64-byte digest copy
produces the modeled 80-byte Goldilocks field receipt. -/
theorem goldilocks_compiled_receipt_bytes (world : World) (initial : Input) (chunks : List Input)
    (width : ∀ chunk ∈ chunks, chunk.length = 8)
    (fits : initial.length + chunks.flatten.length < 2^128) :
    let start := BitVec.ofNat 128 initial.length
    let counter := chunks.foldl (fun length _ => length + (8 : BitVec 128)) start
    let consumed := initial ++ chunks.flatten
    let digest := InputIndexedOracle.bytes world
      (NativeTranscript.utf8 "HasteBoots consumed field bytes v1" ++ consumed) 0 64
    counter.toLEBytes.map BitVec.toFin ++ digest = (NativeTranscript.receipt world consumed).run.1 := by
  intro start counter consumed digest
  have initialFits : initial.length < 2^128 := by omega
  have initialEq : start.toNat = initial.length := by
    change (BitVec.ofNat 128 initial.length).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt initialFits]
  have countFits : start.toNat + 8 * chunks.length < 2^128 := by
    rw [initialEq, ← goldilocks_chunk_length chunks width]
    exact fits
  have countEq : counter.toNat = consumed.length := by
    change (chunks.foldl (fun length _ => length + (8 : BitVec 128)) start).toNat = _
    rw [goldilocks_compiled_receipt_count start chunks width countFits, initialEq,
      ← goldilocks_chunk_length chunks width]
    exact List.length_append.symm
  change counter.toLEBytes.map BitVec.toFin ++ digest =
    TranscriptFrame.littleEndian 16 consumed.length ++ digest
  rw [bitvec_le_bytes 16 counter, countEq]

/-- The compiled signed-byte test partitions digest updates at 128,
and both stored cursor values fit without truncation. -/
theorem goldilocks_digest_cursor_word (cursor : BitVec 8) (valid : cursor.toNat < 136) :
    let position := cursor.setWidth 64
    let updated := if BitVec.slt (-1 : BitVec 8) cursor then position + 8 else position - 128
    (updated.setWidth 8).toNat =
      if cursor.toNat < 128 then cursor.toNat + 8 else cursor.toNat - 128 := by
  intro position updated
  have branchCheck : ∀ byte : Fin 256,
      BitVec.slt (-1 : BitVec 8) (BitVec.ofFin byte) =
        BitVec.ult (BitVec.ofFin byte : BitVec 8) 128 := by
    decide +kernel
  have branch : BitVec.slt (-1 : BitVec 8) cursor = BitVec.ult cursor 128 :=
    branchCheck cursor.toFin
  have positionEq : position.toNat = cursor.toNat := BitVec.toNat_setWidth_of_le (by decide)
  change ((if BitVec.slt (-1 : BitVec 8) cursor then position + 8 else position - 128).setWidth 8).toNat = _
  rw [branch]
  by_cases short : cursor.toNat < 128
  · have hit : BitVec.ult cursor 128 = true := by
      change decide (cursor.toNat < (128 : BitVec 8).toNat) = true
      exact decide_eq_true short
    rw [ite_eq_left hit, ite_eq_left short, BitVec.toNat_setWidth, BitVec.toNat_add, positionEq]
    change ((cursor.toNat + 8) % 2^64) % 2^8 = _
    rw [Nat.mod_eq_of_lt (by omega : cursor.toNat + 8 < 2^64), Nat.mod_eq_of_lt (by omega)]
  · have miss : BitVec.ult cursor 128 = false := by
      change decide (cursor.toNat < (128 : BitVec 8).toNat) = false
      exact decide_eq_false short
    have wide : (128 : BitVec 64) ≤ position := by
      change 128 ≤ position.toNat
      rw [positionEq]
      omega
    have noHit : ¬ BitVec.ult cursor 128 = true := fun hit => Bool.noConfusion (miss.symm.trans hit)
    rw [ite_eq_right noHit, ite_eq_right short,
      BitVec.toNat_setWidth, BitVec.toNat_sub_of_le wide, positionEq]
    change (cursor.toNat - 128) % 2^8 = _
    exact Nat.mod_eq_of_lt (by omega)

/-- Appending an eight-byte candidate either fits in the pending rate
buffer or completes one block and leaves exactly the uncopied suffix. -/
theorem goldilocks_digest_update_exact (words : KeccakWords) (pending chunk : List U8)
    (pendingFits : pending.length < 136) (width : chunk.length = 8) :
    let joined := pending ++ chunk
    let room := 136 - pending.length
    let update := shake256AbsorbPackedBlocks words joined
    (pending.length < 128 → update.1 = words ∧ update.2.val = joined) ∧
      (128 ≤ pending.length →
        ∃ full : 136 ≤ joined.length,
          joined.take 136 = pending ++ chunk.take room ∧
          update.1 = shake256AbsorbPackedBlock words (shake256FullBlock joined full) ∧
          update.2.val = chunk.drop room ∧ update.2.val.length = pending.length - 128) := by
  intro joined room update
  have joinedLength : joined.length = pending.length + 8 := by
    change (pending ++ chunk).length = _
    rw [List.length_append, width]
  constructor
  · intro short
    have partialInput : ¬ 136 ≤ joined.length := by omega
    change (shake256AbsorbPackedBlocks words joined).1 = words ∧
      (shake256AbsorbPackedBlocks words joined).2.val = joined
    rw [shake256AbsorbPackedBlocks.eq_def words joined, dite_eq_right partialInput]
    exact ⟨rfl, rfl⟩
  · intro crosses
    have full : 136 ≤ joined.length := by omega
    have head : joined.take 136 = pending ++ chunk.take room := by
      change (pending ++ chunk).take 136 = _
      rw [List.take_append, List.take_of_length_le pendingFits.le]
    have suffix : joined.drop 136 = chunk.drop room := by
      change (pending ++ chunk).drop 136 = _
      rw [List.drop_append, List.drop_of_length_le pendingFits.le, List.nil_append]
    have shortTail : ¬ 136 ≤ (joined.drop 136).length := by
      rw [List.length_drop, joinedLength]
      omega
    let next := shake256AbsorbPackedBlock words (shake256FullBlock joined full)
    have updateEq : update = (next, ⟨joined.drop 136, Nat.lt_of_not_ge shortTail⟩) := by
      change shake256AbsorbPackedBlocks words joined = _
      rw [shake256AbsorbPackedBlocks.eq_def words joined, dite_eq_left full]
      change shake256AbsorbPackedBlocks next (joined.drop 136) = _
      rw [shake256AbsorbPackedBlocks.eq_def next (joined.drop 136), dite_eq_right shortTail]
    refine ⟨full, head, ?_, ?_, ?_⟩
    · rw [updateEq]
    · rw [updateEq]
      exact suffix
    · rw [updateEq]
      change (joined.drop 136).length = _
      rw [List.length_drop, joinedLength]
      omega

/-- A finalized receipt digest reader supplies the exact 64 bytes
copied into the receipt. The digest request uses the receipt domain and
the complete consumed stream. -/
theorem goldilocks_receipt_digest_memory_read
    (digest : Input → Fin 64 → InputIndexedOracle.Byte) (consumed : Input)
    (reader : NativeShakeReader) (padding : Input) (paddingSize : padding.length = 7)
    (cacheSize : reader.stored.length = 136) (cursorZero : reader.cursor = 0) :
    let input := NativeTranscript.utf8 "HasteBoots consumed field bytes v1" ++ consumed
    let encode := fun bytes : Input => bytes.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte))
    let finalize := fun bytes => shake256ReferenceFinalize (encode bytes)
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    shake256NativeFinalize (encode input) = .ok reader →
    ∃ next : NativeShakeReader,
      shake256NativeMemoryRead (shake256NativeLayout reader (shake256NativeCapacityBytes reader) padding) 64 =
        some (InputIndexedOracle.bytes world input 0 64,
          shake256NativeLayout next (shake256NativeCapacityBytes next) padding) := by
  intro input encode finalize world seed
  have initialized := shake256_native_finalize_projection (encode input)
  rw [seed, shake256_finalize_input_exact] at initialized
  have ready : reader.project = (([] : Input), finalize input) := Result.ok.inj initialized
  have cursorValid : reader.cursor < 136 := by rw [cursorZero]; decide
  obtain ⟨next, loaded, _, _, _⟩ :=
    shake256_native_memory_read_projection reader padding 64 cacheSize paddingSize cursorValid
  have first : (shake256ReadBuffered reader.project 64).1 = InputIndexedOracle.bytes world input 0 64 := by
    rw [ready]
    exact (shake256_rust_buffered_step finalize shake256KeccakPermute digest input
      0 64 0 [] (finalize input) rfl (by decide) ⟨0, rfl, rfl⟩).1
  rw [first] at loaded
  exact ⟨next, loaded⟩

/-- Compute the receipt from the actual sequence of digest updates and
the constant-width counter used by the compiled Goldilocks callback. -/
def goldilocksPackedReceipt (initial : Input) (chunks : List Input) : Result Input :=
  let encode := fun bytes : Input => bytes.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte))
  let domain := NativeTranscript.utf8 "HasteBoots consumed field bytes v1"
  let counter := chunks.foldl (fun length _ => length + (8 : BitVec 128)) (BitVec.ofNat 128 initial.length)
  (fun state => counter.toLEBytes.map BitVec.toFin ++ (shake256RustRateBytes state).take 64) <$>
    (keccakScalarView <$> shake256FinalizeChunksPacked (encode (domain ++ initial)) (chunks.map encode))

theorem goldilocks_packed_receipt_exact (digest : Input → Fin 64 → InputIndexedOracle.Byte)
    (initial : Input) (chunks : List Input) (width : ∀ chunk ∈ chunks, chunk.length = 8)
    (fits : initial.length + chunks.flatten.length < 2^128) :
    let encode := fun bytes : Input => bytes.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte))
    let finalize := fun bytes => shake256ReferenceFinalize (encode bytes)
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    goldilocksPackedReceipt initial chunks =
      .ok (NativeTranscript.receipt world (initial ++ chunks.flatten)).run.1 := by
  intro encode finalize world
  let domain := NativeTranscript.utf8 "HasteBoots consumed field bytes v1"
  let counter := chunks.foldl (fun length _ => length + (8 : BitVec 128)) (BitVec.ofNat 128 initial.length)
  let input := domain ++ (initial ++ chunks.flatten)
  have inputEq : encode (domain ++ initial) ++ (chunks.map encode).flatten = encode input := by
    simp only [encode, input, List.map_append, List.map_flatten, List.append_assoc]
  have packed : keccakScalarView <$> shake256FinalizeChunksPacked
      (encode (domain ++ initial)) (chunks.map encode) = .ok (finalize input) := by
    rw [shake256_finalize_chunks_packed_exact, inputEq, shake256_finalize_packed_eq,
      shake256_finalize_input_exact]
  have bytes : (shake256RustRateBytes (finalize input)).take 64 = InputIndexedOracle.bytes world input 0 64 := by
    have output := (shake256_rust_buffered_step finalize shake256KeccakPermute digest input 0 64 0 []
      (finalize input) rfl (by decide) ⟨0, rfl, rfl⟩).1
    change (shake256RustRateBytes (finalize input) ++ []).take 64 = _ at output
    simpa only [List.append_nil] using output
  change (fun state => counter.toLEBytes.map BitVec.toFin ++ (shake256RustRateBytes state).take 64) <$>
    (keccakScalarView <$> shake256FinalizeChunksPacked (encode (domain ++ initial)) (chunks.map encode)) = _
  rw [packed]
  change Result.ok (counter.toLEBytes.map BitVec.toFin ++ (shake256RustRateBytes (finalize input)).take 64) = _
  rw [bytes]
  exact congrArg Result.ok (goldilocks_compiled_receipt_bytes world initial chunks width fits)

/-- The sampler callback's output slice and next reader agree with the
operation on the serialized reader object. -/
theorem native_field_memory_step {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (width : Nat) (small : width ≤ 16) (start : NativeFieldPhase finalize digest)
    (buffer : Slice U8) (padding : Input) (cacheSize : start.reader.stored.length = 136)
    (paddingSize : padding.length = 7) (cursorValid : start.reader.cursor < 136) :
    let memory := shake256NativeLayout start.reader (shake256NativeCapacityBytes start.reader) padding
    let result := nativeFieldStep width small start buffer
    let next := result.1.reader
    ∃ bytes, shake256NativeMemoryRead memory width =
      some (bytes, shake256NativeLayout next (shake256NativeCapacityBytes next) padding) ∧
      result.2.val = bytes.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte)) ∧
      result.1.buffered.phase.consumed = start.buffered.phase.consumed ++ bytes ∧
      next.stored.length = 136 ∧ next.cursor < 136 := by
  intro memory result next
  let read := shake256NativeRead start.reader width
  have writeEq : shake256NativeWrite start.reader (List.replicate width 0) = read := by
    rw [shake256_native_write_exact, List.length_replicate]
  have nextEq : next = read.2 := congrArg Prod.snd writeEq
  refine ⟨read.1, ?_, ?_, ?_, ?_⟩
  · rw [nextEq]
    exact shake256_native_memory_read_exact start.reader padding width cacheSize paddingSize cursorValid
  · exact congrArg (fun output : Input × NativeShakeReader =>
      output.1.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte))) writeEq
  · have readEq := (shake256_native_read_projection start.reader width).trans
      (congrArg (fun reader => shake256ReadBuffered reader width) start.readerEq)
    have bytes : read.1 = (shake256ReadBuffered start.buffered.reader width).1 := congrArg Prod.fst readEq
    change start.buffered.phase.consumed ++ (shake256ReadBuffered start.buffered.reader width).1 =
      start.buffered.phase.consumed ++ read.1
    rw [bytes]
  · rw [nextEq]
    exact shake256_native_read_storage start.reader width cacheSize

def nativeFieldCallback (finalize : Input → (Fin 25 → U64))
    (digest : Input → Fin 64 → InputIndexedOracle.Byte)
    (width : Nat) (small : width ≤ 16) :
    MutSliceFnMut (NativeFieldPhase finalize digest) (Slice U8) Unit where
  FnOnceInst := ⟨fun start buffer => .ok ((), (nativeFieldStep width small start buffer).2)⟩
  call_mut start buffer :=
    let (next, raw) := nativeFieldStep width small start buffer
    .ok ((), next, raw)

/-- Every candidate in a successful sampler trace, including rejected
candidates, is read from the serialized successor of the preceding one. -/
theorem native_field_memory_trace {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (start final : NativeFieldPhase finalize digest) (chunks : List (Slice U8)) (value : U128)
    (padding : Input) (paddingSize : padding.length = 7) :
    let small := (UScalar.le_equiv _ _).mp fits
    let encode := fun byte : InputIndexedOracle.Byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte)
    let serialize := fun state : NativeFieldPhase finalize digest =>
      shake256NativeLayout state.reader (shake256NativeCapacityBytes state.reader) padding
    SuccessfulReads (nativeFieldCallback finalize digest sampler.bytes.val small) sampler fits
      start chunks value final →
    start.reader.stored.length = 136 → start.reader.cursor < 136 →
    ∃ bytes, shake256NativeMemoryReads (List.replicate chunks.length sampler.bytes.val) (serialize start) =
      some (bytes, serialize final) ∧ bytes.map encode = (chunks.map (fun chunk => chunk.val)).flatten ∧
        final.buffered.phase.consumed = start.buffered.phase.consumed ++ bytes ∧
        final.reader.stored.length = 136 ∧ final.reader.cursor < 136 := by
  intro small encode serialize trace
  have step (current next : NativeFieldPhase finalize digest) (raw : Slice U8)
      (observed : ∀ buffer, buffer.length = sampler.bytes.val →
        (nativeFieldCallback finalize digest sampler.bytes.val small).call_mut current buffer =
          .ok ((), next, raw)) (cacheSize : current.reader.stored.length = 136)
      (cursorValid : current.reader.cursor < 136) :
      ∃ bytes, shake256NativeMemoryRead (serialize current) sampler.bytes.val =
        some (bytes, serialize next) ∧ bytes.map encode = raw.val ∧
          next.buffered.phase.consumed = current.buffered.phase.consumed ++ bytes ∧
          next.reader.stored.length = 136 ∧ next.reader.cursor < 136 := by
    let buffer := toSlice (List.replicate sampler.bytes.val 0) (by
      rw [List.length_replicate]
      exact Nat.le_trans small (by decide : (16#usize).val ≤ 16))
    have width : buffer.length = sampler.bytes.val := by
      change ((List.replicate sampler.bytes.val (0 : InputIndexedOracle.Byte)).map _).length = _
      rw [List.length_map, List.length_replicate]
    let result := nativeFieldStep sampler.bytes.val small current buffer
    have eq : ((), result.1, result.2) = ((), next, raw) := Result.ok.inj (observed buffer width)
    have pairEq : result = (next, raw) := congrArg Prod.snd eq
    obtain ⟨bytes, writes, output, consumed, size, valid⟩ :=
      native_field_memory_step sampler.bytes.val small current buffer padding cacheSize paddingSize cursorValid
    change result.1.reader.stored.length = 136 at size
    change result.1.reader.cursor < 136 at valid
    change result.2.val = _ at output
    change result.1.buffered.phase.consumed = _ at consumed
    change _ = some (bytes, serialize result.1) at writes
    rw [pairEq] at writes output consumed size valid
    exact ⟨bytes, writes, output.symm, consumed, size, valid⟩
  induction trace with
  | accepted current next raw width read below =>
    intro cacheSize cursorValid
    obtain ⟨bytes, writes, output, consumed, size, valid⟩ := step current next raw read cacheSize cursorValid
    exact ⟨bytes, by simp only [List.length_cons, List.length_nil, List.replicate_succ,
      List.replicate_zero, shake256NativeMemoryReads, writes, Option.bind_eq_bind', Option.bind_some,
      pure, List.append_nil], by simpa only [List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil] using output, consumed, size, valid⟩
  | rejected current next raw width read above tail ih =>
    intro cacheSize cursorValid
    obtain ⟨first, writes, output, consumed, size, valid⟩ := step current next raw read cacheSize cursorValid
    obtain ⟨rest, reads, allOutput, allConsumed, endSize, endValid⟩ := ih size valid
    refine ⟨first ++ rest, ?_, ?_, ?_, endSize, endValid⟩
    · simp only [List.length_cons, List.replicate_succ, shake256NativeMemoryReads, writes,
        Option.bind_eq_bind', Option.bind_some, reads, pure]
    · simp only [List.map_append, output, allOutput, List.map_cons, List.flatten_cons]
    · rw [allConsumed, consumed, List.append_assoc]

theorem native_field_trace_projection {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (start final : NativeFieldPhase finalize digest) (chunks : List (Slice U8)) (value : U128) :
    let small := (UScalar.le_equiv _ _).mp fits
    SuccessfulReads (nativeFieldCallback finalize digest sampler.bytes.val small) sampler fits
      start chunks value final →
    SuccessfulReads (bufferedFieldCallback finalize digest sampler.bytes.val small) sampler fits
      start.buffered chunks value final.buffered := by
  intro small trace
  have step (current next : NativeFieldPhase finalize digest) (buffer raw : Slice U8)
      (observed : (nativeFieldCallback finalize digest sampler.bytes.val small).call_mut current buffer =
        .ok ((), next, raw)) :
      (bufferedFieldCallback finalize digest sampler.bytes.val small).call_mut current.buffered buffer =
        .ok ((), next.buffered, raw) := by
    let result := nativeFieldStep sampler.bytes.val small current buffer
    have outcome : ((), result.1, result.2) = ((), next, raw) := Result.ok.inj observed
    have projected := congrArg
      (fun outcome : Unit × NativeFieldPhase finalize digest × Slice U8 =>
        (outcome.2.1.buffered, outcome.2.2)) outcome
    have agrees := (native_field_step_projection sampler.bytes.val small current buffer).symm.trans projected
    exact congrArg (fun result => Result.ok ((), result.1, result.2)) agrees
  induction trace with
  | accepted current next raw width read below =>
    exact .accepted current.buffered next.buffered raw width
      (fun buffer h => step current next buffer raw (read buffer h)) below
  | rejected current next raw width read above _ ih =>
    exact .rejected current.buffered next.buffered raw width
      (fun buffer h => step current next buffer raw (read buffer h)) above ih

/-- Every completed buffered retry trace can run on the native SHAKE reader. -/
theorem native_field_trace_lift {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (initial final : BufferedFieldPhase finalize digest) (chunks : List (Slice U8)) (value : U128)
    (start : NativeFieldPhase finalize digest) :
    let small := (UScalar.le_equiv _ _).mp fits
    SuccessfulReads (bufferedFieldCallback finalize digest sampler.bytes.val small)
      sampler fits initial chunks value final →
    start.buffered = initial →
    ∃ finish : NativeFieldPhase finalize digest, finish.buffered = final ∧
      SuccessfulReads (nativeFieldCallback finalize digest sampler.bytes.val small)
        sampler fits start chunks value finish := by
  intro small trace
  have step (current : NativeFieldPhase finalize digest)
      (phase next : BufferedFieldPhase finalize digest) (raw : Slice U8)
      (project : current.buffered = phase)
      (observe : ∀ buffer, buffer.length = sampler.bytes.val →
        (bufferedFieldCallback finalize digest sampler.bytes.val small).call_mut phase buffer =
          .ok ((), next, raw)) :
      ∃ finished : NativeFieldPhase finalize digest, finished.buffered = next ∧
        ∀ buffer, buffer.length = sampler.bytes.val →
          (nativeFieldCallback finalize digest sampler.bytes.val small).call_mut current buffer =
            .ok ((), finished, raw) := by
    let scratch := toSlice (List.replicate sampler.bytes.val 0) (by simpa using small)
    have scratchWidth : scratch.length = sampler.bytes.val := by
      change ((List.replicate sampler.bytes.val (0 : InputIndexedOracle.Byte)).map _).length = _
      rw [List.length_map, List.length_replicate]
    let result := nativeFieldStep sampler.bytes.val small current scratch
    have read := observe scratch scratchWidth
    rw [← project] at read
    have bufferedResult :
        ((), (bufferedFieldStep sampler.bytes.val small current.buffered scratch).1,
          (bufferedFieldStep sampler.bytes.val small current.buffered scratch).2) = ((), next, raw) :=
      Result.ok.inj read
    have projected := native_field_step_projection sampler.bytes.val small current scratch
    have equal : (result.1.buffered, result.2) = (next, raw) :=
      projected.trans (congrArg Prod.snd bufferedResult)
    refine ⟨result.1, congrArg Prod.fst equal, ?_⟩
    intro buffer _
    have rawAt : result.2 = raw := congrArg Prod.snd equal
    rw [← rawAt]
    rfl
  induction trace generalizing start with
  | accepted current next raw width observe below =>
      intro initialEq
      obtain ⟨finish, finalEq, read⟩ := step start current next raw initialEq observe
      exact ⟨finish, finalEq, .accepted start finish raw width read below⟩
  | rejected current next raw width observe above _ ih =>
      intro initialEq
      obtain ⟨middle, middleEq, read⟩ := step start current next raw initialEq observe
      obtain ⟨finish, finalEq, rest⟩ := ih middle middleEq
      exact ⟨finish, finalEq, .rejected start middle raw width read above rest⟩

private theorem native_field_sample_reads {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (start final : NativeFieldPhase finalize digest) (value : U128) :
    let small := (UScalar.le_equiv _ _).mp fits
    CanonicalSampler.sample (nativeFieldCallback finalize digest sampler.bytes.val small) sampler start =
      .ok (value, final) →
    ∃ chunks, SuccessfulReads (nativeFieldCallback finalize digest sampler.bytes.val small)
      sampler fits start chunks value final := by
  intro small success
  have reader (state : NativeFieldPhase finalize digest) :
      ∃ next raw, raw.length = sampler.bytes.val ∧ ∀ input, input.length = sampler.bytes.val →
        (nativeFieldCallback finalize digest sampler.bytes.val small).call_mut state input =
          .ok ((), next, raw) := by
    let empty := toSlice [] (by decide)
    let result := nativeFieldStep sampler.bytes.val small state empty
    have rawEq := congrArg Prod.snd (native_field_step_projection sampler.bytes.val small state empty)
    have width : result.2.length = sampler.bytes.val := by
      change result.2 = _ at rawEq
      rw [rawEq]
      exact buffered_field_step_width sampler.bytes.val small state.buffered empty
    exact ⟨result.1, result.2, width, fun _ _ => rfl⟩
  exact (sample_success_iff fits reader start final value).mp success

theorem native_field_sample_lift {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (start : NativeFieldPhase finalize digest) (final : FieldPhase) (value : U128) :
    let small := (UScalar.le_equiv _ _).mp fits
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    CanonicalSampler.sample (phaseCallback world sampler.bytes.val small) sampler start.buffered.phase =
      .ok (value, final) →
    ∃ finish : NativeFieldPhase finalize digest, finish.buffered.phase = final ∧
      CanonicalSampler.sample (nativeFieldCallback finalize digest sampler.bytes.val small) sampler start =
        .ok (value, finish) := by
  intro small world success
  obtain ⟨buffered, phaseAt, bufferedSample⟩ :=
    (buffered_field_sample_iff sampler fits start.buffered final value).mp success
  have reader (state : BufferedFieldPhase finalize digest) :
      ∃ next raw, raw.length = sampler.bytes.val ∧ ∀ input, input.length = sampler.bytes.val →
        (bufferedFieldCallback finalize digest sampler.bytes.val small).call_mut state input =
          .ok ((), next, raw) := by
    let empty := toSlice [] (by decide)
    let result := bufferedFieldStep sampler.bytes.val small state empty
    exact ⟨result.1, result.2, buffered_field_step_width _ _ _ _, fun _ _ => rfl⟩
  obtain ⟨chunks, trace⟩ := (sample_success_iff fits reader start.buffered buffered value).mp bufferedSample
  obtain ⟨finish, bufferedAt, lifted⟩ :=
    native_field_trace_lift sampler fits start.buffered buffered chunks value start trace rfl
  exact ⟨finish, (congrArg BufferedFieldPhase.phase bufferedAt).trans phaseAt,
    sample_of_successful_reads lifted⟩

theorem native_field_sample_projection {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (start final : NativeFieldPhase finalize digest) (value : U128) :
    let small := (UScalar.le_equiv _ _).mp fits
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    CanonicalSampler.sample (nativeFieldCallback finalize digest sampler.bytes.val small) sampler start =
      .ok (value, final) →
    CanonicalSampler.sample (phaseCallback world sampler.bytes.val small) sampler start.buffered.phase =
      .ok (value, final.buffered.phase) := by
  intro small world success
  obtain ⟨chunks, trace⟩ := native_field_sample_reads sampler fits start final value success
  exact sample_of_successful_reads (buffered_field_trace_projection sampler fits _ _ chunks value
    (native_field_trace_projection sampler fits start final chunks value trace))

/-- Lift a completed modeled vector to the same ordered native sampler calls. -/
theorem native_field_coefficients_lift {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (count : Nat) (start : NativeFieldPhase finalize digest) (final : FieldPhase)
    (values : List U128) :
    let small := (UScalar.le_equiv _ _).mp fits
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    sampleCoefficients sampler (phaseCallback world sampler.bytes.val small) count start.buffered.phase =
      .ok (values, final) →
    ∃ finish : NativeFieldPhase finalize digest, finish.buffered.phase = final ∧
      sampleCoefficients sampler (nativeFieldCallback finalize digest sampler.bytes.val small) count start =
        .ok (values, finish) := by
  intro small world success
  induction count generalizing start final values with
  | zero =>
      obtain ⟨valuesAt, finalAt⟩ := Prod.mk.inj (Result.ok.inj success)
      exact ⟨start, finalAt, by simp only [sampleCoefficients, ← valuesAt]⟩
  | succ count ih =>
      let modeled := phaseCallback world sampler.bytes.val small
      let native := nativeFieldCallback finalize digest sampler.bytes.val small
      change sampleCoefficients sampler modeled (count + 1) start.buffered.phase = _ at success
      cases first : CanonicalSampler.sample modeled sampler start.buffered.phase with
      | fail error => simp [sampleCoefficients, first] at success
      | div => simp [sampleCoefficients, first] at success
      | ok pair =>
          obtain ⟨head, next⟩ := pair
          cases tail : sampleCoefficients sampler modeled count next with
          | fail error => simp [sampleCoefficients, first, tail] at success
          | div => simp [sampleCoefficients, first, tail] at success
          | ok pair =>
              obtain ⟨rest, ending⟩ := pair
              obtain ⟨valuesAt, finalAt⟩ := Prod.mk.inj (Result.ok.inj (by
                simpa only [sampleCoefficients, first, tail, bind_tc_ok] using success :
                  Result.ok (head :: rest, ending) = Result.ok (values, final)))
              obtain ⟨middle, phaseAt, sampled⟩ := native_field_sample_lift sampler fits start next head first
              obtain ⟨finish, finishAt, sampledTail⟩ := ih middle ending rest (by rw [phaseAt]; exact tail)
              refine ⟨finish, finishAt.trans finalAt, ?_⟩
              change CanonicalSampler.sample native sampler start = _ at sampled
              change sampleCoefficients sampler native count middle = _ at sampledTail
              change sampleCoefficients sampler native (count + 1) start = _
              simp only [sampleCoefficients, sampled, bind_tc_ok, sampledTail, valuesAt]

/-- A complete field vector uses the same reader for every coefficient
and projects to the existing transcript-level request proof. -/
theorem native_field_coefficients_projection {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (count : Nat) (start final : NativeFieldPhase finalize digest) (values : List U128) :
    let small := (UScalar.le_equiv _ _).mp fits
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    sampleCoefficients sampler (nativeFieldCallback finalize digest sampler.bytes.val small) count start =
      .ok (values, final) →
    sampleCoefficients sampler (phaseCallback world sampler.bytes.val small) count start.buffered.phase =
      .ok (values, final.buffered.phase) := by
  intro small world success
  induction count generalizing start final values with
  | zero =>
    have equal : ([], start) = (values, final) := Result.ok.inj success
    cases equal
    rfl
  | succ count ih =>
    let callback := nativeFieldCallback finalize digest sampler.bytes.val small
    change sampleCoefficients sampler callback (count + 1) start = .ok (values, final) at success
    cases first : CanonicalSampler.sample callback sampler start with
    | fail error => simp [sampleCoefficients, first] at success
    | div => simp [sampleCoefficients, first] at success
    | ok pair =>
      obtain ⟨head, next⟩ := pair
      cases tail : sampleCoefficients sampler callback count next with
      | fail error => simp [sampleCoefficients, first, tail] at success
      | div => simp [sampleCoefficients, first, tail] at success
      | ok pair =>
        obtain ⟨rest, ending⟩ := pair
        have equal : (head :: rest, ending) = (values, final) := Result.ok.inj (by
          simpa only [sampleCoefficients, first, tail, bind_tc_ok] using success)
        obtain ⟨valuesEq, finalEq⟩ := Prod.mk.inj equal
        have headEq : CanonicalSampler.sample (phaseCallback world sampler.bytes.val small)
            sampler start.buffered.phase = .ok (head, next.buffered.phase) :=
          native_field_sample_projection sampler fits start next head first
        have tailEq := ih next ending rest tail
        simp only [sampleCoefficients, headEq, tailEq, bind_tc_ok, valuesEq, finalEq]

/-- A completed native extension vector has one transcript fuel witness
per coefficient, with the reader state threaded through all draws. -/
theorem native_field_coefficients_completed {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (p : Nat) (pEq : sampler.p.val = p) (mask : sampler.mask.val = CanonicalByteSampler.nativeMask p)
    (width : sampler.bytes.val = CanonicalByteSampler.byteCount p)
    (count : Nat) (start final : NativeFieldPhase finalize digest) (values : List U128) :
    let small := (UScalar.le_equiv _ _).mp fits
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    sampleCoefficients sampler (nativeFieldCallback finalize digest sampler.bytes.val small) count start =
      .ok (values, final) →
    ∃ fuels : List Nat, fuels.length = count ∧
      completedCoefficients p world fuels start.buffered.phase =
        some (values.map UScalar.val, final.buffered.phase) := by
  intro small world success
  have projected := native_field_coefficients_projection sampler fits count start final values success
  apply (phase_callback_coefficients_iff sampler world p pEq mask width fits count
    start.buffered.phase final.buffered.phase values).mp
  have callbackEq (n : Nat) (eq : sampler.bytes.val = n) :
      phaseCallback world n (eq ▸ small) = phaseCallback world sampler.bytes.val small := by
    cases eq
    rfl
  rw [callbackEq _ width]
  exact projected

/-- A vector assembled from successful scalar samples is a completed run
of the shared candidate collector, for a single candidate budget. -/
theorem completed_coefficients_execute (p : Nat) (world : World)
    (fuels : List Nat) (start : NativeFieldVector.State) (values : List Nat)
    (final : FieldPhase) (countAt : start.remaining = fuels.length)
    (completed : completedCoefficients p world fuels start.phase = some (values, final)) :
    ∃ budget, let result := (NativeFieldVector.execute p budget start world).1
      result.remaining = 0 ∧ result.values = start.values ++ values ∧ result.phase = final := by
  induction fuels generalizing start values final with
  | nil =>
    have same := Option.some.inj completed
    obtain ⟨valuesAt, finalAt⟩ := Prod.mk.inj same
    exact ⟨0, countAt, by rw [← valuesAt, List.append_nil]; rfl, finalAt⟩
  | cons fuel rest ih =>
    let trial := (CanonicalTranscriptSampler.executePrefix p fuel start.phase world).1
    change (do
      let raw ← trial.accepted
      let (tail, phase) ← completedCoefficients p world rest trial.phase
      some (CanonicalTranscriptSampler.candidate p raw :: tail, phase)) = some (values, final) at completed
    obtain ⟨raw, found, later⟩ := Option.bind_eq_some_iff.mp completed
    obtain ⟨⟨tail, phase⟩, tailAt, outputAt⟩ := Option.bind_eq_some_iff.mp later
    have pending : start.remaining ≠ 0 := by simp [countAt]
    obtain ⟨used, advanced⟩ := NativeFieldVector.execute_through_accept p fuel start world pending raw found
    let next := NativeFieldVector.advance p start trial
    have left : next.remaining = rest.length := by
      simp only [next, NativeFieldVector.advance, found, countAt, List.length_cons]
      omega
    have nextValues : next.values = start.values ++ [CanonicalTranscriptSampler.candidate p raw] := by
      simp only [next, NativeFieldVector.advance, found]
    have nextPhase : next.phase = trial.phase := by simp only [next, NativeFieldVector.advance, found]
    obtain ⟨laterBudget, last⟩ := ih next tail phase left (by rwa [nextPhase])
    refine ⟨used + laterBudget, ?_⟩
    simp only [NativeFieldVector.execute_add, advanced]
    obtain ⟨valuesAt, finalAt⟩ := Prod.mk.inj (Option.some.inj outputAt)
    simpa only [next, nextValues, List.append_assoc, List.singleton_append, valuesAt, finalAt] using last

/-- Successful native reader samples for the same typed request agree with
the finished modeled request on every accepted integer and on the final phase. -/
theorem native_field_coefficients_finished_request {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (p : Nat) (pEq : sampler.p.val = p) (mask : sampler.mask.val = CanonicalByteSampler.nativeMask p)
    (width : sampler.bytes.val = CanonicalByteSampler.byteCount p)
    (fuel : Nat) (before : NativeTranscript.Transcript) (kind : TypedFieldRequest.Kind)
    (label : Input) (count : NativeUsizeMessage.Usize)
    (start final : NativeFieldPhase finalize digest) (values : List U128)
    (state : NativeFieldVector.State) (after : NativeTranscript.Transcript)
    (sameRequest : start.buffered.phase = NativePrimeRequest.phase p before kind label count) :
    let small := (UScalar.le_equiv _ _).mp fits
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    sampleCoefficients sampler (nativeFieldCallback finalize digest sampler.bytes.val small) count.val start =
      .ok (values, final) →
    (OracleProgram.run (NativePrimeRequest.request p fuel before kind label count) world).run.1 =
      .finished state after →
    values.map UScalar.val = state.values ∧ final.buffered.phase = state.phase ∧
      (values.map (UScalar.cast .U64)).map (fun word => word.bv.toFin) =
        state.values.map NativePrimeRequest.goldWord := by
  intro small world success finished
  obtain ⟨fuels, length, accepted⟩ :=
    native_field_coefficients_completed sampler fits p pEq mask width count.val start final values success
  let initial := NativeFieldVector.initial (NativePrimeRequest.phase p before kind label count) count.val
  have acceptedAt : completedCoefficients p world fuels initial.phase =
      some (values.map UScalar.val, final.buffered.phase) := by
    change completedCoefficients p world fuels (NativePrimeRequest.phase p before kind label count) = _
    rwa [← sameRequest]
  obtain ⟨budget, completed⟩ := completed_coefficients_execute p world fuels initial _ _
    length.symm acceptedAt
  have modeled := congrArg NativeFieldVector.stateOf finished
  simp only [NativePrimeRequest.request_eq_collector, NativeFieldVector.run_request, NativeFieldVector.driveExecute,
    NativeFieldVector.finish_state] at modeled
  change (NativeFieldVector.execute p fuel initial world).1 = state at modeled
  have valid := NativeFieldVector.request_status p fuel (NativePrimeRequest.prepare before kind) label count.val world
  rw [← NativePrimeRequest.request_eq_collector p fuel before kind label count, finished] at valid
  have remaining : (NativeFieldVector.execute p fuel initial world).1.remaining = 0 :=
    (congrArg NativeFieldVector.State.remaining modeled).trans valid
  have same := (NativeFieldVector.execute_finished_unique p budget fuel initial world completed.1 remaining).trans modeled
  rw [same] at completed
  have valuesAt : values.map UScalar.val = state.values := by
    simpa only [initial, NativeFieldVector.initial, List.nil_append] using completed.2.1.symm
  refine ⟨valuesAt, completed.2.2.symm, ?_⟩
  rw [← valuesAt, List.map_map, List.map_map]
  apply List.map_congr_left
  intro value _
  exact Fin.ext (UScalar.cast_val_eq .U64 value)

/-- Apply the modeled Goldilocks linear-query proof to a completed
vector using the native reader callback. -/
theorem native_linear_query_callback_finished {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (pEq : sampler.p.val = NativeFields.goldilocksModulus)
    (mask : sampler.mask.val = CanonicalByteSampler.nativeMask NativeFields.goldilocksModulus)
    (width : sampler.bytes.val = CanonicalByteSampler.byteCount NativeFields.goldilocksModulus)
    (parent : NativeTranscript.Transcript) (columns : NativeUsizeMessage.Usize)
    (start final : NativeFieldPhase finalize digest) (values : List U128)
    (phaseEq : start.buffered.phase = NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector
      (NativeGoldLinearSampling.request columns parent).label columns)
    (receiptFits : final.buffered.phase.consumed.length < 2 ^ 128) :
    let small := (UScalar.le_equiv _ _).mp fits
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    sampleCoefficients sampler (nativeFieldCallback finalize digest sampler.bytes.val small) columns.val start =
      .ok (values, final) →
    ∃ fuel state after,
      (OracleProgram.run (NativeGoldNttRelationSampling.sample fuel
        (NativeGoldLinearSampling.request columns parent)) world).run.1 = .finished state after ∧
      state.phase = final.buffered.phase ∧ state.values = values.map UScalar.val ∧
      state.values.length = columns.val := by
  intro small world success
  have projected := native_field_coefficients_projection sampler fits columns.val start final values success
  rw [phaseEq] at projected
  apply linear_query_callback_finished sampler world pEq mask width fits parent columns
    final.buffered.phase values receiptFits
  have callbackEq (n : Nat) (eq : sampler.bytes.val = n) :
      phaseCallback world n (eq ▸ small) = phaseCallback world sampler.bytes.val small := by
    cases eq
    rfl
  rw [callbackEq _ width]
  exact projected

/-- The bytes read through the serialized state produce the same
length-prefixed receipt and digest observation as the sampled phase. -/
theorem native_field_sample_memory_receipt {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (start final : NativeFieldPhase finalize digest) (value : U128)
    (padding : Input) (paddingSize : padding.length = 7)
    (cacheSize : start.reader.stored.length = 136) (cursorValid : start.reader.cursor < 136)
    (receiptFits : final.buffered.phase.consumed.length < 2 ^ 128) :
    let small := (UScalar.le_equiv _ _).mp fits
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    let serialize := fun state : NativeFieldPhase finalize digest =>
      shake256NativeLayout state.reader (shake256NativeCapacityBytes state.reader) padding
    CanonicalSampler.sample (nativeFieldCallback finalize digest sampler.bytes.val small) sampler start =
      .ok (value, final) →
    ∃ attempts bytes,
      shake256NativeMemoryReads (List.replicate attempts sampler.bytes.val) (serialize start) =
        some (bytes, serialize final) ∧
      CanonicalTranscriptSampler.rustFieldReceipt world start.buffered.phase.consumed [bytes] =
        NativeTranscript.receipt world final.buffered.phase.consumed := by
  intro small world serialize success
  obtain ⟨chunks, trace⟩ := native_field_sample_reads sampler fits start final value success
  obtain ⟨bytes, read, _, consumed, _, _⟩ := native_field_memory_trace sampler fits start final chunks value
    padding paddingSize trace cacheSize cursorValid
  refine ⟨chunks.length, bytes, read, ?_⟩
  have bound : start.buffered.phase.consumed.length + [bytes].flatten.length < 2 ^ 128 := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ← List.length_append, ← consumed]
    exact receiptFits
  rw [CanonicalTranscriptSampler.rustFieldReceipt_eq world _ _ bound]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ← consumed]

/-- All attempts across a completed coefficient vector contribute to the
same serialized reader trace and the same field receipt. -/
theorem native_field_coefficients_memory_receipt {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (count : Nat) (start final : NativeFieldPhase finalize digest) (values : List U128)
    (padding : Input) (paddingSize : padding.length = 7)
    (cacheSize : start.reader.stored.length = 136) (cursorValid : start.reader.cursor < 136)
    (receiptFits : final.buffered.phase.consumed.length < 2 ^ 128) :
    let small := (UScalar.le_equiv _ _).mp fits
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    let serialize := fun state : NativeFieldPhase finalize digest =>
      shake256NativeLayout state.reader (shake256NativeCapacityBytes state.reader) padding
    sampleCoefficients sampler (nativeFieldCallback finalize digest sampler.bytes.val small) count start =
      .ok (values, final) →
    ∃ attempts bytes,
      shake256NativeMemoryReads (List.replicate attempts sampler.bytes.val) (serialize start) =
        some (bytes, serialize final) ∧
      CanonicalTranscriptSampler.rustFieldReceipt world start.buffered.phase.consumed [bytes] =
        NativeTranscript.receipt world final.buffered.phase.consumed := by
  intro small world serialize success
  let callback := nativeFieldCallback finalize digest sampler.bytes.val small
  have replay (n : Nat) (current ending : NativeFieldPhase finalize digest) (outputs : List U128)
      (completed : sampleCoefficients sampler callback n current = .ok (outputs, ending))
      (size : current.reader.stored.length = 136) (valid : current.reader.cursor < 136) :
      ∃ attempts bytes,
        shake256NativeMemoryReads (List.replicate attempts sampler.bytes.val) (serialize current) =
          some (bytes, serialize ending) ∧
        ending.buffered.phase.consumed = current.buffered.phase.consumed ++ bytes := by
    induction n generalizing current ending outputs with
    | zero =>
      obtain ⟨_, endingEq⟩ := Prod.mk.inj (Result.ok.inj completed)
      subst ending
      exact ⟨0, [], rfl, (List.append_nil _).symm⟩
    | succ n ih =>
      cases first : CanonicalSampler.sample callback sampler current with
      | fail error => simp [sampleCoefficients, first] at completed
      | div => simp [sampleCoefficients, first] at completed
      | ok pair =>
        obtain ⟨head, next⟩ := pair
        cases tail : sampleCoefficients sampler callback n next with
        | fail error => simp [sampleCoefficients, first, tail] at completed
        | div => simp [sampleCoefficients, first, tail] at completed
        | ok pair =>
          obtain ⟨rest, last⟩ := pair
          have equal : (head :: rest, last) = (outputs, ending) := Result.ok.inj (by
            simpa only [sampleCoefficients, first, tail, bind_tc_ok] using completed)
          obtain ⟨_, endingEq⟩ := Prod.mk.inj equal
          subst ending
          obtain ⟨chunks, trace⟩ := native_field_sample_reads sampler fits current next head first
          obtain ⟨bytes, reads, _, consumed, nextSize, nextValid⟩ :=
            native_field_memory_trace sampler fits current next chunks head padding paddingSize trace size valid
          obtain ⟨attempts, more, later, allConsumed⟩ := ih next last rest tail nextSize nextValid
          refine ⟨chunks.length + attempts, bytes ++ more, ?_, ?_⟩
          · rw [List.replicate_add]
            exact shake256_native_memory_reads_append _ _ _ _ _ _ _ reads later
          · rw [allConsumed, consumed, List.append_assoc]
  obtain ⟨attempts, bytes, reads, consumed⟩ := replay count start final values success cacheSize cursorValid
  refine ⟨attempts, bytes, reads, ?_⟩
  have bound : start.buffered.phase.consumed.length + [bytes].flatten.length < 2 ^ 128 := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ← List.length_append, ← consumed]
    exact receiptFits
  rw [CanonicalTranscriptSampler.rustFieldReceipt_eq world _ _ bound]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ← consumed]

/-- A successful native-model vector yields both the canonical sequence of
accepted values and the receipt covering its entire serialized read trace. -/
theorem native_field_coefficients_correspondence {finalize : Input → (Fin 25 → U64)}
    {digest : Input → Fin 64 → InputIndexedOracle.Byte}
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (p : Nat) (pEq : sampler.p.val = p) (mask : sampler.mask.val = CanonicalByteSampler.nativeMask p)
    (width : sampler.bytes.val = CanonicalByteSampler.byteCount p)
    (count : Nat) (start final : NativeFieldPhase finalize digest) (values : List U128)
    (padding : Input) (paddingSize : padding.length = 7)
    (cacheSize : start.reader.stored.length = 136) (cursorValid : start.reader.cursor < 136)
    (receiptFits : final.buffered.phase.consumed.length < 2 ^ 128) :
    let small := (UScalar.le_equiv _ _).mp fits
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    let serialize := fun state : NativeFieldPhase finalize digest =>
      shake256NativeLayout state.reader (shake256NativeCapacityBytes state.reader) padding
    sampleCoefficients sampler (nativeFieldCallback finalize digest sampler.bytes.val small) count start =
      .ok (values, final) →
    ∃ (fuels : List Nat) (attempts : Nat) (bytes : Input),
      fuels.length = count ∧
      completedCoefficients p world fuels start.buffered.phase =
        some (values.map UScalar.val, final.buffered.phase) ∧
      shake256NativeMemoryReads (List.replicate attempts sampler.bytes.val) (serialize start) =
        some (bytes, serialize final) ∧
      CanonicalTranscriptSampler.rustFieldReceipt world start.buffered.phase.consumed [bytes] =
        NativeTranscript.receipt world final.buffered.phase.consumed := by
  intro small world serialize success
  obtain ⟨fuels, length, coefficients⟩ :=
    native_field_coefficients_completed sampler fits p pEq mask width count start final values success
  obtain ⟨attempts, bytes, reads, receipt⟩ :=
    native_field_coefficients_memory_receipt sampler fits count start final values padding paddingSize
      cacheSize cursorValid receiptFits success
  exact ⟨fuels, attempts, bytes, length, coefficients, reads, receipt⟩

private def shake256OracleEncode (input : Input) : List U8 :=
  input.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte))

private def shake256OracleFinalize (input : Input) : Fin 25 → U64 :=
  shake256ReferenceFinalize (shake256OracleEncode input)

/-- The byte-valued SHAKE256 reference function for a concrete oracle
world. The SHA-512 coordinate is independent of this projection. -/
def shake256ReferenceSqueeze (input : Input) (position : Nat) : InputIndexedOracle.Byte :=
  InputIndexedOracle.shake
    (shake256CoreWorld shake256OracleFinalize shake256KeccakReference shake256RustRateByte
      (fun _ _ => 0)) input position

/-- The modeled native reader finalizes successfully and returns every
requested prefix of the deterministic SHAKE256 byte function. -/
theorem shake256_native_finalize_prefix_refines (input : Input) :
    ∃ reader, shake256NativeFinalize (shake256OracleEncode input) = .ok reader ∧
      ∀ count, (shake256NativeRead reader count).1 =
        List.ofFn (fun index : Fin count => shake256ReferenceSqueeze input index.val) := by
  have finalized := shake256_native_finalize_projection (shake256OracleEncode input)
  rw [shake256_finalize_input_exact] at finalized
  cases status : shake256NativeFinalize (shake256OracleEncode input) with
  | fail error => rw [status] at finalized; cases finalized
  | div => rw [status] at finalized; cases finalized
  | ok reader =>
    refine ⟨reader, rfl, ?_⟩
    intro count
    rw [status] at finalized
    have project : reader.project = ([], shake256OracleFinalize input) :=
      Result.ok.inj finalized
    have modeled := congrArg Prod.fst (shake256_native_read_projection reader count)
    change (shake256NativeRead reader count).1 = (shake256ReadBuffered reader.project count).1 at modeled
    rw [modeled, project]
    have outputEq := (shake256_finalize_then_read input (fun _ _ => 0) count).2.1
    change (shake256ReadBuffered ([], shake256OracleFinalize input) count).1 = _
    have bytes :
        InputIndexedOracle.bytes
          (shake256CoreWorld shake256OracleFinalize shake256KeccakPermute shake256RustRateByte (fun _ _ => 0))
          input 0 count = List.ofFn (fun index : Fin count => shake256ReferenceSqueeze input index.val) := by
      rw [shake256_keccak_world_eq]
      unfold InputIndexedOracle.bytes
      apply congrArg List.ofFn
      funext index
      unfold InputIndexedOracle.block shake256ReferenceSqueeze
      rw [Nat.zero_add]
    simpa only [shake256ReadBuffered, shake256ReadBufferedWith, List.length_nil, Nat.sub_zero,
      List.nil_append, shake256OracleFinalize, shake256OracleEncode]
      using outputEq.trans bytes

end HasteBootsSamplerDiagnostic
