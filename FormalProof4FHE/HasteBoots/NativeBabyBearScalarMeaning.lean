module

public import FormalProof4FHE.HasteBoots.NativeBabyBearScalarBatch
public import FormalProof4FHE.HasteBoots.NativeInterpolationPolynomial
public import FormalProof4FHE.HasteBoots.NativeFieldObservationScope
public import FormalProof4FHE.HasteBoots.NativeIndexInputView
public import FormalProof4FHE.HasteBoots.NativeTranscriptExtension
public import FormalProof4FHE.HasteBoots.NativeTranscriptFraming
public import FormalProof4FHE.HasteBoots.NativeProgramComposition
import all Init.Data.String.Defs
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearScalarMeaning

open NativeFields (BabyBear babyBearModulus)
open NativeExtensionFields (BabyBear6 babyBearBasis)
open NativeFieldWire (babyExtensionValue)
open NativeBabyBearScalarBatch (Message Proof Terminal recurrence checkRound update roundMessages roundBytes roundStep)
open NativeScalarBatchWire (roundLabel challengeLabel)
open NativeUsizeMessage (Usize)
open OracleProgram (run)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)

noncomputable section

local instance : CharP BabyBear6 babyBearModulus :=
  charP_of_injective_algebraMap (algebraMap BabyBear BabyBear6).injective babyBearModulus

theorem nodes_nonzero (degree : ℕ) (small : degree < babyBearModulus) :
    ∀ j, 0 < j → j ≤ degree → (j : BabyBear6) ≠ 0 := by
  intro j positive bound zero
  exact (Nat.not_dvd_of_pos_of_lt positive (bound.trans_lt small))
    ((CharP.cast_eq_zero_iff BabyBear6 babyBearModulus j).mp zero)

def polynomial (degree : ℕ) (message : Message) (width : message.val.length = degree + 1) : Polynomial BabyBear6 :=
  NativeInterpolationPolynomial.polynomial degree (message.val.map babyExtensionValue)
    (by simpa only [List.length_map] using width)

theorem polynomial_degree (degree : ℕ) (message : Message) (width : message.val.length = degree + 1)
    (small : degree < babyBearModulus) :
    (polynomial degree message width).natDegree ≤ degree :=
  NativeInterpolationPolynomial.polynomial_degree degree _ _ (nodes_nonzero degree small)

theorem polynomial_node (degree : ℕ) (message : Message) (width : message.val.length = degree + 1)
    (small : degree < babyBearModulus) (node : Fin (degree + 1)) :
    (polynomial degree message width).eval (node.val : BabyBear6) =
      babyExtensionValue (message.val[node.val]'(by rw [width]; exact node.isLt)) := by
  simpa only [polynomial, List.getElem_map] using
    NativeInterpolationPolynomial.polynomial_node degree (message.val.map babyExtensionValue)
      (by simpa only [List.length_map] using width) (nodes_nonzero degree small) node

theorem interpolate_value (degree : ℕ) (message : Message) (width : message.val.length = degree + 1)
    (small : degree < babyBearModulus) (challenge : BabyBear6) :
    NativeInterpolationCore.interpolate (NativeInterpolationField.arithmetic BabyBear6)
      (message.val.map babyExtensionValue) challenge = some ((polynomial degree message width).eval challenge) :=
  NativeInterpolationPolynomial.interpolate_value degree _ _ (nodes_nonzero degree small) challenge

/-- The literal first-two-entry check is the polynomial sumcheck recurrence
for the very message that the verifier absorbed. -/
theorem recurrence_polynomial (degree : ℕ) (message : Message) (width : message.val.length = degree + 1)
    (positive : 0 < degree) (small : degree < babyBearModulus) (expected : BabyBear6) :
    recurrence message expected = true ↔
      (polynomial degree message width).eval 0 + (polynomial degree message width).eval 1 = expected := by
  rcases message with ⟨values, fits⟩
  cases values with
  | nil => simp at width
  | cons first rest =>
    cases rest with
    | nil => simp only [List.length_cons, List.length_nil] at width; omega
    | cons second tail =>
      have atZero := polynomial_node degree ⟨first :: second :: tail, fits⟩ width small ⟨0, by omega⟩
      have atOne := polynomial_node degree ⟨first :: second :: tail, fits⟩ width small ⟨1, by omega⟩
      simp only [Nat.cast_zero, List.getElem_cons_zero] at atZero
      simp only [Nat.cast_one, List.getElem_cons_succ, List.getElem_cons_zero] at atOne
      rw [atZero, atOne]
      simp only [recurrence, decide_eq_true_eq]

/-- Retain the actual packet and completed collector used by an accepted round. -/
theorem roundStep_origin (proof : Proof) (fieldFuel round : ℕ) (prior next : Terminal) (world : World)
    (accepted : (run (roundStep proof fieldFuel round prior) world).run.1 = some next) :
    ∃ (index : Usize) (messages : NativePrefixCodec.Vector Message) (state : NativeFieldVector.State),
      index.val = round ∧ roundMessages index proof = some messages ∧ checkRound messages prior.expected = true ∧
      let bound := NativeTranscript.appendBytes prior.transcript roundLabel (roundBytes index messages)
      let pending := (TypedFieldRequest.beginExecute babyBearModulus 6 31 bound challengeLabel).1
      (NativeFieldVector.driveExecute babyBearModulus fieldFuel pending world).1 = .finished state next.transcript ∧
      let challenge := TypedFieldRequest.scalarValue babyBearBasis state.values
      next.point = prior.point ++ [challenge] ∧ update messages challenge = some next.expected := by
  unfold roundStep at accepted
  split at accepted
  · rename_i fits
    split at accepted
    · contradiction
    next messages selected =>
      split at accepted
      · rename_i checked
        simp only [OracleProgram.run_bind, ObservationReplay.run_bind, TypedFieldRequest.run_beginScalar,
          NativeFieldVector.run_drive] at accepted
        split at accepted
        · contradiction
        next state transcript completed =>
          obtain ⟨expected, updated, same⟩ := Option.map_eq_some_iff.mp accepted
          subst next
          exact ⟨⟨round, fits⟩, messages, state, rfl, selected, checked, completed, rfl, updated⟩
      · contradiction
  · contradiction

/-- A checked round starts the typed scalar stream and then reads its first
candidate at offset zero. No oracle response is read by the packet checks. -/
theorem roundStep_read_prefix (proof : Proof) (fieldFuel round : ℕ) (prior : Terminal)
    (world : World) (index : Usize) (messages : NativePrefixCodec.Vector Message)
    (atRound : index.val = round) (packet : roundMessages index proof = some messages)
    (checked : checkRound messages prior.expected = true) (positive : 0 < fieldFuel) :
    let bound := NativeTranscript.appendBytes prior.transcript roundLabel (roundBytes index messages)
    let phase := TypedFieldRequest.scalarPhase babyBearModulus 6 31 bound challengeLabel
    ∃ rest, (run (roundStep proof fieldFuel round prior) world).run.2 =
      .start phase.pending.input ::
        .output phase.pending.input 0
          (InputIndexedOracle.bytes world phase.pending.input 0 (CanonicalByteSampler.byteCount babyBearModulus)) ::
        rest := by
  have fits : round < 2 ^ 64 := atRound ▸ index.isLt
  have same : (⟨round, fits⟩ : Usize) = index := Fin.ext atRound.symm
  unfold roundStep
  simp only [dite_eq_left fits, same, packet, ite_eq_left checked, OracleProgram.run_bind,
    ObservationReplay.run_bind, TypedFieldRequest.run_beginScalar, NativeFieldVector.run_drive]
  let bound := NativeTranscript.appendBytes prior.transcript roundLabel (roundBytes index messages)
  let phase := TypedFieldRequest.scalarPhase babyBearModulus 6 31 bound challengeLabel
  let pending := (TypedFieldRequest.beginExecute babyBearModulus 6 31 bound challengeLabel).1
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  have first := TypedFieldRequest.drive_read_head babyBearModulus world pending (show (6 : ℕ) ≠ 0 by decide)
  have retained : ∃ tail, (NativeFieldVector.driveExecute babyBearModulus (extra + 1) pending world).2 =
      .output phase.pending.input 0
        (InputIndexedOracle.bytes world phase.pending.input 0 (CanonicalByteSampler.byteCount babyBearModulus)) ::
        tail := by
    rw [Nat.add_comm extra 1, NativeFieldVector.drive_add]
    dsimp only
    cases log : (NativeFieldVector.driveExecute babyBearModulus 1 pending world).2 with
    | nil => rw [log] at first; contradiction
    | cons head tail =>
      rw [log] at first
      cases Option.some.inj first
      exact ⟨_, rfl⟩
  obtain ⟨tail, read⟩ := retained
  rw [read]
  exact ⟨_, rfl⟩

theorem roundStep_checked_read (proof : Proof) (fieldFuel round : ℕ) (prior next : Terminal)
    (world : World) (index : Usize) (messages : NativePrefixCodec.Vector Message)
    (atRound : index.val = round) (packet : roundMessages index proof = some messages)
    (accepted : (run (roundStep proof fieldFuel round prior) world).run.1 = some next) :
    let bound := NativeTranscript.appendBytes prior.transcript roundLabel (roundBytes index messages)
    let phase := TypedFieldRequest.scalarPhase babyBearModulus 6 31 bound challengeLabel
    ∃ rest, (run (roundStep proof fieldFuel round prior) world).run.2 =
      .start phase.pending.input ::
        .output phase.pending.input 0
          (InputIndexedOracle.bytes world phase.pending.input 0 (CanonicalByteSampler.byteCount babyBearModulus)) ::
        rest := by
  obtain ⟨actual, received, state, numbered, selected, checked, completed, _, _⟩ :=
    roundStep_origin proof fieldFuel round prior next world accepted
  have same : actual = index := Fin.ext (numbered.trans atRound.symm)
  subst actual
  have samePacket := Option.some.inj (selected.symm.trans packet)
  subst received
  have positive : 0 < fieldFuel := by
    by_contra! empty
    have zero : fieldFuel = 0 := Nat.eq_zero_of_le_zero empty
    subst fieldFuel
    contradiction
  exact roundStep_read_prefix proof fieldFuel round prior world index messages atRound packet checked positive

/-- Width evidence aligns each original round message with the degree in
the statement for that equation. -/
def Widths (degrees : List ℕ) (messages : List Message) : Prop :=
  List.Forall₂ (fun degree message => 0 < degree ∧ degree < babyBearModulus ∧
    message.val.length = degree + 1) degrees messages

inductive RoundMeaning (challenge : BabyBear6) :
    List ℕ → List Message → List BabyBear6 → List BabyBear6 → Prop
  | nil : RoundMeaning challenge [] [] [] []
  | cons {degree degrees message messages prior priors next later}
      (width : message.val.length = degree + 1)
      (bounded : (polynomial degree message width).natDegree ≤ degree)
      (sum : (polynomial degree message width).eval 0 + (polynomial degree message width).eval 1 = prior)
      (evaluated : (polynomial degree message width).eval challenge = next)
      (tail : RoundMeaning challenge degrees messages priors later) :
      RoundMeaning challenge (degree :: degrees) (message :: messages) (prior :: priors) (next :: later)

theorem checked_updates_meaning (degrees : List ℕ) (messages : List Message) (prior next : List BabyBear6)
    (challenge : BabyBear6) (widths : Widths degrees messages)
    (count : messages.length = prior.length)
    (checked : (messages.zip prior).all (fun pair => recurrence pair.1 pair.2) = true)
    (received : messages.mapM (fun message => NativeInterpolationCore.interpolate
      (NativeInterpolationField.arithmetic BabyBear6) (message.val.map babyExtensionValue) challenge) = some next) :
    RoundMeaning challenge degrees messages prior next := by
  induction widths generalizing prior next with
  | nil =>
    have empty : prior = [] := List.length_eq_zero_iff.mp count.symm
    subst prior
    change some [] = some next at received
    cases Option.some.inj received
    exact .nil
  | @cons degree message degrees messages fit tail ih =>
    obtain ⟨positive, small, width⟩ := fit
    cases prior with
    | nil => simp at count
    | cons claim prior =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at checked
      have sum := (recurrence_polynomial degree message width positive small claim).mp checked.1
      have degreeBound := polynomial_degree degree message width small
      simp only [List.mapM_cons, interpolate_value degree message width small challenge,
        Option.bind_eq_bind, Option.bind_some] at received
      obtain ⟨rest, found, same⟩ := Option.bind_eq_some_iff.mp received
      cases Option.some.inj same
      exact .cons width degreeBound sum rfl
        (ih prior rest (Nat.succ.inj count) checked.2 found)

theorem roundStep_meaning (proof : Proof) (fieldFuel round : ℕ) (prior next : Terminal) (world : World)
    (degrees : List ℕ)
    (widths : ∀ index messages, index.val = round → roundMessages index proof = some messages →
      Widths degrees messages.val)
    (accepted : (run (roundStep proof fieldFuel round prior) world).run.1 = some next) :
    ∃ (index : Usize) (messages : NativePrefixCodec.Vector Message) (state : NativeFieldVector.State),
      index.val = round ∧ roundMessages index proof = some messages ∧
      let bound := NativeTranscript.appendBytes prior.transcript roundLabel (roundBytes index messages)
      let pending := (TypedFieldRequest.beginExecute babyBearModulus 6 31 bound challengeLabel).1
      (NativeFieldVector.driveExecute babyBearModulus fieldFuel pending world).1 = .finished state next.transcript ∧
      let challenge := TypedFieldRequest.scalarValue babyBearBasis state.values
      next.point = prior.point ++ [challenge] ∧
        RoundMeaning challenge degrees messages.val prior.expected next.expected := by
  obtain ⟨index, messages, state, atRound, packet, checked, sampled, point, evaluated⟩ :=
    roundStep_origin proof fieldFuel round prior next world accepted
  simp only [checkRound, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact ⟨index, messages, state, atRound, packet, sampled, point,
    checked_updates_meaning degrees messages.val prior.expected next.expected _ (widths index messages atRound packet)
      checked.1 checked.2 evaluated⟩

open NativeBabyBearScalarBatch (Statement Certificate preflight)
open NativeScalarBatchWire (Info)

def CertificateFits (info : Info) (certificate : Certificate) : Prop :=
  0 < info.maxMultiplicands.val ∧ info.maxMultiplicands.val < babyBearModulus ∧
    ∀ message ∈ certificate.val, message.val.length = info.maxMultiplicands.val + 1

theorem preflight_certificates (statement : Statement) (proof : Proof)
    (accepted : preflight statement proof = true) :
    List.Forall₂ CertificateFits statement.infos.val proof.val := by
  unfold preflight at accepted
  split at accepted
  · contradiction
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
    apply List.forall₂_iff_zip.mpr
    refine ⟨accepted.1.2.1, ?_⟩
    intro info certificate member
    have verified := List.all_eq_true.mp accepted.2 (info, certificate) member
    simp only [Bool.and_eq_true, decide_eq_true_eq] at verified
    exact ⟨verified.1.2.2.1, verified.1.2.2.2,
      fun message present => of_decide_eq_true (List.all_eq_true.mp verified.2 message present)⟩

private theorem collected_widths (index : ℕ) (infos : List Info) (certificates : List Certificate)
    (messages : List Message) (fits : List.Forall₂ CertificateFits infos certificates)
    (found : certificates.mapM (fun certificate => certificate.val[index]?) = some messages) :
    Widths (infos.map fun info => info.maxMultiplicands.val) messages := by
  induction fits generalizing messages with
  | nil =>
    change some [] = some messages at found
    cases Option.some.inj found
    exact .nil
  | @cons info certificate infos certificates checked rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind] at found
    obtain ⟨message, selected, tail⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨others, later, result⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj result
    exact .cons ⟨checked.1, checked.2.1, checked.2.2 message (List.mem_of_getElem? selected)⟩ (ih _ later)

/-- The actual round extractor retains all statement degrees in order
after native preflight, with the validated BabyBear node bound. -/
theorem roundMessages_widths (statement : Statement) (proof : Proof) (index : Usize)
    (messages : NativePrefixCodec.Vector Message)
    (accepted : preflight statement proof = true) (packet : roundMessages index proof = some messages) :
    Widths (statement.infos.val.map fun info => info.maxMultiplicands.val) messages.val := by
  obtain ⟨rows, selected, packed⟩ := Option.bind_eq_some_iff.mp packet
  split at packed
  · cases Option.some.inj packed
    exact collected_widths index.val statement.infos.val proof.val rows (preflight_certificates statement proof accepted) selected
  · contradiction

theorem checkedRoundStep_meaning (statement : Statement) (proof : Proof) (fieldFuel round : ℕ)
    (prior next : Terminal) (world : World) (prechecked : preflight statement proof = true)
    (accepted : (run (roundStep proof fieldFuel round prior) world).run.1 = some next) :
    ∃ (index : Usize) (messages : NativePrefixCodec.Vector Message) (state : NativeFieldVector.State),
      index.val = round ∧ roundMessages index proof = some messages ∧
      let bound := NativeTranscript.appendBytes prior.transcript roundLabel (roundBytes index messages)
      let pending := (TypedFieldRequest.beginExecute babyBearModulus 6 31 bound challengeLabel).1
      (NativeFieldVector.driveExecute babyBearModulus fieldFuel pending world).1 = .finished state next.transcript ∧
      let challenge := TypedFieldRequest.scalarValue babyBearBasis state.values
      next.point = prior.point ++ [challenge] ∧
        RoundMeaning challenge (statement.infos.val.map fun info => info.maxMultiplicands.val)
          messages.val prior.expected next.expected :=
  roundStep_meaning proof fieldFuel round prior next world _
    (fun index messages _ packet => roundMessages_widths statement proof index messages prechecked packet) accepted

open NativeBabyBearScalarBatch (verify verifyRounds)

inductive Trace (statement : Statement) (proof : Proof) (fieldFuel : ℕ) (world : World) :
    ℕ → Terminal → ℕ → Terminal → Prop
  | nil (round : ℕ) (prior : Terminal) : Trace statement proof fieldFuel world round prior 0 prior
  | cons {round count : ℕ} {prior current terminal : Terminal} {index : Usize}
      {messages : NativePrefixCodec.Vector Message} {state : NativeFieldVector.State}
      (executed : (run (roundStep proof fieldFuel round prior) world).run.1 = some current)
      (atRound : index.val = round)
      (packet : roundMessages index proof = some messages)
      (sampled :
        let bound := NativeTranscript.appendBytes prior.transcript roundLabel (roundBytes index messages)
        let pending := (TypedFieldRequest.beginExecute babyBearModulus 6 31 bound challengeLabel).1
        (NativeFieldVector.driveExecute babyBearModulus fieldFuel pending world).1 =
          .finished state current.transcript)
      (point : current.point = prior.point ++ [TypedFieldRequest.scalarValue babyBearBasis state.values])
      (meaning : RoundMeaning (TypedFieldRequest.scalarValue babyBearBasis state.values)
        (statement.infos.val.map fun info => info.maxMultiplicands.val)
        messages.val prior.expected current.expected)
      (tail : Trace statement proof fieldFuel world (round + 1) current count terminal) :
      Trace statement proof fieldFuel world round prior (count + 1) terminal

theorem verifyRounds_trace (statement : Statement) (proof : Proof) (fieldFuel count round : ℕ)
    (prior terminal : Terminal) (world : World) (prechecked : preflight statement proof = true)
    (accepted : (run (verifyRounds proof fieldFuel count round prior) world).run.1 = some terminal) :
    Trace statement proof fieldFuel world round prior count terminal := by
  induction count generalizing round prior with
  | zero =>
    change some prior = some terminal at accepted
    cases Option.some.inj accepted
    exact .nil _ _
  | succ count ih =>
    simp only [verifyRounds, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases executed : (run (roundStep proof fieldFuel round prior) world).run.1 with
    | none =>
      rw [executed] at accepted
      contradiction
    | some current =>
      rw [executed] at accepted
      obtain ⟨index, messages, state, atRound, packet, sampled, point, meaning⟩ :=
        checkedRoundStep_meaning statement proof fieldFuel round prior current world prechecked executed
      exact .cons executed atRound packet sampled point meaning (ih (round + 1) current accepted)

/-- Running more rounds retains all observations from the shorter loop. -/
theorem verifyRounds_prefix_log (proof : Proof) (fuel skipped count start : ℕ)
    (initial : Terminal) (world : World) (within : skipped ≤ count) :
    (run (verifyRounds proof fuel skipped start initial) world).run.2.Sublist
      (run (verifyRounds proof fuel count start initial) world).run.2 := by
  induction skipped generalizing count start initial with
  | zero =>
    change [].Sublist _
    exact List.nil_sublist _
  | succ skipped ih =>
    cases count with
    | zero => omega
    | succ count =>
      simp only [verifyRounds, OracleProgram.run_bind, ObservationReplay.run_bind]
      cases (run (roundStep proof fuel start initial) world).run.1 with
      | none => exact List.Sublist.refl _
      | some current =>
        exact (List.Sublist.refl _).append (ih count (start + 1) current (by omega))

/-- A round reached by a successful prefix contributes its observations to
every longer execution of the same round loop. -/
theorem verifyRounds_round_log (proof : Proof) (fuel skipped count start : ℕ)
    (initial before : Terminal) (world : World) (within : skipped < count)
    (prefixAccepted : (run (verifyRounds proof fuel skipped start initial) world).run.1 = some before) :
    (run (roundStep proof fuel (start + skipped) before) world).run.2.Sublist
      (run (verifyRounds proof fuel count start initial) world).run.2 := by
  induction skipped generalizing count start initial with
  | zero =>
    change some initial = some before at prefixAccepted
    cases Option.some.inj prefixAccepted
    cases count with
    | zero => omega
    | succ count =>
      simp only [Nat.add_zero, verifyRounds, OracleProgram.run_bind, ObservationReplay.run_bind]
      exact List.sublist_append_left _ _
  | succ skipped ih =>
    cases count with
    | zero => omega
    | succ count =>
      simp only [verifyRounds, OracleProgram.run_bind, ObservationReplay.run_bind] at prefixAccepted ⊢
      cases step : (run (roundStep proof fuel start initial) world).run.1 with
      | none => rw [step] at prefixAccepted; contradiction
      | some current =>
        rw [step] at prefixAccepted
        have log := ih count (start + 1) current (by omega) prefixAccepted
        rw [show start + skipped.succ = start + 1 + skipped by omega]
        exact log.trans (List.sublist_append_right _ _)

theorem verify_round_log (statement : Statement) (proof : Proof) (fuel skipped : ℕ)
    (parent : Transcript) (before terminal : Terminal) (world : World)
    (accepted : (run (verify statement proof fuel parent) world).run.1 = some terminal)
    (within : ∀ first, statement.infos.val.head? = some first → skipped < first.numVariables.val)
    (prefixAccepted : (run (verifyRounds proof fuel skipped 0
      ⟨[], statement.claims.val.map babyExtensionValue,
        NativeTranscript.appendBytes parent NativeScalarBatchWire.statementLabel
          (NativeBabyBearScalarBatch.statementBytes statement)⟩) world).run.1 = some before) :
    (run (roundStep proof fuel skipped before) world).run.2.Sublist
      (run (verify statement proof fuel parent) world).run.2 := by
  unfold verify at accepted ⊢
  by_cases prechecked : preflight statement proof = true
  · rw [ite_eq_left prechecked] at accepted ⊢
    cases head : statement.infos.val.head? with
    | none => rw [head] at accepted; contradiction
    | some first =>
      simpa only [Nat.zero_add] using
        verifyRounds_round_log proof fuel skipped first.numVariables.val 0 _ before world
          (within first head) prefixAccepted
  · rw [ite_eq_right prechecked] at accepted
    contradiction

theorem verify_trace (statement : Statement) (proof : Proof) (fieldFuel : ℕ)
    (parent : Transcript) (terminal : Terminal) (world : World)
    (accepted : (run (verify statement proof fieldFuel parent) world).run.1 = some terminal) :
    ∃ first, statement.infos.val.head? = some first ∧
      Trace statement proof fieldFuel world 0
        ⟨[], statement.claims.val.map babyExtensionValue,
          NativeTranscript.appendBytes parent NativeScalarBatchWire.statementLabel
            (NativeBabyBearScalarBatch.statementBytes statement)⟩ first.numVariables.val terminal := by
  unfold verify at accepted
  split at accepted
  · rename_i prechecked
    split at accepted
    · contradiction
    · rename_i first head
      exact ⟨first, head, verifyRounds_trace statement proof fieldFuel _ 0 _ terminal world prechecked accepted⟩
  · contradiction

/-- Honest round polynomials connect the true claims at the two ends of a round
at the same evaluation point and with the same degree bounds as the proof. -/
inductive HonestRound (challenge : BabyBear6) :
    List ℕ → List (Polynomial BabyBear6) → List BabyBear6 → List BabyBear6 → Prop
  | nil : HonestRound challenge [] [] [] []
  | cons {degree degrees polys prior priors next later} (p : Polynomial BabyBear6)
      (bounded : p.natDegree ≤ degree)
      (sum : p.eval 0 + p.eval 1 = prior)
      (evaluated : p.eval challenge = next)
      (tail : HonestRound challenge degrees polys priors later) :
      HonestRound challenge (degree :: degrees) (p :: polys) (prior :: priors) (next :: later)

open scoped Classical

/-- Use the first equation whose running claim disagrees with the honest
recurrence. Every input to this selection is available before the field read. -/
noncomputable def healingRoots :
    List ℕ → List Message → List BabyBear6 → List (Polynomial BabyBear6) → Finset BabyBear6
  | degree :: degrees, message :: messages, claim :: claims, p :: polys =>
    if claim = p.eval 0 + p.eval 1 then healingRoots degrees messages claims polys
    else if width : message.val.length = degree + 1 then
      let difference := polynomial degree message width - p
      if difference ≠ 0 ∧ difference.natDegree ≤ degree then difference.roots.toFinset else ∅
    else ∅
  | _, _, _, _ => ∅

theorem healingRoots_card (degrees : List ℕ) (messages : List Message) (claims : List BabyBear6)
    (polys : List (Polynomial BabyBear6)) :
    (healingRoots degrees messages claims polys).card ≤ degrees.foldr max 0 := by
  induction degrees generalizing messages claims polys with
  | nil => simp [healingRoots]
  | cons degree degrees ih =>
    cases messages with
    | nil => simp [healingRoots]
    | cons message messages =>
      cases claims with
      | nil => simp [healingRoots]
      | cons claim claims =>
        cases polys with
        | nil => simp [healingRoots]
        | cons p polys =>
          simp only [healingRoots, List.foldr_cons]
          split
          · exact (ih messages claims polys).trans (le_max_right _ _)
          · split
            · split
              · rename_i bounded
                exact (Multiset.toFinset_card_le _).trans
                  (((Polynomial.card_roots' _).trans bounded.2).trans (le_max_left _ _))
              · simp
            · simp

theorem RoundMeaning.mem_healingRoots {challenge : BabyBear6} {degrees : List ℕ} {messages : List Message}
    {prior next : List BabyBear6} (meaning : RoundMeaning challenge degrees messages prior next)
    {truthPrior truthNext : List BabyBear6} {polys : List (Polynomial BabyBear6)}
    (honest : HonestRound challenge degrees polys truthPrior truthNext)
    (wrong : prior ≠ truthPrior) (correct : next = truthNext) :
    challenge ∈ healingRoots degrees messages prior polys := by
  induction meaning generalizing truthPrior truthNext polys with
  | nil =>
    cases honest
    exact False.elim (wrong rfl)
  | @cons degree degrees message messages prior priors next later width bounded sum evaluated tail ih =>
    cases honest with
    | cons p honestBound honestSum honestEval honestTail =>
      obtain ⟨headCorrect, tailCorrect⟩ := List.cons.inj correct
      by_cases headEqual : prior = p.eval 0 + p.eval 1
      · simpa only [healingRoots, ite_eq_left headEqual] using
          ih honestTail (fun equal => wrong (congrArg₂ List.cons (headEqual.trans honestSum) equal)) tailCorrect
      · have nonzero : polynomial degree message width - p ≠ 0 := by
          intro zero
          apply headEqual
          rw [← sum, sub_eq_zero.mp zero]
        have degreeBound : (polynomial degree message width - p).natDegree ≤ degree :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le bounded honestBound)
        simp only [healingRoots, ite_eq_right headEqual, dite_eq_left width, ite_eq_left (And.intro nonzero degreeBound),
          Multiset.mem_toFinset, Polynomial.mem_roots nonzero, Polynomial.IsRoot, Polynomial.eval_sub,
          evaluated, honestEval, headCorrect, sub_self]

theorem Trace.healing {statement : Statement} {proof : Proof} {fieldFuel : ℕ} {world : World}
    {round count : ℕ} {prior terminal : Terminal}
    (trace : Trace statement proof fieldFuel world round prior count terminal)
    (dimension : ℕ) (fits : prior.point.length + count ≤ dimension)
    (truth : List BabyBear6 → List BabyBear6)
    (honestPolynomials : List BabyBear6 → List (Polynomial BabyBear6))
    (honest : ∀ point, point.length < dimension → ∀ challenge, HonestRound challenge
      (statement.infos.val.map fun info => info.maxMultiplicands.val)
      (honestPolynomials point) (truth point) (truth (point ++ [challenge])))
    (wrong : prior.expected ≠ truth prior.point)
    (correct : terminal.expected = truth terminal.point) :
    ∃ (r : ℕ) (before after : Terminal) (index : Usize)
      (messages : NativePrefixCodec.Vector Message) (state : NativeFieldVector.State),
      round ≤ r ∧ r < round + count ∧ index.val = r ∧
      roundMessages index proof = some messages ∧
      (run (verifyRounds proof fieldFuel (r - round) round prior) world).run.1 = some before ∧
      (run (roundStep proof fieldFuel r before) world).run.1 = some after ∧
      let bound := NativeTranscript.appendBytes before.transcript roundLabel (roundBytes index messages)
      let pending := (TypedFieldRequest.beginExecute babyBearModulus 6 31 bound challengeLabel).1
      (NativeFieldVector.driveExecute babyBearModulus fieldFuel pending world).1 =
        .finished state after.transcript ∧
      let phase := TypedFieldRequest.scalarPhase babyBearModulus 6 31 bound challengeLabel
      (∃ later, (run (verifyRounds proof fieldFuel count round prior) world).run.2 =
        (run (verifyRounds proof fieldFuel (r - round) round prior) world).run.2 ++
        [.start phase.pending.input,
          .output phase.pending.input 0
            (InputIndexedOracle.bytes world phase.pending.input 0 (CanonicalByteSampler.byteCount babyBearModulus))] ++
          later) ∧
      before.expected ≠ truth before.point ∧ after.expected = truth after.point ∧
      TypedFieldRequest.scalarValue babyBearBasis state.values ∈ healingRoots
        (statement.infos.val.map fun info => info.maxMultiplicands.val)
        messages.val before.expected (honestPolynomials before.point) := by
  induction trace with
  | nil => exact False.elim (wrong correct)
  | @cons round count prior current terminal index messages state executed atRound packet sampled point meaning tail ih =>
    have pending : prior.point.length < dimension := by omega
    have nextFits : current.point.length + count ≤ dimension := by
      rw [point, List.length_append, List.length_singleton]
      omega
    by_cases healed : current.expected = truth current.point
    · have currentCorrect := healed
      rw [point] at currentCorrect
      obtain ⟨rest, firstRead⟩ :=
        roundStep_checked_read proof fieldFuel round prior current world index messages atRound packet executed
      refine ⟨round, prior, current, index, messages, state, Nat.le_refl _, by omega, atRound, packet,
        ?_, executed, sampled, ⟨rest ++ (run (verifyRounds proof fieldFuel count (round + 1) current) world).run.2,
          ?_⟩, wrong, healed,
        meaning.mem_healingRoots (honest _ pending _) wrong currentCorrect⟩
      · rw [Nat.sub_self]
        rfl
      · simp only [Nat.sub_self, verifyRounds, OracleProgram.run_bind, ObservationReplay.run_bind, executed, firstRead,
          List.cons_append]
        rfl
    · obtain ⟨r, before, after, j, packetAt, sample, lower, upper, num, found, prefixDone,
        accepted, collected, ⟨later, located⟩, wasWrong, nowCorrect, hit⟩ := ih nextFits healed correct
      have more : r - round = (r - (round + 1)) + 1 := by omega
      refine ⟨r, before, after, j, packetAt, sample, by omega, by omega, num, found, ?_,
        accepted, collected, ⟨later, ?_⟩, wasWrong, nowCorrect, hit⟩
      · rw [more]
        simpa only [verifyRounds, OracleProgram.run_bind, ObservationReplay.run_bind, executed, Option.elim_some] using prefixDone
      · rw [more]
        simp only [verifyRounds, OracleProgram.run_bind, ObservationReplay.run_bind, executed, Option.elim_some]
        rw [located]
        simp only [← List.append_assoc]

open InputIndexedOracle (Input)
open NativeTranscript (Observation)
open NativeBabyBearScalarBatch (Statement verifyRounds verify)
open NativeScalarBatchWire (statementLabel)

/-- A decoder exclusion for the scalar round's pending key and receipt key. -/
def ScalarOutputExclusion (accepts : Input → Prop) : Prop :=
  (∀ (parent : NativeTranscript.Transcript), NativeTranscriptFraming.Framed parent →
      ¬ accepts (NativeTranscript.beginField parent challengeLabel babyBearModulus (1 * 6)).run.1.pending.input) ∧
  (∀ consumed : Input, ¬ accepts (NativeTranscript.utf8 "HasteBoots consumed field bytes v1" ++ consumed))

theorem scalarOutputExclusion_index : ScalarOutputExclusion
    (fun input => (NativeIndexInputView.parse input).isSome = true) := by
  constructor
  · rintro parent ⟨frames, encoded, valid⟩
    dsimp only
    rw [NativeIndexInputView.field_parse_none _ frames encoded valid challengeLabel (by decide +kernel)]
    decide
  · intro consumed
    dsimp only
    rw [NativeIndexInputView.receipt_parse_none]
    decide

/-- A scalar round reads only a typed field request and its receipt. -/
theorem roundStep_excludesOutput (proof : Proof) (fuel round : ℕ) (prior : Terminal) (world : World)
    (framed : NativeTranscriptFraming.Framed prior.transcript)
    (fits : ∀ index messages, roundMessages index proof = some messages →
      (roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (accepts : Input → Prop) (excluded : ScalarOutputExclusion accepts)
    (input : Input) (offset : ℕ) (bytes : Input)
    (accepted : accepts input) :
    Observation.output input offset bytes ∉ (run (roundStep proof fuel round prior) world).run.2 := by
  unfold roundStep
  split
  next inside =>
    split
    · exact List.not_mem_nil
    next messages found =>
      split
      · let bound := NativeTranscript.appendBytes prior.transcript roundLabel (roundBytes ⟨round, inside⟩ messages)
        let pending := TypedFieldRequest.beginScalar babyBearModulus 6 31 bound challengeLabel
        let collector := OracleProgram.bind pending (NativeFieldVector.drive babyBearModulus fuel)
        have boundFramed := NativeTranscriptFraming.of_extension framed
          (NativeTranscriptExtension.absorb prior.transcript 1 roundLabel _
            ⟨by change roundLabel.length < _; decide +kernel, fits _ _ found⟩)
        have preparedFramed := NativeTranscriptFraming.of_extension boundFramed
          ((NativeTranscriptExtension.typed_prepare bound .scalar).trans
            (NativeTranscriptExtension.extension_prepare _ 6 31 (by decide +kernel)))
        let finish (status : NativeFieldVector.Status) : OracleProgram.Program (Option Terminal) :=
          match status with
          | .suspended _ => .pure none
          | .finished state next =>
            let challenge := TypedFieldRequest.scalarValue babyBearBasis state.values
            .pure ((update messages challenge).map fun expected => ⟨prior.point ++ [challenge], expected, next⟩)
        change Observation.output input offset bytes ∉ (run (OracleProgram.bind pending (fun state =>
          OracleProgram.bind (NativeFieldVector.drive babyBearModulus fuel state) finish)) world).run.2
        rw [← NativeProgramComposition.bind_assoc, OracleProgram.run_bind, ObservationReplay.run_bind]
        simp only [show ∀ status, (run (finish status) world).run.2 = [] by intro status; cases status <;> rfl,
          List.append_nil]
        have collectLog := congrArg Prod.snd (TypedFieldRequest.drive_scalar babyBearModulus 6 31 fuel world bound challengeLabel)
        change (run collector world).run.2 = _ at collectLog
        rw [collectLog]
        intro observed
        rcases NativeFieldObservationScope.request_output_key babyBearModulus fuel _ challengeLabel
          (1 * 6) world input bytes offset observed with field | ⟨consumed, receipt⟩
        · exact excluded.1 _ preparedFramed (field ▸ accepted)
        · exact excluded.2 consumed (receipt ▸ accepted)
      · exact List.not_mem_nil
  · exact List.not_mem_nil

theorem roundStep_noIndex (proof : Proof) (fuel round : ℕ) (prior : Terminal) (world : World)
    (framed : NativeTranscriptFraming.Framed prior.transcript)
    (fits : ∀ index messages, roundMessages index proof = some messages →
      (roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (input : Input) (offset : ℕ) (bytes : Input)
    (isIndex : (NativeIndexInputView.parse input).isSome = true) :
    Observation.output input offset bytes ∉ (run (roundStep proof fuel round prior) world).run.2 :=
  roundStep_excludesOutput proof fuel round prior world framed fits _ scalarOutputExclusion_index input offset bytes isIndex

theorem roundStep_extends (proof : Proof) (fuel round : ℕ) (prior next : Terminal) (world : World)
    (fits : ∀ index messages, roundMessages index proof = some messages →
      (roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (accepted : (run (roundStep proof fuel round prior) world).run.1 = some next) :
    NativeTranscriptExtension.Extends prior.transcript next.transcript := by
  obtain ⟨index, messages, state, _, found, _, finished, _, _⟩ :=
    roundStep_origin proof fuel round prior next world accepted
  let bound := NativeTranscript.appendBytes prior.transcript roundLabel (roundBytes index messages)
  have head : NativeTranscriptExtension.Extends prior.transcript bound :=
    NativeTranscriptExtension.absorb prior.transcript 1 roundLabel _ ⟨by change roundLabel.length < _; decide +kernel, fits _ _ found⟩
  have tail := NativeTranscriptExtension.drive_status bound babyBearModulus fuel _ world
    (NativeTranscriptExtension.scalar_begin babyBearModulus 6 31 bound challengeLabel
      (by decide +kernel) (by decide +kernel))
  rw [finished] at tail
  exact head.trans tail.2

theorem verifyRounds_excludesOutput (proof : Proof) (fuel count round : ℕ) (prior : Terminal) (world : World)
    (framed : NativeTranscriptFraming.Framed prior.transcript)
    (fits : ∀ index messages, roundMessages index proof = some messages →
      (roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (accepts : Input → Prop) (excluded : ScalarOutputExclusion accepts)
    (input : Input) (offset : ℕ) (bytes : Input)
    (accepted : accepts input) :
    Observation.output input offset bytes ∉ (run (verifyRounds proof fuel count round prior) world).run.2 := by
  induction count generalizing round prior with
  | zero => exact List.not_mem_nil
  | succ count ih =>
    simp only [verifyRounds, OracleProgram.run_bind, ObservationReplay.run_bind, List.mem_append]
    apply not_or.mpr
    refine ⟨roundStep_excludesOutput proof fuel round prior world framed fits accepts excluded input offset bytes accepted, ?_⟩
    cases result : (run (roundStep proof fuel round prior) world).run.1 with
    | none => exact List.not_mem_nil
    | some next =>
      exact ih (round + 1) next (NativeTranscriptFraming.of_extension framed
        (roundStep_extends proof fuel round prior next world fits result))

theorem verifyRounds_noIndex (proof : Proof) (fuel count round : ℕ) (prior : Terminal) (world : World)
    (framed : NativeTranscriptFraming.Framed prior.transcript)
    (fits : ∀ index messages, roundMessages index proof = some messages →
      (roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (input : Input) (offset : ℕ) (bytes : Input)
    (isIndex : (NativeIndexInputView.parse input).isSome = true) :
    Observation.output input offset bytes ∉ (run (verifyRounds proof fuel count round prior) world).run.2 :=
  verifyRounds_excludesOutput proof fuel count round prior world framed fits _ scalarOutputExclusion_index input offset bytes isIndex

theorem verifyRounds_extends (proof : Proof) (fuel count round : ℕ) (prior next : Terminal) (world : World)
    (fits : ∀ index messages, roundMessages index proof = some messages →
      (roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyRounds proof fuel count round prior) world).run.1 = some next) :
    NativeTranscriptExtension.Extends prior.transcript next.transcript := by
  induction count generalizing round prior with
  | zero =>
    change some prior = some next at accepted
    cases Option.some.inj accepted
    exact NativeTranscriptExtension.Extends.refl _
  | succ count ih =>
    simp only [verifyRounds, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases step : (run (roundStep proof fuel round prior) world).run.1 with
    | none => rw [step] at accepted; contradiction
    | some current =>
      rw [step] at accepted
      exact (roundStep_extends proof fuel round prior current world fits step).trans (ih _ _ accepted)

theorem verify_extends_of_preflight (statement : Statement) (proof : Proof) (fuel : ℕ) (parent : Transcript) (world : World)
    (next : Terminal)
    (statementFits : (NativeBabyBearScalarBatch.statementBytes statement).length < TranscriptFrame.lengthLimit)
    (fits : NativeBabyBearScalarBatch.preflight statement proof = true → ∀ index messages, roundMessages index proof = some messages →
      (roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verify statement proof fuel parent) world).run.1 = some next) :
    NativeTranscriptExtension.Extends parent next.transcript := by
  unfold verify at accepted
  split at accepted
  · rename_i checked
    split at accepted
    · contradiction
    · exact (NativeTranscriptExtension.absorb parent 1 statementLabel _
          ⟨by change statementLabel.length < _; decide +kernel, statementFits⟩).trans
        (verifyRounds_extends proof fuel _ 0 _ next world (fits checked) accepted)
  · contradiction

theorem verify_extends (statement : Statement) (proof : Proof) (fuel : ℕ) (parent : Transcript) (world : World)
    (next : Terminal)
    (statementFits : (NativeBabyBearScalarBatch.statementBytes statement).length < TranscriptFrame.lengthLimit)
    (fits : ∀ index messages, roundMessages index proof = some messages →
      (roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verify statement proof fuel parent) world).run.1 = some next) :
    NativeTranscriptExtension.Extends parent next.transcript :=
  verify_extends_of_preflight statement proof fuel parent world next statementFits (fun _ => fits) accepted

theorem verify_excludesOutput (statement : Statement) (proof : Proof) (fuel : ℕ) (parent : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed parent)
    (statementFits : (NativeBabyBearScalarBatch.statementBytes statement).length < TranscriptFrame.lengthLimit)
    (fits : ∀ index messages, roundMessages index proof = some messages →
      (roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (accepts : Input → Prop) (excluded : ScalarOutputExclusion accepts)
    (input : Input) (offset : ℕ) (bytes : Input)
    (accepted : accepts input) :
    Observation.output input offset bytes ∉ (run (verify statement proof fuel parent) world).run.2 := by
  unfold verify
  split
  · split
    · exact List.not_mem_nil
    · apply verifyRounds_excludesOutput _ _ _ _ _ _ _ fits accepts excluded _ _ _ accepted
      exact NativeTranscriptFraming.of_extension framed
        (NativeTranscriptExtension.absorb parent 1 statementLabel _ ⟨by change statementLabel.length < _; decide +kernel, statementFits⟩)
  · exact List.not_mem_nil

theorem verify_noIndex (statement : Statement) (proof : Proof) (fuel : ℕ) (parent : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed parent)
    (statementFits : (NativeBabyBearScalarBatch.statementBytes statement).length < TranscriptFrame.lengthLimit)
    (fits : ∀ index messages, roundMessages index proof = some messages →
      (roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (input : Input) (offset : ℕ) (bytes : Input)
    (isIndex : (NativeIndexInputView.parse input).isSome = true) :
    Observation.output input offset bytes ∉ (run (verify statement proof fuel parent) world).run.2 :=
  verify_excludesOutput statement proof fuel parent world framed statementFits fits _ scalarOutputExclusion_index input offset bytes isIndex


end

end FormalProof4FHE.HasteBoots.NativeBabyBearScalarMeaning
