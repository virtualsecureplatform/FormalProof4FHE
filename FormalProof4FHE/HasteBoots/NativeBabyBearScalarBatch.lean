module

public import FormalProof4FHE.HasteBoots.NativeBabyBearLookupProjection
public import FormalProof4FHE.HasteBoots.NativeScalarBatchWire
public import FormalProof4FHE.HasteBoots.NativeInterpolationField
import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearScalarBatch

open NativeFields (babyBearModulus)
open NativeExtensionFields (BabyBear6 babyBearBasis)
open NativeFieldWire (BabyExtension babyExtensionValue)
open NativeScalarBatchWire (Info infoCodec statementLabel roundLabel challengeLabel)
open NativePrefixCodec (Codec vector)
open NativeUsizeMessage (Usize)
open NativeTranscript (Transcript)
open InputIndexedOracle (Input World)
open OracleProgram (Program bind run)

noncomputable section

abbrev Message := NativePrefixCodec.Vector BabyExtension
abbrev Certificate := NativePrefixCodec.Vector Message
abbrev Proof := NativePrefixCodec.Vector Certificate

structure Statement where
  infos : NativePrefixCodec.Vector Info
  claims : NativePrefixCodec.Vector BabyExtension

def extensionCodec : Codec BabyExtension :=
  NativePrefixCodec.fixed NativeBabyBearColumnAuthentication.wordCodec 6 (by decide)

theorem extension_encode (word : BabyExtension) :
    extensionCodec.encode word = NativeFieldWire.babyExtension word := rfl

def statementBytes (statement : Statement) : Input :=
  (vector infoCodec).encode statement.infos ++ (vector extensionCodec).encode statement.claims

def roundBytes (round : Usize) (messages : NativePrefixCodec.Vector Message) : Input :=
  NativeUsizeMessage.encode round ++ (vector (vector extensionCodec)).encode messages

/-- The preflight checks the instance and message dimensions before the
statement is absorbed. The node bound is the BabyBear characteristic. -/
def preflight (statement : Statement) (proof : Proof) : Bool :=
  match statement.infos.val.head? with
  | none => false
  | some first =>
    decide (0 < first.numVariables.val ∧ statement.infos.val.length = proof.val.length ∧
      statement.infos.val.length = statement.claims.val.length) &&
      (statement.infos.val.zip proof.val).all (fun (info, certificate) =>
        decide (info.numVariables = first.numVariables ∧ certificate.val.length = info.numVariables.val ∧
          0 < info.maxMultiplicands.val ∧ info.maxMultiplicands.val < babyBearModulus) &&
          certificate.val.all (fun message => decide (message.val.length = info.maxMultiplicands.val + 1)))

def roundMessages (round : Usize) (proof : Proof) : Option (NativePrefixCodec.Vector Message) := do
  let messages ← proof.val.mapM (fun certificate => certificate.val[round.val]?)
  if fits : messages.length < 2 ^ 64 then some ⟨messages, fits⟩ else none

def recurrence (message : Message) (expected : BabyBear6) : Bool := by
  classical
  exact match message.val with
  | first :: second :: _ => decide (babyExtensionValue first + babyExtensionValue second = expected)
  | _ => false

def checkRound (messages : NativePrefixCodec.Vector Message) (expected : List BabyBear6) : Bool :=
  decide (messages.val.length = expected.length) &&
    (messages.val.zip expected).all (fun (message, value) => recurrence message value)

def update (messages : NativePrefixCodec.Vector Message) (challenge : BabyBear6) : Option (List BabyBear6) :=
  messages.val.mapM (fun message => NativeInterpolationCore.interpolate
    (NativeInterpolationField.arithmetic BabyBear6) (message.val.map babyExtensionValue) challenge)

structure Terminal where
  point : List BabyBear6
  expected : List BabyBear6
  transcript : Transcript

/-- Each round checks the independent recurrences, binds the original
packet, and samples the shared challenge in the BabyBear polynomial basis. -/
def roundStep (proof : Proof) (fieldFuel round : ℕ) (prior : Terminal) : Program (Option Terminal) :=
  if fits : round < 2 ^ 64 then
    match roundMessages ⟨round, fits⟩ proof with
    | none => .pure none
    | some messages =>
      if checkRound messages prior.expected then
        let bound := NativeTranscript.appendBytes prior.transcript roundLabel (roundBytes ⟨round, fits⟩ messages)
        bind (TypedFieldRequest.beginScalar babyBearModulus 6 31 bound challengeLabel) fun pending =>
          bind (NativeFieldVector.drive babyBearModulus fieldFuel pending) fun status =>
            match status with
            | .suspended _ => .pure none
            | .finished state next =>
              let challenge := TypedFieldRequest.scalarValue babyBearBasis state.values
              .pure ((update messages challenge).map fun expected => ⟨prior.point ++ [challenge], expected, next⟩)
      else .pure none
  else .pure none

def verifyRounds (proof : Proof) (fieldFuel : ℕ) : ℕ → ℕ → Terminal → Program (Option Terminal)
  | 0, _, prior => .pure (some prior)
  | count + 1, round, prior =>
    bind (roundStep proof fieldFuel round prior) fun result =>
      result.elim (.pure none) (verifyRounds proof fieldFuel count (round + 1))

def verify (statement : Statement) (proof : Proof) (fieldFuel : ℕ) (parent : Transcript) : Program (Option Terminal) :=
  if preflight statement proof then
    match statement.infos.val.head? with
    | none => .pure none
    | some first =>
      verifyRounds proof fieldFuel first.numVariables.val 0
        ⟨[], statement.claims.val.map babyExtensionValue,
          NativeTranscript.appendBytes parent statementLabel (statementBytes statement)⟩
  else .pure none

theorem roundStep_point_length (proof : Proof) (fieldFuel round : ℕ) (prior next : Terminal) (world : World)
    (accepted : (run (roundStep proof fieldFuel round prior) world).run.1 = some next) :
    next.point.length = prior.point.length + 1 := by
  unfold roundStep at accepted
  split at accepted
  · split at accepted
    · contradiction
    · split at accepted
      · simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
        split at accepted
        · contradiction
        · obtain ⟨expected, _, same⟩ := Option.map_eq_some_iff.mp accepted
          rw [← same]
          simp
      · contradiction
  · contradiction

theorem verifyRounds_point_length (proof : Proof) (fieldFuel count round : ℕ) (prior next : Terminal) (world : World)
    (accepted : (run (verifyRounds proof fieldFuel count round prior) world).run.1 = some next) :
    next.point.length = prior.point.length + count := by
  induction count generalizing round prior with
  | zero =>
    change some prior = some next at accepted
    rw [← Option.some.inj accepted]
    rfl
  | succ count ih =>
    simp only [verifyRounds, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases step : (run (roundStep proof fieldFuel round prior) world).run.1 with
    | none =>
      rw [step] at accepted
      contradiction
    | some current =>
      rw [step] at accepted
      have length := roundStep_point_length proof fieldFuel round prior current world step
      have total := ih (round + 1) current accepted
      omega

/-- Successful execution computes the complete point of the trusted
common dimension. No terminal point from the proof is an input. -/
theorem verify_point_length (statement : Statement) (proof : Proof) (fieldFuel : ℕ) (parent : Transcript)
    (next : Terminal) (world : World)
    (accepted : (run (verify statement proof fieldFuel parent) world).run.1 = some next) :
    ∃ info, statement.infos.val.head? = some info ∧ next.point.length = info.numVariables.val := by
  unfold verify at accepted
  split at accepted
  · split at accepted
    · contradiction
    · rename_i first head
      refine ⟨first, head, ?_⟩
      simpa only [List.length_nil, zero_add] using
        verifyRounds_point_length proof fieldFuel _ 0 _ next world accepted
  · contradiction

/-- The shared lookup batch orders each sum claim immediately before its
reciprocal claim. An incomplete or extra pair rejects. -/
def helperTerminals : List BabyBear6 → Option (List BabyBear6)
  | [] => some []
  | helper :: _reciprocal :: later => (helperTerminals later).map (helper :: ·)
  | [_] => none

theorem helperTerminals_count (expected helpers : List BabyBear6)
    (accepted : helperTerminals expected = some helpers) :
    expected.length = 2 * helpers.length := by
  match expected with
  | [] =>
    change some [] = some helpers at accepted
    cases Option.some.inj accepted
    rfl
  | [_] => contradiction
  | _ :: _ :: rest =>
    obtain ⟨later, checked, equal⟩ := Option.map_eq_some_iff.mp accepted
    rw [← equal]
    have count := helperTerminals_count rest later checked
    simp only [List.length_cons]
    omega
termination_by expected.length

/-- Feed the actual scalar result into the terminal projection. The
advertised helper values must agree with the even-position sum claims. -/
def prepareOpeningInputs (statement : Statement) (proof : Proof) (fieldFuel : ℕ) (parent : Transcript)
    (helperPadding sourcePadding sourceVars : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (advertised : List BabyExtension) :
    Program (Option (Terminal × NativeBabyBearLookupProjection.OpeningInputs (6 + sourcePadding))) := by
  classical
  exact bind (verify statement proof fieldFuel parent) fun result => .pure (do
    let terminal ← result
    let helpers ← helperTerminals terminal.expected
    if helpers = advertised.map babyExtensionValue then
      if fits : terminal.point.length < 2 ^ 64 then
        (NativeBabyBearLookupProjection.openingInputs helperPadding sourcePadding sourceVars helperFits sourceFits
          terminal.point fits helpers).map (fun inputs => (terminal, inputs))
      else none
    else none)

end

end FormalProof4FHE.HasteBoots.NativeBabyBearScalarBatch
