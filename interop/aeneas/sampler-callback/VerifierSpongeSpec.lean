import ServiceProof
import HastebootsSamplerChecked
import VerifierShakeAbsorberMemory

open Aeneas Aeneas.Std Result

namespace v13_kernel
open FormalProof4FHE.HasteBoots
open HasteBootsSamplerDiagnostic (KeccakWords NativeShakeReader packKeccakScalars
  shake256AbsorbPackedBlocks shake256FinalizePackedState shake256NativeFinalize shake256NativeRead
  shake256_absorb_packed_append shake256VerifierUpdate shake256_verifier_update_exact)
noncomputable section

abbrev VerifierAbsorber := KeccakWords × {tail : List U8 // tail.length < 136}

def verifierAbsorbed (input : InputIndexedOracle.Input) : VerifierAbsorber :=
  shake256AbsorbPackedBlocks (packKeccakScalars (fun _ => 0#u64)) (verifierShakeEncode input)

/-- Incremental absorption retains the packed lanes and the unfinished
rate block. The complete input only appears in the refinement relation. -/
def verifierSponge : xof.Sponge VerifierAbsorber NativeShakeReader where
  empty := ok (verifierAbsorbed [])
  snapshot state := ok state
  push state next := ok (shake256VerifierUpdate state next.val)
  reader state := (fun words => ⟨List.replicate 136 0, 0, words⟩) <$>
    shake256FinalizePackedState state
  read reader dst :=
    let (data, next) := shake256NativeRead reader dst.val.length
    if fit : data.length ≤ Usize.max then
      ok (next, (inspectedBytes data fit).deref)
    else
      fail .panic

def verifierSpongeSpec : SpongeSpec verifierSponge verifierShakeWorld where
  holds state input := state = verifierAbsorbed input
  position := VerifierShakeAt
  start := ⟨_, rfl, rfl⟩
  copy := by rintro _ _ rfl; exact ⟨_, rfl, rfl⟩
  append := by
    intro state input eq next
    change state = verifierAbsorbed input at eq
    subst state
    refine ⟨_, rfl, ?_⟩
    have joined := shake256_absorb_packed_append (packKeccakScalars (fun _ => 0#u64))
      (verifierShakeEncode input) next.val
    have encode : verifierShakeEncode (input ++ octets next.val) =
        verifierShakeEncode input ++ next.val := by
      unfold verifierShakeEncode octets
      rw [List.map_append, List.map_map]
      apply congrArg (List.append (verifierShakeEncode input))
      generalize next.val = payload
      induction payload with
      | nil => rfl
      | cons byte rest ih =>
        exact congrArg (List.cons byte) ih
    change shake256VerifierUpdate (verifierAbsorbed input) next.val =
      verifierAbsorbed (input ++ octets next.val)
    rw [shake256_verifier_update_exact]
    unfold verifierAbsorbed
    rw [encode]
    exact joined
  finish := by
    intro state input eq
    change state = verifierAbsorbed input at eq
    subst state
    exact verifierShakeStart input
  read := by
    intro reader input offset atPosition dst
    cases run : shake256NativeRead reader dst.val.length with
    | mk data next =>
      have facts := verifierShakeRead atPosition dst.val.length
      rw [run] at facts
      obtain ⟨dataEq, nextAt⟩ := facts
      refine ⟨next, ?_, nextAt⟩
      simp only [verifierSponge, run, dataEq, InputIndexedOracle.bytes_length, dite_eq_left dst.property, squeezed]

/-- The packed adapter initializes both verifier oracle interfaces on the
same domain-prefixed stream. -/
theorem packedVerifierFramed (domain : Domain) :
    ∃ state, xof.framed verifierSponge domain = ok state ∧
      Nonempty (ChallengeSpec (ChallengeOracle.Blanket verifierSponge) state
        (tape verifierShakeWorld domain)) ∧
      Nonempty (ForkSpec (ForkOracle.Blanket verifierSponge) state
        (tape verifierShakeWorld domain)) := by
  obtain ⟨state, initialized, holds⟩ := verifierSpongeSpec.framed verifierSponge domain
  refine ⟨state, initialized, ?_⟩
  rw [← tapeAsPrefix verifierShakeWorld domain]
  exact ⟨⟨verifierSpongeSpec.challenge verifierSponge holds⟩,
    ⟨verifierSpongeSpec.fork verifierSponge holds⟩⟩


open VerifierShakeAbsorberMemory (onlinePendingBytes online_pending_bytes_exact)

def verifierMemoryByte (value : UInt8) : InputIndexedOracle.Byte :=
  value.toBitVec.toFin

def verifierMemoryVector (data : List U8) {n : Nat} (length : data.length = n) (i : Fin n) : UInt8 :=
  UInt8.ofBitVec (data[i.val]'(by rw [length]; exact i.isLt)).bv

theorem verifierMemoryVectorBytes (data : List U8) {n : Nat} (length : data.length = n) :
    (List.ofFn (verifierMemoryVector data length)).map verifierMemoryByte = octets data := by
  subst n
  rw [List.map_ofFn]
  exact List.ofFn_getElem_eq_map data (fun value => value.bv.toFin)

def verifierOnlinePending (slot : U64) (salt : Bytes32) : List UInt8 :=
  onlinePendingBytes
    (verifierMemoryVector (core.num.U64.to_le_bytes slot).val (Array.length_eq _))
    (verifierMemoryVector salt.val (Array.length_eq _))

theorem verifierOnlinePendingExact (slot : U64) (salt : Bytes32) :
    (verifierOnlinePending slot salt).map verifierMemoryByte = domainInput (.Online slot salt) := by
  unfold verifierOnlinePending
  rw [online_pending_bytes_exact]
  simp only [List.map_append, List.map_cons, List.map_nil]
  have slotEq := verifierMemoryVectorBytes (core.num.U64.to_le_bytes slot).val (Array.length_eq _)
  have saltEq := verifierMemoryVectorBytes salt.val (Array.length_eq _)
  exact congrArg₂ (fun first last => (1 : InputIndexedOracle.Byte) :: (first ++ (last ++ [1])))
    slotEq saltEq

/-- The linked online state has unchanged zero lanes and the exact
pending bytes of the registered domain. No permutation has run yet. -/
theorem verifierOnlineBuffer (slot : U64) (salt : Bytes32) :
    ∃ absorber, xof.framed verifierSponge (.Online slot salt) = ok absorber ∧
      absorber.1 = packKeccakScalars (fun _ => 0#u64) ∧
      absorber.2.val = verifierShakeEncode ((verifierOnlinePending slot salt).map verifierMemoryByte) := by
  obtain ⟨absorber, initialized, holds⟩ :=
    verifierSpongeSpec.framed verifierSponge (.Online slot salt)
  refine ⟨absorber, initialized, ?_⟩
  change absorber = verifierAbsorbed (domainInput (.Online slot salt)) at holds
  rw [holds, verifierOnlinePendingExact]
  unfold verifierAbsorbed
  have width := domainInputSize (.Online slot salt)
  have short : ¬ 136 ≤ (verifierShakeEncode (domainInput (.Online slot salt))).length := by
    rw [verifierShakeEncode, List.length_map, width]
    exact (by decide : ¬ 136 ≤ 42)
  rw [shake256AbsorbPackedBlocks.eq_def, dite_eq_right short]
  exact ⟨rfl, rfl⟩



open WhirHonestNativePublic (Trusted)

/-- Both extracted verification entry points use the same sealed records
and packed SHAKE stream as the corresponding protocol backends. -/
theorem packedVerifierAdapters {n : ℕ} (small : n ≤ Usize.max)
    (db : Fin n → Option LocalJob) (aux gate : PackedWords) :
    let registry := directRegistry verifierSponge aux gate verifierShakeWorld
      (entryImage LocalJob.store (verifierSlots small db))
    BackendImage pack (preparedBackend verifierShakeWorld aux gate small db)
      (Backend.Blanket offerView registry) ∧
    BackendImage pack (wireBackend verifierShakeWorld aux gate small db)
      (BackendTPDSubmitted.Blanket registry) := by
  dsimp only
  have typed := wordTypedBackend (spongeRegistry verifierSponge aux gate small db verifierShakeWorld)
    (fun _ => rfl) offerView
  have wire := wordBytesBackend (spongeRegistry verifierSponge aux gate small db verifierShakeWorld)
    (fun _ => rfl)
  rw [← directOffers verifierSponge aux gate verifierShakeWorld small db offerView,
    verifierSpongeSpec.typed verifierSponge aux gate small db] at typed
  rw [← directRequests verifierSponge aux gate verifierShakeWorld small db,
    verifierSpongeSpec.encoded verifierSponge aux gate small db] at wire
  exact ⟨typed, wire⟩

/-- Allocation outcomes are shared by the sealed Rust record and model.
Both produce the same decision for every typed body. -/
theorem packedStoredCheck (aux gate : PackedWords) (job : LocalJob)
    (scratch prefixReady : Bool) (message : body.Body) :
    (directBody verifierSponge aux gate scratch prefixReady).check job.store message =
      (recordBody verifierShakeWorld aux gate scratch prefixReady).check job message :=
  (directCheck verifierSponge aux gate job scratch prefixReady message).2.2.2.trans
    (verifierSpongeSpec.check verifierSponge aux gate job scratch prefixReady message)


/-- An available typed or wire command on the retained Rust records agrees
with the owned service command, including its returned client state. -/
theorem packedVerifierCommand {n : ℕ} (c : ServiceConfig n) (index : Usize)
    (entries : Slice (Option LocalJob)) (width : entries.val.length = n)
    (call : PublicCall) (valid : call.available)
    (client : control.Client (List Bytes32) WhirConcreteV13Protocol.Pair WhirDynamicLocal.Packet) :
    c.directCall verifierSponge index call (entryImage LocalJob.store entries) (clientImage pack client) =
      carryResult (fun next => (next.1, clientImage pack next.2))
        (c.ownedCommand verifierSponge (database entries) index call.project client) := by
  rw [c.directCommand verifierSponge index entries call (clientImage pack client) width]
  exact c.availableCommand verifierSponge (database entries) index client call valid


/-- With the same installed records and a complete wire body, the extracted
wire and typed verifiers return the same decision. -/
theorem packedWireMatchesTyped {n : ℕ} (small : n ≤ Usize.max)
    (db : Fin n → Option LocalJob) (aux gate : PackedWords)
    (key : Trusted) (index : U64) (salt : Bytes32) (pair : WhirConcreteV13Protocol.Pair)
    (packet : WhirDynamicLocal.Packet) (request : Submitted) (fields : body.Fields)
    (complete : ProperTransfer request.fields fields) :
    let registry := directRegistry verifierSponge aux gate verifierShakeWorld
      (entryImage LocalJob.store (verifierSlots small db))
    (BackendTPDSubmitted.Blanket registry).verify key (.Online index salt) (pack pair) packet request =
      (Backend.Blanket offerView registry).verify key (.Online index salt) (pack pair) packet
        (ServiceRequest.mk request.inputs request.output fields) := by
  dsimp only
  have correspondence := packedVerifierAdapters small db aux gate
  exact (correspondence.2.check key (.Online index salt) pair packet request).trans
    ((wireInstalled verifierShakeWorld aux gate request fields small db index salt complete).trans
      (correspondence.1.check key (.Online index salt) pair packet
        (ServiceRequest.mk request.inputs request.output fields)).symm)

/-- A wire body without a complete decoding cannot reach a successful
verification decision for any registered slot. -/
theorem packedWireRejectsMalformed {n : ℕ} (small : n ≤ Usize.max)
    (db : Fin n → Option LocalJob) (aux gate : PackedWords)
    (key : Trusted) (index : U64) (salt : Bytes32) (pair : WhirConcreteV13Protocol.Pair)
    (packet : WhirDynamicLocal.Packet) (request : Submitted)
    (bad : ¬ ∃ fields, ProperTransfer request.fields fields) :
    let registry := directRegistry verifierSponge aux gate verifierShakeWorld
      (entryImage LocalJob.store (verifierSlots small db))
    (BackendTPDSubmitted.Blanket registry).verify key (.Online index salt) (pack pair) packet request =
      ok false := by
  dsimp only
  exact ((packedVerifierAdapters small db aux gate).2.check key
    (.Online index salt) pair packet request).trans
      (wireInstalledMalformed verifierShakeWorld aux gate request small db index salt bad)

/-- The retained expected output and prefix are compared before the
packed verifier consumes the typed body. -/
theorem packedTypedRejectsWrongEnvelope (aux gate : PackedWords) (job : LocalJob)
    (out : OutputWords) (fields : body.Fields)
    (bad : ¬ ExactEnvelope job.store.output (Aeneas.Std.alloc.vec.Vec.deref job.store.prefix) out fields) :
    verify_response (directBody verifierSponge aux gate true true) job.store out fields = ok none := by
  simp only [verify_response, directBody, StoredBody.Blanket, StoredBody.Blanket.expected,
    StoredBody.Blanket.prior, directRecordContext, bind_tc_ok, whirMatchesExact]
  have denied : ¬ flag (ExactEnvelope job.store.output job.store.prefix.deref out fields) = true :=
    fun yes => bad (@of_decide_eq_true _ (Classical.propDecidable _) yes)
  exact ite_eq_right denied



open VerifierShakeAbsorberMemory (RegistryBinding linkedRegistryGuard linked_registry_guard_exact)

def verifierSaltVector (salt : Bytes32) : Fin 32 → UInt8 :=
  verifierMemoryVector salt.val (Array.length_eq _)

theorem verifierSaltVectorInjective : Function.Injective verifierSaltVector := by
  intro first last h
  have bytes := congrArg (fun vector : Fin 32 → UInt8 => (List.ofFn vector).map verifierMemoryByte) h
  have sameBytes : octets first.val = octets last.val :=
    (verifierMemoryVectorBytes first.val (Array.length_eq first)).symm.trans
      (bytes.trans (verifierMemoryVectorBytes last.val (Array.length_eq last)))
  have decode (data : List U8) : verifierShakeEncode (octets data) = data := by
    induction data with
    | nil => rfl
    | cons head rest ih => exact congrArg (List.cons head) ih
  exact Subtype.ext ((decode first.val).symm.trans
    ((congrArg verifierShakeEncode sameBytes).trans (decode last.val)))

def verifierRegistryBinding (job : LocalJob) : RegistryBinding :=
  ⟨job.idx.val, verifierSaltVector job.salt⟩

/-- The compiled guard's memory lanes identify exactly the slot and salt
that the extracted registered verifier selects. -/
theorem packedRegistryBindingExact {n : ℕ} (db : Fin n → Option LocalJob)
    (index : U64) (salt : Bytes32) :
    linkedRegistryGuard (fun i => (db i).map verifierRegistryBinding)
      index.val (verifierSaltVector salt) = true ↔
    ∃ (i : Fin n) (job : LocalJob), i.val = index.val ∧ db i = some job ∧
      job.idx = index ∧ job.salt = salt := by
  rw [linked_registry_guard_exact]
  constructor
  · rintro ⟨inside, binding, atSlot, slot, tag⟩
    cases found : db ⟨index.val, inside⟩ with
    | none => simp [found] at atSlot
    | some job =>
      have selected : verifierRegistryBinding job = binding := by simpa [found] using atSlot
      subst binding
      exact ⟨⟨index.val, inside⟩, job, rfl, found, UScalar.eq_of_val_eq slot,
        verifierSaltVectorInjective tag⟩
  · rintro ⟨i, job, same, found, slot, tag⟩
    have inside : index.val < n := same ▸ i.isLt
    have ident : (⟨index.val, inside⟩ : Fin n) = i := Fin.ext same.symm
    refine ⟨inside, verifierRegistryBinding job, ?_, congrArg UScalar.val slot,
      congrArg verifierSaltVector tag⟩
    rw [ident, found]
    rfl


/-- The typed release guards check the same output and prefix as the
extracted verification envelope. -/
theorem packedLinkedEnvelopeExact (job : LocalJob) (out : OutputWords) (fields : body.Fields) :
    VerifierShakeAbsorberMemory.linkedTypedEnvelope job.store.output.val out.val
      job.store.prefix.val (body.Fields.prefix fields).val = true ↔
    ExactEnvelope job.store.output job.store.prefix.deref out fields := by
  rw [VerifierShakeAbsorberMemory.linked_typed_envelope_exact]
  exact ⟨fun ⟨outputs, prefixes⟩ => ⟨Subtype.ext outputs, prefixes.symm⟩,
    fun h => ⟨congrArg Subtype.val h.1, h.2.symm⟩⟩



private theorem registryGuardDenies {Q : Type} {n : ℕ} (small : n ≤ Usize.max)
    (db : Fin n → Option LocalJob) (check : InstalledVerifier LocalJob Q)
    (binding : ∀ job, check.binding job = ok (job.idx, job.salt))
    (index : U64) (salt : Bytes32) (request : Q)
    (denied : linkedRegistryGuard (fun i => (db i).map verifierRegistryBinding)
      index.val (verifierSaltVector salt) = false) :
    verify_installed check (.Online index salt) (verifierSlots small db) request = ok false := by
  by_cases inside : index.val < n
  · let i : Fin n := ⟨index.val, inside⟩
    rw [verifierSelect check salt request small db index i rfl]
    cases found : db i with
    | none => rfl
    | some job =>
      by_cases slot : index = job.idx
      · have tag : salt ≠ job.salt := by
          intro same
          have accepted := (packedRegistryBindingExact db index salt).mpr
            ⟨i, job, rfl, found, slot.symm, same.symm⟩
          rw [denied] at accepted
          cases accepted
        have noTag : flag (salt = job.salt) = false := by
          unfold flag
          exact @decide_eq_false _ (Classical.propDecidable _) tag
        simp [chooseEntry, binding, slot, noTag]
      · have noSlot : index.val ≠ job.idx.val := fun same => slot (UScalar.eq_of_val_eq same)
        simp [chooseEntry, binding, noSlot]
  · exact verifierOutside check salt request small db index (Nat.le_of_not_lt inside)

/-- A failed linked registry guard rules out success on both submission
routes, regardless of the supplied proof bytes or the SHAKE output. -/
theorem packedVerifierRejectsWrongBinding {n : ℕ} (small : n ≤ Usize.max)
    (db : Fin n → Option LocalJob) (aux gate : PackedWords) (key : Trusted)
    (index : U64) (salt : Bytes32) (pair : WhirConcreteV13Protocol.Pair)
    (packet : WhirDynamicLocal.Packet) (typed : ServiceRequest) (wire : Submitted)
    (denied : linkedRegistryGuard (fun i => (db i).map verifierRegistryBinding)
      index.val (verifierSaltVector salt) = false) :
    let registry := directRegistry verifierSponge aux gate verifierShakeWorld
      (entryImage LocalJob.store (verifierSlots small db))
    (Backend.Blanket offerView registry).verify key (.Online index salt) (pack pair) packet typed = ok false ∧
    (BackendTPDSubmitted.Blanket registry).verify key (.Online index salt) (pack pair) packet wire = ok false := by
  dsimp only
  have adapters := packedVerifierAdapters small db aux gate
  exact ⟨(adapters.1.check key (.Online index salt) pair packet typed).trans
    (registryGuardDenies small db (localVerifier verifierShakeWorld aux gate) (fun _ => rfl)
      index salt typed denied),
    (adapters.2.check key (.Online index salt) pair packet wire).trans
      (registryGuardDenies small db (wireVerifier verifierShakeWorld aux gate) (fun _ => rfl)
        index salt wire denied)⟩

end
end v13_kernel

#print axioms v13_kernel.verifierSpongeSpec
#print axioms v13_kernel.packedVerifierFramed
#print axioms v13_kernel.verifierOnlinePendingExact
#print axioms v13_kernel.verifierOnlineBuffer
#print axioms v13_kernel.packedVerifierAdapters
#print axioms v13_kernel.packedStoredCheck
#print axioms v13_kernel.packedVerifierCommand
#print axioms v13_kernel.packedWireMatchesTyped
#print axioms v13_kernel.packedWireRejectsMalformed
#print axioms v13_kernel.packedTypedRejectsWrongEnvelope
#print axioms v13_kernel.packedRegistryBindingExact
#print axioms v13_kernel.packedLinkedEnvelopeExact
#print axioms v13_kernel.packedVerifierRejectsWrongBinding
