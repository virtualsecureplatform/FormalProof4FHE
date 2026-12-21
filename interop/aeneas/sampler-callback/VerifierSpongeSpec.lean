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


end
end v13_kernel

#print axioms v13_kernel.verifierSpongeSpec
#print axioms v13_kernel.packedVerifierFramed
#print axioms v13_kernel.verifierOnlinePendingExact
#print axioms v13_kernel.verifierOnlineBuffer
