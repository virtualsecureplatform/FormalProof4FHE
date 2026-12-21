import ServiceProof
import HastebootsSamplerChecked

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

end
end v13_kernel

#print axioms v13_kernel.verifierSpongeSpec
#print axioms v13_kernel.packedVerifierFramed
