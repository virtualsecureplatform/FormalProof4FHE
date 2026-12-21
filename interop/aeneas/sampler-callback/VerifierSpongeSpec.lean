import ServiceProof
import HastebootsSamplerChecked

open Aeneas Aeneas.Std Result

namespace v13_kernel
open FormalProof4FHE.HasteBoots
open HasteBootsSamplerDiagnostic (NativeShakeReader shake256NativeFinalize shake256NativeRead)
noncomputable section

/-- The absorbed input is a logical representation of the update state.
Finalization and squeezing use the checked native reader model. -/
def verifierSponge : xof.Sponge InputIndexedOracle.Input NativeShakeReader where
  empty := ok []
  snapshot input := ok input
  push input next := ok (input ++ octets next.val)
  reader input := shake256NativeFinalize (verifierShakeEncode input)
  read reader dst :=
    let (data, next) := shake256NativeRead reader dst.val.length
    if fit : data.length ≤ Usize.max then
      ok (next, (inspectedBytes data fit).deref)
    else
      fail .panic

def verifierSpongeSpec : SpongeSpec verifierSponge verifierShakeWorld where
  holds state input := state = input
  position := VerifierShakeAt
  start := ⟨[], rfl, rfl⟩
  copy := by rintro _ _ rfl; exact ⟨_, rfl, rfl⟩
  append := by rintro _ _ rfl _; exact ⟨_, rfl, rfl⟩
  finish := by
    intro state input eq
    change state = input at eq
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

end
end v13_kernel

#print axioms v13_kernel.verifierSpongeSpec
