module
public import FormalProof4FHE.HasteBoots.HayateRustCalls

@[expose] public section
-- Generated from the resolved release globals by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource.Literals
open HayateRustCalls

-- Method tokens identify Rust callbacks. Only the tag of FIXED_LE_BYTES
-- is read by the MIR projection. Its slice writer is checked separately.
def load {α : Type} (mapper : α) (name : String) : Value α :=
  if name = "algebra::extension::binomial_extension::impl::D#1" then .word 6 else
  if name = "algebra::goldilocks::impl::FIXED_LE_BYTES" then .variant 1 [.fields []] else
  if name = "pcs::utils::hash::impl::SUITE_ID" then .bytes [115,104,97,107,101,50,53,54,45,53,49,50,45,118,49] else
  if name = "pcs::whir::WHIR_POW_DOMAIN_TAG" then .bytes [87,72,73,82,45,80,79,87,45,118,50] else
  if name = "snarks::packed_pbs::canonical::PROTOCOL_VERSION_GKR_PREFIX" then .word 17 else
  if name = "snarks::packed_pbs::canonical::PROTOCOL_VERSION_GKR_VIRTUAL" then .word 16 else
  if name = "snarks::packed_pbs::canonical::impl::from_nand" then .atom mapper else
  if name = "snarks::packed_pbs::canonical::normalize_general_statement" then .flag true else
  if name = "snarks::packed_pbs::canonical::statement" then .flag false else
  .fields []

end FormalProof4FHE.HasteBoots.HayateRustSource.Literals
