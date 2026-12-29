module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Blocks

@[expose] public section
-- Generated from monomorphized declarations by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource.External

inductive Kind
  | value
  | boolean
  | result
  deriving DecidableEq

/-- Rust types omit lifetime names. The optional digest identifies the
    source of an available function body for review. -/
structure Declaration where
  symbol : String
  definition : String
  inputs : List String
  output : String
  kind : Kind
  unit : Bool
  digest : Option String

structure Link where
  letter : Nat
  decl : Declaration

def decl0 : Declaration :=
  ⟨"pcs::classical_profile::impl::profile",
   "pcs::classical_profile::impl::profile<pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&pcs::classical_profile::ProfileParameters<pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>"],
   "&pcs::classical_profile::ClassicalProfile",
   .value,false,some "eedc3191fd3157d4daaa8496db222a97474da3f7e370b3bb0d69783b662d7bb6"⟩

def decl1 : Declaration :=
  ⟨"pcs::classical_profile::impl::validate_field",
   "pcs::classical_profile::impl::validate_field<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&pcs::classical_profile::ClassicalProfile"],
   "core::result::Result<(),&str>",
   .result,true,some "84751e2346cdc659f9df0ae128087acb8260f0a79835824e4913d9c75bc72f43"⟩

def decl2 : Declaration :=
  ⟨"core::cmp::PartialEq::ne",
   "core::cmp::PartialEq::ne<pcs::utils::hash::Digest512,pcs::utils::hash::Digest512>",
   ["&pcs::utils::hash::Digest512", "&pcs::utils::hash::Digest512"],
   "bool",
   .boolean,false,none⟩

def decl3 : Declaration :=
  ⟨"core::cmp::impls::impl::ne",
   "core::cmp::impls::impl::ne<str,str>",
   ["&&str", "&&str"],
   "bool",
   .boolean,false,none⟩

def decl4 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,&str>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&&str"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl5 : Declaration :=
  ⟨"snarks::packed_pbs::canonical::classical::parameters",
   "snarks::packed_pbs::canonical::classical::parameters<pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&pcs::classical_profile::ProfileParameters<pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>"],
   "snarks::packed_pbs::canonical::Parameters<pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   .value,false,some "d46adb9cd05f2d77b37f1b10c873066f9c543ad04e6a5fc4a6c3fca82daa58b4"⟩

def decl6 : Declaration :=
  ⟨"snarks::packed_pbs::canonical::classical::wiring::validate_and_resolve_wired_statements",
   "snarks::packed_pbs::canonical::classical::wiring::validate_and_resolve_wired_statements<algebra::goldilocks::Goldilocks>",
   ["&snarks::packed_pbs::canonical::classical::WiredProgram<algebra::goldilocks::Goldilocks>", "&[(alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,algebra::goldilocks::Goldilocks)]", "usize"],
   "core::result::Result<alloc::vec::Vec<snarks::packed_pbs::Statement<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,snarks::packed_pbs::canonical::classical::wiring::WireError>",
   .result,false,some "5f521230033dd5fc3a86f1077a8beb87dc20b404da2c94c4502ad28d1d21d3a1"⟩

def decl7 : Declaration :=
  ⟨"snarks::packed_pbs::canonical::nand::nand_statements",
   "snarks::packed_pbs::canonical::nand::nand_statements<snarks::packed_pbs::Config,snarks::packed_pbs::Statement<algebra::goldilocks::Goldilocks>,snarks::packed_pbs::canonical::GeneralPbsStatement<algebra::goldilocks::Goldilocks>,snarks::packed_pbs::Error,fn snarks::packed_pbs::canonical::impl::from_nand<algebra::goldilocks::Goldilocks>>",
   ["&snarks::packed_pbs::Config", "&[snarks::packed_pbs::Statement<algebra::goldilocks::Goldilocks>]", "fn snarks::packed_pbs::canonical::impl::from_nand<algebra::goldilocks::Goldilocks>"],
   "core::result::Result<alloc::vec::Vec<snarks::packed_pbs::canonical::GeneralPbsStatement<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,snarks::packed_pbs::Error>",
   .result,false,some "e1509a0d29f221596eeda5237218e6bd62444bff0181539f58c2ab9d7a543597"⟩

def decl8 : Declaration :=
  ⟨"pcs::matrix_weighted::backend::CanonicalPcs::validate_values",
   "pcs::matrix_weighted::backend::CanonicalPcs::validate_values<pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>,algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash>",
   ["&pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[algebra::goldilocks::Goldilocks]"],
   "core::result::Result<(),pcs::whir::Error>",
   .result,true,some "7be80e59308fbbc9159619dad6945714873a9580079588863a10bb932a88abe3"⟩

def decl9 : Declaration :=
  ⟨"snarks::packed_pbs::impl::decomposition",
   "snarks::packed_pbs::impl::decomposition<algebra::goldilocks::Goldilocks>",
   ["&snarks::packed_pbs::Config"],
   "core::result::Result<snarks::packed_decomposition::Config,snarks::packed_pbs::Error>",
   .result,false,some "50a6e983a586b5101abaa2bf630c50f2222152d25275aa6ebae965464788132f"⟩

def decl10 : Declaration :=
  ⟨"snarks::packed_decomposition::impl::num_digits",
   "snarks::packed_decomposition::impl::num_digits<algebra::goldilocks::Goldilocks>",
   ["&snarks::packed_decomposition::Config"],
   "core::result::Result<usize,snarks::packed_decomposition::Error>",
   .result,false,some "754d448b9e480a9043e06db458cab84a7dc9c81bbb522e8be6240569d90eccf5"⟩

def decl11 : Declaration :=
  ⟨"snarks::packed_decomposition::impl::radix",
   "snarks::packed_decomposition::impl::radix",
   ["&snarks::packed_decomposition::Config"],
   "core::result::Result<usize,snarks::packed_decomposition::Error>",
   .result,false,some "c0723116fc0ebea37a6a3b53e8572d05dd835f4ae0d30dc0a5bc516d81ad8ccb"⟩

def decl12 : Declaration :=
  ⟨"snarks::packed_pbs::canonical::usize_to_field_pbs",
   "snarks::packed_pbs::canonical::usize_to_field_pbs<algebra::goldilocks::Goldilocks>",
   ["usize"],
   "algebra::goldilocks::Goldilocks",
   .value,false,some "d3095d42e3795a27b4d0523559db2b7944b34bd82cf4f6f65561f915c9f87946"⟩

def decl13 : Declaration :=
  ⟨"snarks::packed_pbs::canonical::statement",
   "snarks::packed_pbs::canonical::statement<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&snarks::packed_pbs::Statement<algebra::goldilocks::Goldilocks>"],
   "snarks::packed_pbs::canonical::PublicStatement<algebra::goldilocks::Goldilocks>",
   .value,false,some "804a9552b03303123a88d264d4a3507ae5c88ca826303baa72273d41773a3d09"⟩

def decl14 : Declaration :=
  ⟨"snarks::packed_pbs::canonical::impl::borrowed",
   "snarks::packed_pbs::canonical::impl::borrowed<algebra::goldilocks::Goldilocks>",
   ["&snarks::packed_pbs::canonical::PublicStatement<algebra::goldilocks::Goldilocks>"],
   "snarks::packed_pbs::Statement<algebra::goldilocks::Goldilocks>",
   .value,false,some "4778f916ed77251c057def78940d03ea2449a6925d38539f3d9dd2b98cfa8004"⟩

def decl15 : Declaration :=
  ⟨"snarks::packed_pbs::public_inputs",
   "snarks::packed_pbs::public_inputs<algebra::goldilocks::Goldilocks>",
   ["&snarks::packed_pbs::Config", "&snarks::packed_pbs::Statement<algebra::goldilocks::Goldilocks>"],
   "core::result::Result<(snarks::packed_monomial::Plan,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>),snarks::packed_pbs::Error>",
   .result,false,some "91eaa4b373f56c1545d2801c7f8088d4be4150037a2702a8157d55ea2cd9f6d1"⟩

def decl16 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(u32,usize,&snarks::packed_pbs::VerifierSetup<pcs::utils::hash::Digest512>,alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&snarks::packed_pbs::canonical::PublicStatement<algebra::goldilocks::Goldilocks>,&alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,&alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(u32,usize,&snarks::packed_pbs::VerifierSetup<pcs::utils::hash::Digest512>,alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&snarks::packed_pbs::canonical::PublicStatement<algebra::goldilocks::Goldilocks>,&alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,&alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl17 : Declaration :=
  ⟨"snarks::packed_pbs::canonical::shape",
   "snarks::packed_pbs::canonical::shape<algebra::goldilocks::Goldilocks>",
   ["usize", "usize", "usize"],
   "sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>",
   .value,false,some "b64704f445d1887a239519754ced036de9777a5482a515fd3c60b70bbb268405"⟩

def decl18 : Declaration :=
  ⟨"snarks::packed_decomposition::canonical::gkr::registry::digit_oracles",
   "snarks::packed_decomposition::canonical::gkr::registry::digit_oracles<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>]", "usize", "bool"],
   "(alloc::vec::Vec<snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>,alloc::alloc::Global>,alloc::vec::Vec<snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>,alloc::alloc::Global>)",
   .value,false,some "2869a38d121102865e5da641eb0f549ea9206ba8de81b26d63460285939262bb"⟩

def decl19 : Declaration :=
  ⟨"snarks::packed_accumulator::impl::new",
   "snarks::packed_accumulator::impl::new",
   ["usize", "usize"],
   "core::result::Result<snarks::packed_accumulator::Shape,snarks::packed_accumulator::Error>",
   .result,false,some "adc9514b09d67c9a7416de3e4e02fd033a190deef4efddcbc05b9568960a1a2a"⟩

def decl20 : Declaration :=
  ⟨"snarks::packed_pbs::canonical::build_role0_virtual_stage_claims",
   "snarks::packed_pbs::canonical::build_role0_virtual_stage_claims<algebra::goldilocks::Goldilocks>",
   ["usize", "usize", "usize", "usize", "bool", "(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>)", "(alloc::vec::Vec<usize,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>)", "((alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>)", "((alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>))"],
   "core::result::Result<alloc::vec::Vec<pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,snarks::packed_pbs::Error>",
   .result,false,some "a83e3361e93420e4bd07427d3a5f2da193545f69a4c3087bf73d51e63317c708"⟩

def decl21 : Declaration :=
  ⟨"pcs::matrix_weighted::whir::impl::deferred_witness_group",
   "pcs::matrix_weighted::whir::impl::deferred_witness_group<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>",
   ["&pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&pcs::matrix_weighted::whir::MultiRootProof<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>", "usize", "usize", "usize"],
   "bool",
   .boolean,false,some "b7058e7056f0dbbbe1b8190298b414226825939a0a6e318890d50e04eec7b402"⟩

def decl22 : Declaration :=
  ⟨"snarks::virtual_schedule::direct_roots",
   "snarks::virtual_schedule::direct_roots<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&[pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>]", "core::option::Option<&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>>", "&[snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>]", "&[pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>]"],
   "alloc::vec::Vec<&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>",
   .value,false,some "6cbb80a41b82c8d8a4fff3dac8eac310909f539e3cd83be70aee55b121e72c41"⟩

def decl23 : Declaration :=
  ⟨"snarks::virtual_schedule::checked",
   "snarks::virtual_schedule::checked<algebra::goldilocks::Goldilocks,pcs::utils::hash::Digest512>",
   ["usize", "usize", "usize", "usize", "usize", "bool", "bool", "bool", "usize", "&[&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>]", "&[pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>]", "&[pcs::whir::LiftRowLayout]"],
   "core::result::Result<(&[&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>],&[pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>],&[pcs::whir::LiftRowLayout]),()>",
   .result,false,some "8dcd512fbc773b37f712ccd1ca645a8c053048e788448387003cf4e48976bd59"⟩

def decl24 : Declaration :=
  ⟨"snarks::packed_pbs::canonical::handoff::collect_statements",
   "snarks::packed_pbs::canonical::handoff::collect_statements<pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>,snarks::packed_pbs::Statement<algebra::goldilocks::Goldilocks>,snarks::packed_pbs::canonical::PublicStatement<algebra::goldilocks::Goldilocks>,fn snarks::packed_pbs::canonical::statement<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>>",
   ["&pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[snarks::packed_pbs::Statement<algebra::goldilocks::Goldilocks>]", "fn snarks::packed_pbs::canonical::statement<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>"],
   "alloc::vec::Vec<snarks::packed_pbs::canonical::PublicStatement<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>",
   .value,false,some "8405050e23f146abbf555ce22936d9b2098f4bb62e734a860c35a5d59bfb10cf"⟩

def decl25 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(u32,u64,usize,&snarks::packed_pbs::VerifierSetup<pcs::utils::hash::Digest512>,alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&alloc::vec::Vec<snarks::packed_pbs::canonical::PublicStatement<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(u32,u64,usize,&snarks::packed_pbs::VerifierSetup<pcs::utils::hash::Digest512>,alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&alloc::vec::Vec<snarks::packed_pbs::canonical::PublicStatement<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl26 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl27 : Declaration :=
  ⟨"snarks::packed_pbs::canonical::rotation_tail",
   "snarks::packed_pbs::canonical::rotation_tail<algebra::goldilocks::Goldilocks>",
   ["usize", "usize", "usize", "usize", "bool", "alloc::vec::Vec<(((alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>),((alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>))),alloc::alloc::Global>"],
   "core::result::Result<alloc::vec::Vec<pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,snarks::packed_pbs::Error>",
   .result,false,some "cda3736ff5f590aee9204ce8ed4e4ff318e6b460ed56ecaa119deec07727f22d"⟩

def decl28 : Declaration :=
  ⟨"snarks::packed_pbs::canonical::handoff::batch_outputs",
   "snarks::packed_pbs::canonical::handoff::batch_outputs<algebra::goldilocks::Goldilocks>",
   ["alloc::vec::Vec<snarks::packed_pbs::canonical::PublicStatement<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>"],
   "(alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>)",
   .value,false,some "ac03bdd834766028d8819f082a826f0d0b6ee4c1142c4d45027b4f6956030e0e"⟩

def decl29 : Declaration :=
  ⟨"snarks::virtual_schedule::assemble",
   "snarks::virtual_schedule::assemble<algebra::goldilocks::Goldilocks>",
   ["usize", "bool", "usize", "usize", "usize", "usize", "alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>", "&[alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>]", "&[alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>]", "alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>", "&[alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>]", "alloc::vec::Vec<pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>", "alloc::vec::Vec<pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>"],
   "core::result::Result<alloc::vec::Vec<pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,()>",
   .result,false,some "fbd868e37116af6ccb97f5802abe6e7ab1bc8107d248157944e2ecc832188def"⟩

def decl30 : Declaration :=
  ⟨"snarks::virtual_schedule::batch_roots",
   "snarks::virtual_schedule::batch_roots<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["usize", "usize", "&[alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>]", "core::option::Option<&[pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>]>", "&[alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>]", "&[snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>]"],
   "core::result::Result<alloc::vec::Vec<&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,()>",
   .result,false,some "6b676acaa3fce73bfd6e115f50c17d81ab767bf1866b744ca07403a2d5269b98"⟩

def decl31 : Declaration :=
  ⟨"snarks::packed_pbs::canonical::handoff::collect_statements",
   "snarks::packed_pbs::canonical::handoff::collect_statements<pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>,snarks::packed_pbs::canonical::GeneralPbsStatement<algebra::goldilocks::Goldilocks>,snarks::packed_pbs::canonical::GeneralPbsStatement<algebra::goldilocks::Goldilocks>,fn snarks::packed_pbs::canonical::normalize_general_statement<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>>",
   ["&pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[snarks::packed_pbs::canonical::GeneralPbsStatement<algebra::goldilocks::Goldilocks>]", "fn snarks::packed_pbs::canonical::normalize_general_statement<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>"],
   "alloc::vec::Vec<snarks::packed_pbs::canonical::GeneralPbsStatement<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>",
   .value,false,some "8405050e23f146abbf555ce22936d9b2098f4bb62e734a860c35a5d59bfb10cf"⟩

def decl32 : Declaration :=
  ⟨"snarks::packed_pbs::canonical::prefix_inputs",
   "snarks::packed_pbs::canonical::prefix_inputs<algebra::goldilocks::Goldilocks>",
   ["&snarks::packed_pbs::Config", "&[snarks::packed_pbs::canonical::GeneralPbsStatement<algebra::goldilocks::Goldilocks>]"],
   "core::result::Result<(alloc::vec::Vec<snarks::packed_monomial::Plan,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>),snarks::packed_pbs::Error>",
   .result,false,some "f407a300a5d688528854eb7d46acaa63dd4476b6bf4d69d0823f5892cbbb3d25"⟩

def decl33 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(u32,u32,u64,&snarks::packed_pbs::VerifierSetup<pcs::utils::hash::Digest512>,alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&alloc::vec::Vec<snarks::packed_pbs::canonical::GeneralPbsStatement<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(u32,u32,u64,&snarks::packed_pbs::VerifierSetup<pcs::utils::hash::Digest512>,alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&alloc::vec::Vec<snarks::packed_pbs::canonical::GeneralPbsStatement<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl34 : Declaration :=
  ⟨"helper::transcript::impl::get_vec_challenge",
   "helper::transcript::impl::get_vec_challenge<algebra::goldilocks::Goldilocks>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "usize"],
   "alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>",
   .value,false,some "7c3d0faa9981cba34eaa41604395870bf031266bd20133d35abfa9ea0b200ead"⟩

def decl35 : Declaration :=
  ⟨"sumcheck::packed::challenge_pair",
   "sumcheck::packed::challenge_pair<algebra::goldilocks::Goldilocks>",
   ["&[algebra::goldilocks::Goldilocks]"],
   "core::result::Result<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,algebra::matrix_weighted::ShapeError>",
   .result,false,some "2fa8c33bb0876f3e3e6b97c3474546894f062d89b906e79642a5f21d0cddb885"⟩

def decl36 : Declaration :=
  ⟨"snarks::packed_pbs::canonical::prefix_checks::final_answers",
   "snarks::packed_pbs::canonical::prefix_checks::final_answers<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&snarks::packed_accumulator::Shape", "&pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]", "alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>", "algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>"],
   "core::result::Result<(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),snarks::packed_pbs::Error>",
   .result,false,some "f635983822944f3f497aa9bfc5d2c15021bbcd2830d7c38b834530c766c6436a"⟩

def decl37 : Declaration :=
  ⟨"snarks::packed_pbs::canonical::prefix_checks::stages",
   "snarks::packed_pbs::canonical::prefix_checks::stages<algebra::goldilocks::Goldilocks>",
   ["usize", "usize", "usize", "(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>)", "&[alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>]", "&[alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>]", "&[alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>]", "(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>)", "core::option::Option<pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>>"],
   "alloc::vec::Vec<pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>",
   .value,false,some "a94077628285dfc28d1f4d087287be8ed772ef2f6bbf27a269eebf3f856e133a"⟩

def decl38 : Declaration :=
  ⟨"snarks::packed_pbs::canonical::handoff::prefix_outputs",
   "snarks::packed_pbs::canonical::handoff::prefix_outputs<algebra::goldilocks::Goldilocks>",
   ["alloc::vec::Vec<snarks::packed_pbs::canonical::GeneralPbsStatement<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>"],
   "(alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>)",
   .value,false,some "be87f2b9d50cbb217e2f18aec3c38c26d2564860a671e7d3d301e4b02e5083ed"⟩

def decl39 : Declaration :=
  ⟨"snarks::packed_relation::canonical_shape",
   "snarks::packed_relation::canonical_shape<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>", "&pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>"],
   "sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>",
   .value,false,some "bc55f9dfaf46d44a7ad2b5decca9a9eac391dc6fc55842c928254096cde71ed7"⟩

def decl40 : Declaration :=
  ⟨"sumcheck::packed_zero::impl::check",
   "sumcheck::packed_zero::impl::check<algebra::goldilocks::Goldilocks>",
   ["&sumcheck::packed_zero::ZeroSubclaim<algebra::goldilocks::Goldilocks>", "&sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "core::result::Result<(),sumcheck::error::Error>",
   .result,true,some "0d15603c16a8dd7a771b314f7c3376cec1a7e71f6e8bca5e8b90c072438adf31"⟩

def decl41 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl42 : Declaration :=
  ⟨"snarks::packed_relation::single_claim",
   "snarks::packed_relation::single_claim<algebra::goldilocks::Goldilocks>",
   ["alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>)",
   .value,false,some "5ed15e011b944bf49021d7bc1a1ffa62108606a4190a9d4af852e8ad024c62be"⟩

def decl43 : Declaration :=
  ⟨"snarks::packed_accumulator::cmux_public",
   "snarks::packed_accumulator::cmux_public<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&[snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>;2]", "&[algebra::goldilocks::Goldilocks]", "&[algebra::goldilocks::Goldilocks]"],
   "(usize,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>)",
   .value,false,some "c22f598f38e3b29700bf06313e9dd2f533941f45af1b7b79ab23e75f0f123f24"⟩

def decl44 : Declaration :=
  ⟨"snarks::packed_accumulator::accepted_cmux",
   "snarks::packed_accumulator::accepted_cmux<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&snarks::packed_accumulator::Shape", "&(usize,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>)", "alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>", "&snarks::packed_accumulator::VirtualCmuxProof<algebra::goldilocks::Goldilocks>", "&[snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>;2]"],
   "core::result::Result<((alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>),snarks::packed_accumulator::Error>",
   .result,false,some "5fbfb2a9abebc74a2fc31b03dccd4103284584238383a19fb403580d8139de32"⟩

def decl45 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>;2])>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>;2])"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl46 : Declaration :=
  ⟨"snarks::packed_monomial::product_shape",
   "snarks::packed_monomial::product_shape<algebra::goldilocks::Goldilocks>",
   ["usize", "usize"],
   "sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>",
   .value,false,some "a0bbbce47fbf30a9c994bd471afe39dd43380d459caf19f45ef5776266ddfdeb"⟩

def decl47 : Declaration :=
  ⟨"snarks::packed_monomial::canonical::fused_terminal",
   "snarks::packed_monomial::canonical::fused_terminal<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&snarks::packed_monomial::Plan", "&pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "algebra::goldilocks::Goldilocks", "&[algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>]", "&snarks::packed_monomial::canonical::VirtualCmuxDeferredProof<algebra::goldilocks::Goldilocks>"],
   "core::result::Result<(alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,((alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>))),snarks::packed_monomial::Error>",
   .result,false,some "012cba33c4476c1b50a63380247c1dc9f2da2f5a6000a7b393e157cacb782d33"⟩

def decl48 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl49 : Declaration :=
  ⟨"snarks::packed_monomial::canonical::prefix::checked_groups",
   "snarks::packed_monomial::canonical::prefix::checked_groups<algebra::goldilocks::Goldilocks>",
   ["&snarks::packed_monomial::canonical::FusedPrefixMonomialProof<algebra::goldilocks::Goldilocks>", "usize", "usize", "usize", "usize"],
   "core::result::Result<(),snarks::packed_monomial::Error>",
   .result,true,some "c5c45d0b1a576fc287a57d771b8432e9ea01d9a6399e3e0ba71fbf4a29d4f9a1"⟩

def decl50 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(u64,u64,&[snarks::packed_monomial::Plan],pcs::utils::hash::Digest512)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(u64,u64,&[snarks::packed_monomial::Plan],pcs::utils::hash::Digest512)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl51 : Declaration :=
  ⟨"snarks::packed_monomial::canonical::prefix::terminal",
   "snarks::packed_monomial::canonical::prefix::terminal<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>>",
   ["&[snarks::packed_monomial::Plan]", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]", "&pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "algebra::goldilocks::Goldilocks", "&[algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>]", "&snarks::packed_monomial::canonical::FusedPrefixMonomialProof<algebra::goldilocks::Goldilocks>", "usize"],
   "core::result::Result<(alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>)),snarks::packed_monomial::Error>",
   .result,false,some "28aa4630ad8d9eb98b9b4e4ba328d45247bcf740faf29913db8494777b1675fe"⟩

def decl52 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl53 : Declaration :=
  ⟨"snarks::packed_decomposition::canonical::gkr::is_goldilocks_radix8",
   "snarks::packed_decomposition::canonical::gkr::is_goldilocks_radix8<algebra::goldilocks::Goldilocks>",
   ["&snarks::packed_decomposition::Config"],
   "bool",
   .boolean,false,some "d94c5a2b641612cddda760479d01de9c0af0b46776f33312835f5ceccedbdb0f"⟩

def decl54 : Declaration :=
  ⟨"snarks::packed_decomposition::canonical::gkr::virtual_borrow_count",
   "snarks::packed_decomposition::canonical::gkr::virtual_borrow_count",
   ["usize", "bool", "bool", "usize"],
   "bool",
   .boolean,false,some "fadc219b553086a28dc710aa710917b9d627cb955157d59835910430c10cfe9a"⟩

def decl55 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl56 : Declaration :=
  ⟨"snarks::packed_decomposition::canonical::gkr::registry::ordered_sources",
   "snarks::packed_decomposition::canonical::gkr::registry::ordered_sources<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&[snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>]", "&[snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>]", "&pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>]"],
   "alloc::vec::Vec<snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>,alloc::alloc::Global>",
   .value,false,some "794c0b9a5a867f7e7ebd4e0fb1efe351b657df9bf75a65c81a2167c2ef30b060"⟩

def decl57 : Declaration :=
  ⟨"snarks::packed_decomposition::canonical::gkr::registry::virtual_requests",
   "snarks::packed_decomposition::canonical::gkr::registry::virtual_requests<algebra::goldilocks::Goldilocks>",
   ["&snarks::packed_decomposition::Config", "bool", "bool"],
   "core::result::Result<(alloc::vec::Vec<snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::vec::Vec<core::option::Option<snarks::packed_extension_lookup::canonical::gkr::VirtualLinear<algebra::goldilocks::Goldilocks>>,alloc::alloc::Global>),snarks::packed_decomposition::Error>",
   .result,false,some "c92d91eaa8705128cb251d7e066a0177b1e17a29551f2ac8986b562183bb65cf"⟩

def decl58 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(u64,u64,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(u64,u64,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl59 : Declaration :=
  ⟨"snarks::packed_decomposition::impl::new",
   "snarks::packed_decomposition::impl::new<algebra::goldilocks::Goldilocks>",
   ["u32", "usize", "usize"],
   "core::result::Result<snarks::packed_decomposition::Config,snarks::packed_decomposition::Error>",
   .result,false,some "e36e3967b7cbc370fd365850f19598ed2b7202c62db5ec938fbf07a9a9213657"⟩

def decl60 : Declaration :=
  ⟨"snarks::packed_decomposition::canonical::gkr::projection::split_point",
   "snarks::packed_decomposition::canonical::gkr::projection::split_point<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "usize", "usize"],
   "(alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>)",
   .value,false,some "71b1fb9473ec1a700343e418a565181e5da959ffbd3e0458542903a12ff12cf4"⟩

def decl61 : Declaration :=
  ⟨"snarks::packed_extension::scalar_query",
   "snarks::packed_extension::scalar_query<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["usize", "usize", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]"],
   "core::result::Result<algebra::matrix_weighted::BroadcastQuery<algebra::goldilocks::Goldilocks>,algebra::matrix_weighted::ShapeError>",
   .result,false,some "cb356fb11d8293d4418895844779d0878941c1714726408e43130e4f58351efa"⟩

def decl62 : Declaration :=
  ⟨"snarks::packed_decomposition::canonical::gkr::projection::matches",
   "snarks::packed_decomposition::canonical::gkr::projection::matches<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&algebra::matrix_weighted::BroadcastQuery<algebra::goldilocks::Goldilocks>", "usize", "usize", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "&[alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>]", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "core::result::Result<bool,algebra::matrix_weighted::ShapeError>",
   .result,false,some "994c2d681348310cee303a7f70d0aa3625433db91beafd857483fa5f63d28cd0"⟩

def decl63 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl64 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(u64,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(u64,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl65 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::checked::endpoint",
   "snarks::packed_key_switch::canonical::protocol::checked::endpoint<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&snarks::packed_key_switch::canonical::protocol::Parameters<pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>", "&snarks::packed_key_switch::Config", "&[algebra::goldilocks::Goldilocks]", "&[algebra::goldilocks::Goldilocks]", "algebra::goldilocks::Goldilocks"],
   "core::result::Result<(alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,algebra::goldilocks::Goldilocks,algebra::matrix_weighted::PackedTable<algebra::goldilocks::Goldilocks>),snarks::packed_key_switch::Error>",
   .result,false,some "6e9f555504cd3a8c93bd6f90908be5996660234a69f013dcd196d265d513f1b0"⟩

def decl66 : Declaration :=
  ⟨"snarks::packed_key_switch::impl::digits",
   "snarks::packed_key_switch::impl::digits<algebra::goldilocks::Goldilocks>",
   ["&snarks::packed_key_switch::Config"],
   "core::result::Result<usize,snarks::packed_key_switch::Error>",
   .result,false,some "c1c824134073634dbfa2634d601c494d3bb69aa7f216086c45b6a4aaad25c989"⟩

def decl67 : Declaration :=
  ⟨"snarks::packed_key_switch::impl::decomposition",
   "snarks::packed_key_switch::impl::decomposition<algebra::goldilocks::Goldilocks>",
   ["&snarks::packed_key_switch::Config"],
   "core::result::Result<snarks::packed_decomposition::Config,snarks::packed_key_switch::Error>",
   .result,false,some "cca149f0f00e9abe528ab8f69ea9e39bb42b4a8e560a44001bf96e8bee31901b"⟩

def decl68 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::checked::known",
   "snarks::packed_key_switch::canonical::protocol::checked::known<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "u32", "&algebra::matrix_weighted::PackedTable<algebra::goldilocks::Goldilocks>", "&[algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>]", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "core::result::Result<(),snarks::packed_key_switch::Error>",
   .result,true,some "91b3d29412552723931326555fd7a27939697ec61292a88b346f065a7c53cfb8"⟩

def decl69 : Declaration :=
  ⟨"snarks::packed_key_switch::product_shape_dimensions",
   "snarks::packed_key_switch::product_shape_dimensions<algebra::goldilocks::Goldilocks>",
   ["usize", "usize", "usize"],
   "sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>",
   .value,false,some "e4f1c193993d67045afb8446312b2699b1483ccb2bee3c1c58476f604da748c0"⟩

def decl70 : Declaration :=
  ⟨"snarks::packed_key_switch::extraction_shape_dimensions",
   "snarks::packed_key_switch::extraction_shape_dimensions<algebra::goldilocks::Goldilocks>",
   ["usize", "usize"],
   "sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>",
   .value,false,some "4dafbc8bdec4dfbbdd384cdd20d9277f810eea77a075833157288f6f8776dd8a"⟩

def decl71 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::checked::factors",
   "snarks::packed_key_switch::canonical::protocol::checked::factors<algebra::goldilocks::Goldilocks>",
   ["&snarks::packed_key_switch::Config", "usize", "usize", "&[algebra::goldilocks::Goldilocks]", "&[algebra::goldilocks::Goldilocks]", "algebra::goldilocks::Goldilocks", "&[algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>]", "&[algebra::goldilocks::Goldilocks]"],
   "core::result::Result<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,snarks::packed_key_switch::Error>",
   .result,false,some "817eaeb853ad91c2f972dff19aaa34a544ac041663e8a896e6896bd1cf005839"⟩

def decl72 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::query_values",
   "snarks::packed_key_switch::canonical::protocol::query_values<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>>",
   ["alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>", "&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>"],
   "(alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>)",
   .value,false,some "c5f94861bc2ecf91c5993824aac5d2c2ef49a1cfb98374c89806e67154e238e7"⟩

def decl73 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::query_values",
   "snarks::packed_key_switch::canonical::protocol::query_values<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>>",
   ["alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>", "&alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>"],
   "(alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>)",
   .value,false,some "c5f94861bc2ecf91c5993824aac5d2c2ef49a1cfb98374c89806e67154e238e7"⟩

def decl74 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::build_role2_virtual_stage_claims",
   "snarks::packed_key_switch::canonical::protocol::build_role2_virtual_stage_claims<algebra::goldilocks::Goldilocks>",
   ["usize", "usize", "usize", "(alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>)", "(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>)", "(alloc::vec::Vec<usize,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>)", "(alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>)"],
   "core::result::Result<alloc::vec::Vec<pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,snarks::packed_key_switch::Error>",
   .result,false,some "5c5f3bb7b5936884660384f604c3832ab45ec529199797bfeb7c0d9f64250520"⟩

def decl75 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::checked::batch",
   "snarks::packed_key_switch::canonical::protocol::checked::batch<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&snarks::packed_key_switch::canonical::protocol::Parameters<pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>", "&snarks::packed_key_switch::Config", "&[&[algebra::goldilocks::Goldilocks]]", "&[&[algebra::goldilocks::Goldilocks]]", "&[algebra::goldilocks::Goldilocks]"],
   "core::result::Result<(alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::vec::Vec<algebra::matrix_weighted::PackedTable<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>),snarks::packed_key_switch::Error>",
   .result,false,some "6a12d0cc2976403b4b0382ace6442b67b567142e682622e33d0540e1635dedcf"⟩

def decl76 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(u64,&snarks::packed_key_switch::ExpectedKey<pcs::utils::hash::Digest512>,usize,alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(u64,&snarks::packed_key_switch::ExpectedKey<pcs::utils::hash::Digest512>,usize,alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl77 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::checked::all_known",
   "snarks::packed_key_switch::canonical::protocol::checked::all_known<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "u32", "&[algebra::matrix_weighted::PackedTable<algebra::goldilocks::Goldilocks>]", "&[alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>]", "&[alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>]"],
   "core::result::Result<(),snarks::packed_key_switch::Error>",
   .result,true,some "3ebc116c77a7c2d21196c6e4a4060fc45426e72b3839eb01f5094264512d51b1"⟩

def decl78 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::key_inputs",
   "snarks::packed_key_switch::canonical::protocol::key_inputs<algebra::goldilocks::Goldilocks>",
   ["usize", "usize", "alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>", "&[alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>]"],
   "alloc::vec::Vec<pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>",
   .value,false,some "db846e2b006048ca40355118326f5337b21879c336df84ea86d0bc5305580023"⟩

def decl79 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::key_outputs",
   "snarks::packed_key_switch::canonical::protocol::key_outputs<algebra::goldilocks::Goldilocks,()>",
   ["usize", "usize", "alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>", "&[snarks::packed_key_switch::canonical::protocol::Extraction<algebra::goldilocks::Goldilocks,()>]"],
   "alloc::vec::Vec<pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>",
   .value,false,some "d5b2aac7464146b32f9611d19830968bc5bf9609c4f55a85e9c6fd456acc19c4"⟩

def decl80 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::stacked_oracles",
   "snarks::packed_extension_lookup::canonical::mult_gkr::stacked_oracles<pcs::utils::hash::Digest512,snarks::packed_extension_lookup::canonical::mult_gkr::StackedVirtualPcs<pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>>",
   ["&snarks::packed_extension_lookup::canonical::mult_gkr::StackedVirtualPcs<pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>", "&[pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>]"],
   "alloc::vec::Vec<snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,snarks::packed_extension_lookup::canonical::mult_gkr::StackedVirtualPcs<pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>>,alloc::alloc::Global>",
   .value,false,some "65a53378c1ac4636333b3a1b5c13b925d42cb2c9d06ea2ea2186606093da0839"⟩

def decl81 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::canonical_requests",
   "snarks::packed_extension_lookup::canonical::mult_gkr::canonical_requests<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&[snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>]", "&pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>"],
   "core::result::Result<alloc::vec::Vec<snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,snarks::packed_extension_lookup::Error>",
   .result,false,some "fe11d27342b68b5354820d437db10240691c61412e3490f851e61e278fc5ad35"⟩

def decl82 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::used_slots",
   "snarks::packed_extension_lookup::canonical::mult_gkr::used_slots<algebra::goldilocks::Goldilocks>",
   ["usize", "&[snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>]", "&[core::option::Option<snarks::packed_extension_lookup::canonical::gkr::VirtualLinear<algebra::goldilocks::Goldilocks>>]"],
   "alloc::vec::Vec<bool,alloc::alloc::Global>",
   .value,false,some "658a6df5c7a808fc7109c2e3eea5b26bfadf9da8491f4232bc34b1a62f6dac61"⟩

def decl83 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,&[core::option::Option<snarks::packed_extension_lookup::canonical::gkr::VirtualLinear<algebra::goldilocks::Goldilocks>>]>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&&[core::option::Option<snarks::packed_extension_lookup::canonical::gkr::VirtualLinear<algebra::goldilocks::Goldilocks>>]"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl84 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::verifier::correct_totals",
   "snarks::packed_extension_lookup::canonical::mult_gkr::verifier::correct_totals<algebra::goldilocks::Goldilocks>",
   ["&[snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>]", "&[alloc::vec::Vec<u32,alloc::alloc::Global>]", "u64"],
   "bool",
   .boolean,false,some "6eaebecd7388882f8e9623df959cc487e1357b354d661b741f2f6fe0c8c53d67"⟩

def decl85 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(pcs::utils::hash::Digest512,&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>])>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(pcs::utils::hash::Digest512,&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>])"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl86 : Declaration :=
  ⟨"helper::transcript::impl::get_challenge",
   "helper::transcript::impl::get_challenge<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]"],
   "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>",
   .value,false,some "0baa4a38ea2630481244353b02b89149b123e9e0ec597e928da02f87d7c0b97b"⟩

def decl87 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::verifier::project_terminal",
   "snarks::packed_extension_lookup::canonical::mult_gkr::verifier::project_terminal<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&algebra::matrix_weighted::BroadcastQuery<algebra::goldilocks::Goldilocks>", "usize", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "core::result::Result<alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,algebra::matrix_weighted::ShapeError>",
   .result,false,some "7b072e881cf002f4b37c170ae8913d61f7656081425546d28c5c5902516ef000"⟩

def decl88 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::verifier::terminal",
   "snarks::packed_extension_lookup::canonical::mult_gkr::verifier::terminal<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&[snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>]", "&[core::option::Option<snarks::packed_extension_lookup::canonical::gkr::VirtualLinear<algebra::goldilocks::Goldilocks>>]", "&[(usize,snarks::packed_extension_lookup::canonical::mult_gkr::verifier::Coin<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>)]", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]"],
   "bool",
   .boolean,false,some "48c370916a82770ff49824392ad1789c8793fc51d8496eb01fdaed85e8409188"⟩

def decl89 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl90 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::selected_claims",
   "snarks::packed_extension_lookup::canonical::mult_gkr::selected_claims<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "alloc::vec::Vec<usize,alloc::alloc::Global>", "&[algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>]", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "core::result::Result<(alloc::vec::Vec<usize,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),snarks::packed_extension_lookup::Error>",
   .result,false,some "4d4d8a18c50581c0a01a6c949e1caeb0ced2b4d70221fa902c4c8a1f93747a1b"⟩

def decl91 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::canonical_requests",
   "snarks::packed_extension_lookup::canonical::mult_gkr::canonical_requests<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,snarks::packed_extension_lookup::canonical::mult_gkr::StackedVirtualPcs<pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>>",
   ["&[snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>]", "&snarks::packed_extension_lookup::canonical::mult_gkr::StackedVirtualPcs<pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>"],
   "core::result::Result<alloc::vec::Vec<snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,snarks::packed_extension_lookup::Error>",
   .result,false,some "fe11d27342b68b5354820d437db10240691c61412e3490f851e61e278fc5ad35"⟩

def decl92 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::impl::validate_values",
   "snarks::packed_extension_lookup::canonical::mult_gkr::impl::validate_values<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&snarks::packed_extension_lookup::canonical::mult_gkr::StackedVirtualPcs<pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>", "&[algebra::goldilocks::Goldilocks]"],
   "core::result::Result<(),snarks::packed_extension_lookup::Error>",
   .result,true,some "bf347001ab76bb8e6b0935052d50394cac775952d3cc3bb20f8b82440ff044fc"⟩

def decl93 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::selected_claims",
   "snarks::packed_extension_lookup::canonical::mult_gkr::selected_claims<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,snarks::packed_extension_lookup::canonical::mult_gkr::StackedVirtualPcs<pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>>",
   ["&snarks::packed_extension_lookup::canonical::mult_gkr::StackedVirtualPcs<pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>", "alloc::vec::Vec<usize,alloc::alloc::Global>", "&[algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>]", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "core::result::Result<(alloc::vec::Vec<usize,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),snarks::packed_extension_lookup::Error>",
   .result,false,some "4d4d8a18c50581c0a01a6c949e1caeb0ced2b4d70221fa902c4c8a1f93747a1b"⟩

def decl94 : Declaration :=
  ⟨"sumcheck::packed::impl::validate",
   "sumcheck::packed::impl::validate<algebra::goldilocks::Goldilocks>",
   ["&sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>"],
   "core::result::Result<usize,sumcheck::error::Error>",
   .result,false,some "c8c6713ee8fd2964ce2a38d7a80377fad03fd355758d735b493b74cbba5a3280"⟩

def decl95 : Declaration :=
  ⟨"sumcheck::packed::proof_dimensions",
   "sumcheck::packed::proof_dimensions<algebra::goldilocks::Goldilocks>",
   ["usize", "usize", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "bool",
   .boolean,false,some "6fc01dc07b665eb96dd10c39cad81b4c2504c32ab56dca6b470f312dd01ad887"⟩

def decl96 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl97 : Declaration :=
  ⟨"sumcheck::packed::round_values",
   "sumcheck::packed::round_values<algebra::goldilocks::Goldilocks>",
   ["&[algebra::goldilocks::Goldilocks]", "&[algebra::goldilocks::Goldilocks]"],
   "alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>",
   .value,false,some "d02e90e02ac33392327eb0ab8f51329d5e82df07ab32d16e2c9fab3fbd89760e"⟩

def decl98 : Declaration :=
  ⟨"algebra::goldilocks::impl::eq",
   "algebra::goldilocks::impl::eq",
   ["&algebra::goldilocks::Goldilocks", "&algebra::goldilocks::Goldilocks"],
   "bool",
   .boolean,false,none⟩

def decl99 : Declaration :=
  ⟨"sumcheck::packed_zero::check_first",
   "sumcheck::packed_zero::check_first<algebra::goldilocks::Goldilocks>",
   ["&sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>", "usize", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "core::result::Result<(),sumcheck::error::Error>",
   .result,true,some "f0dbac95b8c8fd37fd49485f1b19dd11e5771b2444eda4d4d3e4b0e7ca629a43"⟩

def decl100 : Declaration :=
  ⟨"sumcheck::packed_zero::evaluate_public_equality",
   "sumcheck::packed_zero::evaluate_public_equality<algebra::goldilocks::Goldilocks>",
   ["usize", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]", "&[algebra::goldilocks::Goldilocks]", "&[algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>]"],
   "alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>",
   .value,false,some "ebeefa986c618dd72c39e4c423542a8e2fb4fb19b7fb4399bb8e1e6d44c53000"⟩

def decl101 : Declaration :=
  ⟨"pcs::matrix_weighted::whir::batchfold::verify_opening_sizes",
   "pcs::matrix_weighted::whir::batchfold::verify_opening_sizes<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&[alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>]", "&[pcs::whir::LiftRowLayout]"],
   "core::result::Result<(),pcs::whir::Error>",
   .result,true,some "310bab6c14931eeef6c7c94a3d7aacedcad489be0a0682e1462803ea4488602a"⟩

def decl102 : Declaration :=
  ⟨"pcs::matrix_weighted::whir::batchfold::statement",
   "pcs::matrix_weighted::whir::batchfold::statement<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&[pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>]", "&[pcs::whir::LiftRowLayout]", "&[alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>]", "usize", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>"],
   "(alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::whir::batchfold::Term<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>,alloc::alloc::Global>,alloc::alloc::Global>,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>)",
   .value,false,some "0e650b9a511405ce685b5c3711a37cd49177e42e21359c3dfd56a2bf4a005325"⟩

def decl103 : Declaration :=
  ⟨"pcs::matrix_weighted::whir::batchfold::sparse_terminal",
   "pcs::matrix_weighted::whir::batchfold::sparse_terminal<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&[alloc::vec::Vec<pcs::matrix_weighted::whir::batchfold::Term<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>,alloc::alloc::Global>]", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "bool", "&[alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>]", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]"],
   "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>",
   .value,false,some "b5bdd62b6cbedf7ddbeb756af0ff4d7eb754702331eb9053822ba4a1185b2d2f"⟩

def decl104 : Declaration :=
  ⟨"core::cmp::PartialEq::ne<GoldilocksExtension6>",
   "core::cmp::PartialEq::ne<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>", "&algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>"],
   "bool",
   .boolean,false,none⟩

def decl105 : Declaration :=
  ⟨"pcs::matrix_weighted::whir::batchfold::plain_statement",
   "pcs::matrix_weighted::whir::batchfold::plain_statement<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&[pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>]", "&[alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>]", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>", "usize"],
   "(alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::whir::batchfold::Term<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>,alloc::alloc::Global>,alloc::alloc::Global>,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>)",
   .value,false,some "09e9598511d4a1ede82c31e0362ab5a7c788224be1702d901929cb66070c94f0"⟩

def decl106 : Declaration :=
  ⟨"pcs::whir::lift_row_layout",
   "pcs::whir::lift_row_layout<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&[alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>]", "&[alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>]", "&[alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>]", "usize"],
   "core::result::Result<(alloc::vec::Vec<usize,alloc::alloc::Global>,alloc::vec::Vec<usize,alloc::alloc::Global>,usize),pcs::whir::Error>",
   .result,false,some "2386e87f61e9c65d67f30ecab2de98e3ead5409a060c30ca5b8bb4598635747b"⟩

def decl107 : Declaration :=
  ⟨"pcs::whir::resolve_lift_groups",
   "pcs::whir::resolve_lift_groups<pcs::utils::hash::Digest512>",
   ["&[pcs::utils::hash::Digest512]", "&[u32]", "&[u32]"],
   "core::result::Result<alloc::vec::Vec<(pcs::utils::hash::Digest512,alloc::vec::Vec<usize,alloc::alloc::Global>),alloc::alloc::Global>,pcs::whir::Error>",
   .result,false,some "db3bec7e3f4eaddd465f8a5dd2d193381334c84b4d61b47c1f610ca273bd7f06"⟩

def decl108 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(pcs::utils::hash::Digest512,&alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&alloc::vec::Vec<u32,alloc::alloc::Global>,&alloc::vec::Vec<u32,alloc::alloc::Global>,&[alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>])>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(pcs::utils::hash::Digest512,&alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&alloc::vec::Vec<u32,alloc::alloc::Global>,&alloc::vec::Vec<u32,alloc::alloc::Global>,&[alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>])"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl109 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::vec::Vec<alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,alloc::alloc::Global>>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&alloc::vec::Vec<alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,alloc::alloc::Global>"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl110 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(&alloc::vec::Vec<alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(&alloc::vec::Vec<alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl111 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl112 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl113 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(pcs::utils::hash::Digest512,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>)>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(pcs::utils::hash::Digest512,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl114 : Declaration :=
  ⟨"pcs::whir::lift_claim",
   "pcs::whir::lift_claim<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512,pcs::whir::lift_verify_multi_root_inner::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::verify::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>>",
   ["&[alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>]", "&[alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>]", "&[alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>]", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>", "&core::option::Option<pcs::whir::LiftZkOpening<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>>", "core::option::Option<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[alloc::vec::Vec<alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,alloc::alloc::Global>]", "pcs::whir::lift_verify_multi_root_inner::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::verify::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>"],
   "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>",
   .value,false,some "dcca8710b86c1035c5d9b5b7e9fadcc969149eea3fbceb5ac7e95269fbf30256"⟩

def decl115 : Declaration :=
  ⟨"pcs::whir::whir_start",
   "pcs::whir::whir_start<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["(alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>)", "usize", "usize"],
   "pcs::whir::WhirState<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   .value,false,some "94080bb8d13f3cc6ab57726b48b7b068ecbd98ef0eaae3bb2591f6dea190bee5"⟩

def decl116 : Declaration :=
  ⟨"pcs::whir::ranked_queries",
   "pcs::whir::ranked_queries",
   ["&[usize]"],
   "(alloc::vec::Vec<usize,alloc::alloc::Global>,alloc::vec::Vec<usize,alloc::alloc::Global>)",
   .value,false,some "b66f80a71a8135e4f35489e3f669359824c908a8bc8678eff53576d16362048e"⟩

def decl117 : Declaration :=
  ⟨"rayon::iter::ParallelIterator::try_for_each",
   "rayon::iter::ParallelIterator::try_for_each<rayon::iter::enumerate::Enumerate<rayon::slice::Iter<(pcs::utils::hash::Digest512,alloc::vec::Vec<usize,alloc::alloc::Global>)>>,pcs::whir::lift_verify_multi_root_inner::closure#2<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::verify::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>,core::result::Result<(),pcs::whir::Error>>",
   ["rayon::iter::enumerate::Enumerate<rayon::slice::Iter<(pcs::utils::hash::Digest512,alloc::vec::Vec<usize,alloc::alloc::Global>)>>", "pcs::whir::lift_verify_multi_root_inner::closure#2<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::verify::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>"],
   "core::result::Result<(),pcs::whir::Error>",
   .result,true,none⟩

def decl118 : Declaration :=
  ⟨"pcs::whir::whir_final_cosets",
   "pcs::whir::whir_final_cosets<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&[alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>]", "&[usize]", "usize", "usize", "algebra::goldilocks::Goldilocks", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "usize"],
   "bool",
   .boolean,false,some "9ca4bded8090b19d2a741ba586938b0efaf91a2d4b0930a01f176820eba7a1b7"⟩

def decl119 : Declaration :=
  ⟨"pcs::whir::whir_lift_total",
   "pcs::whir::whir_lift_total<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&pcs::whir::WhirState<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "usize", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>", "usize", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]"],
   "bool",
   .boolean,false,some "6c3ec3674f2e2435cacb304e6e6cc475a620d582e1df58ea4e6aaf2ef3daff8c"⟩

def decl120 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(&alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,&alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(&alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,&alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl121 : Declaration :=
  ⟨"pcs::whir::verify_batch_tail_eval",
   "pcs::whir::verify_batch_tail_eval<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "&[algebra::goldilocks::Goldilocks]", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>"],
   "core::result::Result<(),pcs::whir::Error>",
   .result,true,some "2a167a872cb4a0962013ba9574de352ab50588c4ddb758d484a469d5176a78f2"⟩

def decl122 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(pcs::utils::hash::Digest512,&alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&alloc::vec::Vec<u32,alloc::alloc::Global>,&alloc::vec::Vec<u32,alloc::alloc::Global>,&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>])>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(pcs::utils::hash::Digest512,&alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&alloc::vec::Vec<u32,alloc::alloc::Global>,&alloc::vec::Vec<u32,alloc::alloc::Global>,&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>])"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl123 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(pcs::utils::hash::Digest512,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>)>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(pcs::utils::hash::Digest512,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl124 : Declaration :=
  ⟨"pcs::whir::shared_claim",
   "pcs::whir::shared_claim<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>",
   ["&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>", "&core::option::Option<pcs::whir::SharedZkMaskOpening<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>>", "core::option::Option<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>"],
   "(alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>)",
   .value,false,some "1d3325a01392434aae31b1020d8fcee80f29c661b07a068c9b7b4c4902d3a3d4"⟩

def decl125 : Declaration :=
  ⟨"pcs::whir::whir_plain_total",
   "pcs::whir::whir_plain_total<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&pcs::whir::WhirState<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "usize", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]"],
   "bool",
   .boolean,false,some "d1b2266ef9bc7a550f3d3c281625ee22f06a0459271f260754c3916d4c10d529"⟩

def decl126 : Declaration :=
  ⟨"pcs::whir::lift_claim",
   "pcs::whir::lift_claim<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512,pcs::whir::lift_verify_multi_root_inner::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::impl::verify_deferred_multi_root_inner::closure#9<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>>",
   ["&[alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>]", "&[alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>]", "&[alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>]", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>", "&core::option::Option<pcs::whir::LiftZkOpening<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>>", "core::option::Option<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[alloc::vec::Vec<alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,alloc::alloc::Global>]", "pcs::whir::lift_verify_multi_root_inner::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::impl::verify_deferred_multi_root_inner::closure#9<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>"],
   "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>",
   .value,false,some "dcca8710b86c1035c5d9b5b7e9fadcc969149eea3fbceb5ac7e95269fbf30256"⟩

def decl127 : Declaration :=
  ⟨"rayon::iter::ParallelIterator::try_for_each",
   "rayon::iter::ParallelIterator::try_for_each<rayon::iter::enumerate::Enumerate<rayon::slice::Iter<(pcs::utils::hash::Digest512,alloc::vec::Vec<usize,alloc::alloc::Global>)>>,pcs::whir::lift_verify_multi_root_inner::closure#2<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::impl::verify_deferred_multi_root_inner::closure#9<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>,core::result::Result<(),pcs::whir::Error>>",
   ["rayon::iter::enumerate::Enumerate<rayon::slice::Iter<(pcs::utils::hash::Digest512,alloc::vec::Vec<usize,alloc::alloc::Global>)>>", "pcs::whir::lift_verify_multi_root_inner::closure#2<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::impl::verify_deferred_multi_root_inner::closure#9<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>"],
   "core::result::Result<(),pcs::whir::Error>",
   .result,true,none⟩

def decl128 : Declaration :=
  ⟨"pcs::matrix_weighted::whir::deferred::commitments",
   "pcs::matrix_weighted::whir::deferred::commitments<pcs::utils::hash::Digest512>",
   ["&[&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>]"],
   "(alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,alloc::vec::Vec<pcs::whir::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>)",
   .value,false,some "93acbcbd914ccf69ade341f726808960f131482e81e10988ddf9bdbdee072d28"⟩

def decl129 : Declaration :=
  ⟨"pcs::matrix_weighted::whir::impl::canonical_stage_queries",
   "pcs::matrix_weighted::whir::impl::canonical_stage_queries<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>]"],
   "core::result::Result<alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>,pcs::whir::Error>",
   .result,false,some "8b4222432ca79a1f4c4850d27b0d0e4abdffced194b0d1e09d758b50897f741c"⟩

def decl130 : Declaration :=
  ⟨"pcs::matrix_weighted::whir::map_queries",
   "pcs::matrix_weighted::whir::map_queries<pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>,alloc::vec::Vec<core::option::Option<usize>,alloc::alloc::Global>,pcs::whir::Error,pcs::matrix_weighted::whir::impl::verify_deferred_multi_root_inner::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>",
   ["&[pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>]", "pcs::matrix_weighted::whir::impl::verify_deferred_multi_root_inner::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>"],
   "core::result::Result<alloc::vec::Vec<alloc::vec::Vec<core::option::Option<usize>,alloc::alloc::Global>,alloc::alloc::Global>,pcs::whir::Error>",
   .result,false,some "61e396fd07a83ed1a572bb33a57e9f40fa577fc79e1aeb812c0ab9df9fd13740"⟩

def decl131 : Declaration :=
  ⟨"pcs::matrix_weighted::whir::deferred::registered_values",
   "pcs::matrix_weighted::whir::deferred::registered_values<algebra::goldilocks::Goldilocks>",
   ["&[pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>]", "&[alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>]", "usize"],
   "core::result::Result<alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>,pcs::whir::Error>",
   .result,false,some "35e69664a3f85dec3ec60f7709ecd8166727cacdcacd687671eaeb3197d2030e"⟩

def decl132 : Declaration :=
  ⟨"pcs::matrix_weighted::whir::deferred::index_sets",
   "pcs::matrix_weighted::whir::deferred::index_sets<algebra::goldilocks::Goldilocks>",
   ["&[pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>]"],
   "alloc::vec::Vec<&[usize],alloc::alloc::Global>",
   .value,false,some "70060dc83126fc5e7ae4ebfbe4355cacfea0c1ecf0ba332268e24cdf973dc42f"⟩

def decl133 : Declaration :=
  ⟨"pcs::matrix_weighted::whir::deferred_lift_layouts",
   "pcs::matrix_weighted::whir::deferred_lift_layouts<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>>",
   ["core::option::Option<&[pcs::whir::LiftRowLayout]>", "usize", "usize", "&[alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>]", "usize"],
   "core::result::Result<alloc::borrow::Cow<[pcs::whir::LiftRowLayout]>,pcs::whir::Error>",
   .result,false,some "0813a373c504b27a5937ed980faf959722a72036bd8f3eedfaa2b0070c4eeb4c"⟩

def decl134 : Declaration :=
  ⟨"pcs::matrix_weighted::whir::deferred::physical_rows",
   "pcs::matrix_weighted::whir::deferred::physical_rows<algebra::goldilocks::Goldilocks>",
   ["&[pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>]", "&[pcs::whir::LiftRowLayout]", "&[alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>]", "usize", "usize", "usize", "&[alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>]", "&[alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>]"],
   "core::result::Result<alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>,pcs::whir::Error>",
   .result,false,some "10f849d436a9aefbcffd1e295b2bd147f6777f14b580957fa6f107ce41e3a434"⟩

def decl135 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::vec::Vec<core::option::Option<u64>,alloc::alloc::Global>>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&alloc::vec::Vec<core::option::Option<u64>,alloc::alloc::Global>"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl136 : Declaration :=
  ⟨"helper::transcript::impl::is_classical",
   "helper::transcript::impl::is_classical<algebra::goldilocks::Goldilocks>",
   ["&helper::transcript::Transcript<algebra::goldilocks::Goldilocks>"],
   "bool",
   .boolean,false,some "ad80383c7f95f33855505129ce759e01adae49731f0be9eb05dd4b6834fdd855"⟩

def decl137 : Declaration :=
  ⟨"helper::transcript::impl::finish_classical_child",
   "helper::transcript::impl::finish_classical_child<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>"],
   "core::result::Result<(),&str>",
   .result,true,some "67d4ae2ce3309f40397068b6e45037a9ae26267e651a41104ea89b9b078fb046"⟩

def decl138 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(u64,pcs::utils::hash::Digest512)>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(u64,pcs::utils::hash::Digest512)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl139 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(u64,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>)>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(u64,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl140 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(u64,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,&alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(u64,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,&alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl141 : Declaration :=
  ⟨"pcs::whir::whir_replies",
   "pcs::whir::whir_replies<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512,pcs::whir::SharedZkMaskOpening<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>,pcs::whir::verify_shared_multi_root_inner::closure#1::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::verify_plain::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>>",
   ["usize", "&pcs::whir::RoundTables<algebra::goldilocks::Goldilocks,pcs::utils::hash::Digest512>", "&core::option::Option<pcs::whir::SharedZkMaskOpening<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>>", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "&[usize]", "&core::option::Option<pcs::whir::LiftExtMultiOpening<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>>", "usize", "algebra::goldilocks::Goldilocks", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "pcs::whir::verify_shared_multi_root_inner::closure#1::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::verify_plain::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>"],
   "alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>",
   .value,false,some "7f49f0af20bae4acd96af20289593526ae72f9555075e0eab167db29fac8c28f"⟩

def decl142 : Declaration :=
  ⟨"pcs::whir::whir_shift",
   "pcs::whir::whir_shift<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&pcs::whir::WhirState<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>", "&[usize]", "&[usize]", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "algebra::goldilocks::Goldilocks", "usize", "usize", "usize", "usize", "usize", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]"],
   "(algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::whir::ShiftConstraint<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>)",
   .value,false,some "19cd22af02c0590b9a5c938b60a68ccb5ed741779e92a0742fcf351cf60a800a"⟩

def decl143 : Declaration :=
  ⟨"pcs::whir::whir_next",
   "pcs::whir::whir_next<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["pcs::whir::WhirState<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "pcs::whir::ShiftConstraint<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "((alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>),alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>)"],
   "pcs::whir::WhirState<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   .value,false,some "ad0b3359c1a2601537beb2339307e1a1e3d3bc657037eca04a0ae0ac4a6720d1"⟩

def decl144 : Declaration :=
  ⟨"pcs::whir::whir_replies",
   "pcs::whir::whir_replies<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512,pcs::whir::LiftZkOpening<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>,pcs::whir::lift_verify_multi_root_inner::closure#1::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::verify::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>>",
   ["usize", "&pcs::whir::RoundTables<algebra::goldilocks::Goldilocks,pcs::utils::hash::Digest512>", "&core::option::Option<pcs::whir::LiftZkOpening<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>>", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "&[usize]", "&core::option::Option<pcs::whir::LiftExtMultiOpening<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>>", "usize", "algebra::goldilocks::Goldilocks", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "pcs::whir::lift_verify_multi_root_inner::closure#1::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::verify::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>"],
   "alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>",
   .value,false,some "7f49f0af20bae4acd96af20289593526ae72f9555075e0eab167db29fac8c28f"⟩

def decl145 : Declaration :=
  ⟨"core::slice::impl::len",
   "core::slice::impl::len<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]"],
   "usize",
   .value,false,none⟩

def decl146 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(u64,u64,&alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(u64,u64,&alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl147 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(u64,u64,&pcs::whir::SumcheckPoly<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>)>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(u64,u64,&pcs::whir::SumcheckPoly<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl148 : Declaration :=
  ⟨"pcs::whir::whir_replies",
   "pcs::whir::whir_replies<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512,pcs::whir::LiftZkOpening<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>,pcs::whir::lift_verify_multi_root_inner::closure#1::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::impl::verify_deferred_multi_root_inner::closure#9<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>>",
   ["usize", "&pcs::whir::RoundTables<algebra::goldilocks::Goldilocks,pcs::utils::hash::Digest512>", "&core::option::Option<pcs::whir::LiftZkOpening<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>>", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "&[usize]", "&core::option::Option<pcs::whir::LiftExtMultiOpening<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>>", "usize", "algebra::goldilocks::Goldilocks", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "pcs::whir::lift_verify_multi_root_inner::closure#1::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::impl::verify_deferred_multi_root_inner::closure#9<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>"],
   "alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>",
   .value,false,some "7f49f0af20bae4acd96af20289593526ae72f9555075e0eab167db29fac8c28f"⟩

def decl149 : Declaration :=
  ⟨"pcs::whir::whir_replies",
   "pcs::whir::whir_replies<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512,pcs::whir::SharedZkMaskOpening<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>,pcs::whir::verify_shared_multi_root_inner::closure#1::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::impl::verify_deferred_multi_root_inner::closure#4<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>>",
   ["usize", "&pcs::whir::RoundTables<algebra::goldilocks::Goldilocks,pcs::utils::hash::Digest512>", "&core::option::Option<pcs::whir::SharedZkMaskOpening<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>>", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "&[usize]", "&core::option::Option<pcs::whir::LiftExtMultiOpening<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>>", "usize", "algebra::goldilocks::Goldilocks", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "pcs::whir::verify_shared_multi_root_inner::closure#1::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::impl::verify_deferred_multi_root_inner::closure#4<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>"],
   "alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>",
   .value,false,some "7f49f0af20bae4acd96af20289593526ae72f9555075e0eab167db29fac8c28f"⟩

def decl150 : Declaration :=
  ⟨"pcs::utils::hash::Hash::new",
   "pcs::utils::hash::Hash::new<pcs::utils::hash::Shake256Hash>",
   [],
   "pcs::utils::hash::Shake256Hash",
   .value,false,some "7c4c5d09ed8053e5a87e91fed6082de67e18a98bfebdb38cb89b74f82eb70c82"⟩

def decl151 : Declaration :=
  ⟨"pcs::utils::hash::Hash::new<Blake3Hash>",
   "pcs::utils::hash::Hash::new<pcs::utils::hash::Blake3Hash>",
   [],
   "pcs::utils::hash::Blake3Hash",
   .value,false,some "7c4c5d09ed8053e5a87e91fed6082de67e18a98bfebdb38cb89b74f82eb70c82"⟩

def decl152 : Declaration :=
  ⟨"digest::digest::impl::digest",
   "digest::digest::impl::digest<digest::core_api::wrapper::CoreWrapper<digest::core_api::ct_variable::CtVariableCoreWrapper<sha2::core_api::Sha512VarCore,typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UTerm,typenum::bit::B1>,typenum::bit::B0>,typenum::bit::B0>,typenum::bit::B0>,typenum::bit::B0>,typenum::bit::B0>,typenum::bit::B0>,sha2::OidSha512>>,alloc::vec::Vec<u8,alloc::alloc::Global>>",
   ["alloc::vec::Vec<u8,alloc::alloc::Global>"],
   "generic_array::GenericArray<u8,typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UTerm,typenum::bit::B1>,typenum::bit::B0>,typenum::bit::B0>,typenum::bit::B0>,typenum::bit::B0>,typenum::bit::B0>,typenum::bit::B0>>",
   .value,false,none⟩

def decl153 : Declaration :=
  ⟨"pcs::utils::hash::impl::update_hash_value",
   "pcs::utils::hash::impl::update_hash_value",
   ["&mut pcs::utils::hash::Shake256Hash", "&[u8]"],
   "()",
   .value,true,some "c5b6cabd79efb9ceb4828c35f5d7fc59451241922ff336de7b98eea31b52054f"⟩

def decl154 : Declaration :=
  ⟨"pcs::utils::hash::impl::update_hash_value<Blake3Hash>",
   "pcs::utils::hash::impl::update_hash_value",
   ["&mut pcs::utils::hash::Blake3Hash", "&[u8]"],
   "()",
   .value,true,some "d5d229dca9d375f987e3242a284cf32c7feaa0ea8b1857c57ff5e2a472e7bf21"⟩

def decl155 : Declaration :=
  ⟨"pcs::utils::hash::impl::output_reset",
   "pcs::utils::hash::impl::output_reset",
   ["&mut pcs::utils::hash::Shake256Hash"],
   "pcs::utils::hash::Digest512",
   .value,false,some "7fe442bd0722a70033b9b5f22cc88d3dc6df21ca8355c8e4b1462e022e784a50"⟩

def decl156 : Declaration :=
  ⟨"pcs::utils::hash::impl::output_reset<Blake3Hash>",
   "pcs::utils::hash::impl::output_reset",
   ["&mut pcs::utils::hash::Blake3Hash"],
   "pcs::utils::hash::Digest512",
   .value,false,some "4ed91ff4b5e4449d9acd58bf269b92272e8076752c0656f2b57edffdf78e98b2"⟩

def decl157 : Declaration :=
  ⟨"helper::transcript::impl::new_classical_atomic_columns",
   "helper::transcript::impl::new_classical_atomic_columns<algebra::goldilocks::Goldilocks>",
   ["&[u8;64]"],
   "helper::transcript::Transcript<algebra::goldilocks::Goldilocks>",
   .value,false,some "61e918012cdf1f7bf69fa68b14ff6720d4286e0966fe9450fce61930e3645a32"⟩

def decl158 : Declaration :=
  ⟨"helper::transcript::impl::new_classical_atomic_zerocheck",
   "helper::transcript::impl::new_classical_atomic_zerocheck<algebra::goldilocks::Goldilocks>",
   ["&[u8;64]"],
   "helper::transcript::Transcript<algebra::goldilocks::Goldilocks>",
   .value,false,some "7654a38cd64c46bb0a01a9234ba05e7634865080be49e6ef7471ca5b608e0334"⟩

def decl159 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,pcs::classical_profile::ClassicalProfile>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&pcs::classical_profile::ClassicalProfile"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl160 : Declaration :=
  ⟨"helper::transcript::impl::new_classical_atomic_phases",
   "helper::transcript::impl::new_classical_atomic_phases<algebra::goldilocks::Goldilocks>",
   ["&[u8;64]"],
   "helper::transcript::Transcript<algebra::goldilocks::Goldilocks>",
   .value,false,some "6cb8ed76c6b3efbf6dee201a32fb103d8ccb0e539195d57dd0b867f73337cf79"⟩

def decl161 : Declaration :=
  ⟨"helper::transcript::impl::new_classical_atomic_ntt",
   "helper::transcript::impl::new_classical_atomic_ntt<algebra::goldilocks::Goldilocks>",
   ["&[u8;64]"],
   "helper::transcript::Transcript<algebra::goldilocks::Goldilocks>",
   .value,false,some "b351f793eda890cdeae2bddda9b6911f4dcb8cf52fddc55f89e5f28c1f5b3bab"⟩

def decl162 : Declaration :=
  ⟨"helper::transcript::impl::new_classical",
   "helper::transcript::impl::new_classical<algebra::goldilocks::Goldilocks>",
   ["&[u8;64]"],
   "helper::transcript::Transcript<algebra::goldilocks::Goldilocks>",
   .value,false,some "d6255d62ab887999a28d75f4e5824227947b7fb58f05a677715d41ad33cb5a0f"⟩

def decl163 : Declaration :=
  ⟨"snarks::packed_oracle::key_columns",
   "snarks::packed_oracle::key_columns<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>",
   ["&pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>]"],
   "alloc::vec::Vec<snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::Parameters<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>>,alloc::alloc::Global>",
   .value,false,some "14434eafbe8c71fbe6869515e02dfb23f641103c36b98208aa0cfe765e081604"⟩

def decl164 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&snarks::packed_decomposition::Config,alloc::string::String,usize,pcs::utils::hash::Digest512,pcs::utils::hash::Digest512,alloc::vec::Vec<(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&snarks::packed_decomposition::Config,alloc::string::String,usize,pcs::utils::hash::Digest512,pcs::utils::hash::Digest512,alloc::vec::Vec<(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl165 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&[u8],&snarks::packed_accumulator::Shape,&[algebra::goldilocks::Goldilocks],&[algebra::goldilocks::Goldilocks],[(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>);2])>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&[u8],&snarks::packed_accumulator::Shape,&[algebra::goldilocks::Goldilocks],&[algebra::goldilocks::Goldilocks],[(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>);2])"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl166 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&snarks::packed_monomial::Plan,algebra::goldilocks::Goldilocks,algebra::goldilocks::Goldilocks,pcs::utils::hash::Digest512,(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::vec::Vec<(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::alloc::Global>,alloc::vec::Vec<(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&snarks::packed_monomial::Plan,algebra::goldilocks::Goldilocks,algebra::goldilocks::Goldilocks,pcs::utils::hash::Digest512,(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::vec::Vec<(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::alloc::Global>,alloc::vec::Vec<(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl167 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>,alloc::vec::Vec<&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>,alloc::vec::Vec<&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl168 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>,alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,alloc::vec::Vec<&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>,alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,alloc::vec::Vec<&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl169 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&snarks::packed_key_switch::ExpectedKey<pcs::utils::hash::Digest512>,usize,alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&[algebra::goldilocks::Goldilocks],&[algebra::goldilocks::Goldilocks],algebra::goldilocks::Goldilocks,&[pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>])>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&snarks::packed_key_switch::ExpectedKey<pcs::utils::hash::Digest512>,usize,alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&[algebra::goldilocks::Goldilocks],&[algebra::goldilocks::Goldilocks],algebra::goldilocks::Goldilocks,&[pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>])"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl170 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(pcs::utils::hash::Digest512,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(pcs::utils::hash::Digest512,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl171 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,&[snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>]>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&&[snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>]"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl172 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,&[alloc::vec::Vec<u32,alloc::alloc::Global>]>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&&[alloc::vec::Vec<u32,alloc::alloc::Global>]"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl173 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,usize>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&usize"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl174 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,&[[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>;2]]>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&&[[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>;2]]"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl175 : Declaration :=
  ⟨"helper::transcript::impl::get_challenge_bytes",
   "helper::transcript::impl::get_challenge_bytes<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&mut [u8]"],
   "()",
   .value,true,some "8191e664e64681dd4c6123a253e0e72cd8ef277beeecaef4fede916793ab28c6"⟩

def decl176 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,[u8;32]>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&[u8;32]"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl177 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl178 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl179 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(pcs::utils::hash::Digest512,&[pcs::utils::hash::Digest512],&[&[usize]],&[alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>],&[alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>])>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(pcs::utils::hash::Digest512,&[pcs::utils::hash::Digest512],&[&[usize]],&[alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>],&[alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>])"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl180 : Declaration :=
  ⟨"helper::transcript::impl::fork_classical_extension",
   "helper::transcript::impl::fork_classical_extension<algebra::goldilocks::Goldilocks,algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&[u8]"],
   "core::result::Result<helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>,&str>",
   .result,false,some "115f626879aa7809eba1015e3d6f5b6e215d6a975429afb53afe92552a499f1f"⟩

def decl181 : Declaration :=
  ⟨"helper::transcript::impl::get_challenge_bytes",
   "helper::transcript::impl::get_challenge_bytes<algebra::goldilocks::Goldilocks>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&mut [u8]"],
   "()",
   .value,true,some "8191e664e64681dd4c6123a253e0e72cd8ef277beeecaef4fede916793ab28c6"⟩

def decl182 : Declaration :=
  ⟨"helper::transcript::impl::new_direct_extension",
   "helper::transcript::impl::new_direct_extension<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,algebra::goldilocks::Goldilocks>",
   [],
   "helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   .value,false,some "5515fbe343dae15dfded94305ba87ec3a8c2101a3c042ce0492a5d844808df85"⟩

def decl183 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(pcs::utils::hash::Digest512,&[pcs::utils::hash::Digest512],&[&[usize]],&[alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>],&[alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>],[u8;32])>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(pcs::utils::hash::Digest512,&[pcs::utils::hash::Digest512],&[&[usize]],&[alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>],&[alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>],[u8;32])"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl184 : Declaration :=
  ⟨"pcs::matrix_weighted::whir::deferred::transforms",
   "pcs::matrix_weighted::whir::deferred::transforms<algebra::goldilocks::Goldilocks>",
   ["&[pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>]"],
   "core::option::Option<alloc::vec::Vec<core::option::Option<u64>,alloc::alloc::Global>>",
   .value,false,some "6f1f57a837078157fb91f39735575b1c224c74c9242dcbfe7deebadd249dba80"⟩

def decl185 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,&[pcs::whir::LiftRowLayout]>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&&[pcs::whir::LiftRowLayout]"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl186 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,&[alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>]>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&&[alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>]"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl187 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(pcs::utils::hash::Digest512,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,u64)>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(pcs::utils::hash::Digest512,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,u64)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl188 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,&[algebra::goldilocks::Goldilocks]>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&&[algebra::goldilocks::Goldilocks]"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl189 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,&[u8]>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&&[u8]"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl190 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(u64,&alloc::vec::Vec<[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>;2],alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(u64,&alloc::vec::Vec<[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>;2],alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl191 : Declaration :=
  ⟨"pcs::matrix_weighted::whir::batchfold::final_cube",
   "pcs::matrix_weighted::whir::batchfold::final_cube<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "usize"],
   "core::result::Result<alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,pcs::whir::Error>",
   .result,false,some "b87de64d748d2755e623d765695a9ef0507438f594da1b703bf5cf5c76329c30"⟩

def decl192 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(pcs::utils::hash::Digest512,u64,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>)>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(pcs::utils::hash::Digest512,u64,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl193 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&snarks::packed_tuple_lookup::Config<algebra::goldilocks::Goldilocks>,usize,pcs::utils::hash::Digest512,alloc::vec::Vec<(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&snarks::packed_tuple_lookup::Config<algebra::goldilocks::Goldilocks>,usize,pcs::utils::hash::Digest512,alloc::vec::Vec<(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl194 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(u64,u64,&snarks::packed_extension_lookup::canonical::gkr::CubicPoly<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>)>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(u64,u64,&snarks::packed_extension_lookup::canonical::gkr::CubicPoly<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl195 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(u64,[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>;2])>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(u64,[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>;2])"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl196 : Declaration :=
  ⟨"pcs::whir::lift_claim",
   "pcs::whir::lift_claim<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512,pcs::whir::lift_verify_multi_root_inner::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::verify_zk::closure#4<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>>",
   ["&[alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>]", "&[alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>]", "&[alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>]", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>", "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>", "&core::option::Option<pcs::whir::LiftZkOpening<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>>", "core::option::Option<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[alloc::vec::Vec<alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,alloc::alloc::Global>]", "pcs::whir::lift_verify_multi_root_inner::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::verify_zk::closure#4<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>"],
   "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>",
   .value,false,some "dcca8710b86c1035c5d9b5b7e9fadcc969149eea3fbceb5ac7e95269fbf30256"⟩

def decl197 : Declaration :=
  ⟨"rayon::iter::ParallelIterator::try_for_each",
   "rayon::iter::ParallelIterator::try_for_each<rayon::iter::enumerate::Enumerate<rayon::slice::Iter<(pcs::utils::hash::Digest512,alloc::vec::Vec<usize,alloc::alloc::Global>)>>,pcs::whir::lift_verify_multi_root_inner::closure#2<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::verify_zk::closure#4<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>,core::result::Result<(),pcs::whir::Error>>",
   ["rayon::iter::enumerate::Enumerate<rayon::slice::Iter<(pcs::utils::hash::Digest512,alloc::vec::Vec<usize,alloc::alloc::Global>)>>", "pcs::whir::lift_verify_multi_root_inner::closure#2<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::verify_zk::closure#4<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>"],
   "core::result::Result<(),pcs::whir::Error>",
   .result,true,none⟩

def decl198 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,u64>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&u64"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl199 : Declaration :=
  ⟨"rayon::iter::ParallelIterator::try_for_each",
   "rayon::iter::ParallelIterator::try_for_each<rayon::range::Iter<usize>,pcs::whir::verify_table_paths::closure<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash>,core::result::Result<(),pcs::whir::Error>>",
   ["rayon::range::Iter<usize>", "pcs::whir::verify_table_paths::closure<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash>"],
   "core::result::Result<(),pcs::whir::Error>",
   .result,true,none⟩

def decl200 : Declaration :=
  ⟨"pcs::whir::whir_replies",
   "pcs::whir::whir_replies<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512,pcs::whir::LiftZkOpening<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>,pcs::whir::lift_verify_multi_root_inner::closure#1::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::verify_zk::closure#4<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>>",
   ["usize", "&pcs::whir::RoundTables<algebra::goldilocks::Goldilocks,pcs::utils::hash::Digest512>", "&core::option::Option<pcs::whir::LiftZkOpening<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>>", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "&[usize]", "&core::option::Option<pcs::whir::LiftExtMultiOpening<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>>", "usize", "algebra::goldilocks::Goldilocks", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "pcs::whir::lift_verify_multi_root_inner::closure#1::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::verify_zk::closure#4<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>"],
   "alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>",
   .value,false,some "7f49f0af20bae4acd96af20289593526ae72f9555075e0eab167db29fac8c28f"⟩

def decl201 : Declaration :=
  ⟨"pcs::whir::whir_replies",
   "pcs::whir::whir_replies<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512,pcs::whir::SharedZkMaskOpening<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>,pcs::whir::verify_shared_multi_root_inner::closure#1::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::whir::verify_zk::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::verify_zk::closure#3<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>>>",
   ["usize", "&pcs::whir::RoundTables<algebra::goldilocks::Goldilocks,pcs::utils::hash::Digest512>", "&core::option::Option<pcs::whir::SharedZkMaskOpening<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>>", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "&[usize]", "&core::option::Option<pcs::whir::LiftExtMultiOpening<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Digest512>>", "usize", "algebra::goldilocks::Goldilocks", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "pcs::whir::verify_shared_multi_root_inner::closure#1::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::whir::verify_zk::closure<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::verify_zk::closure#3<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,pcs::utils::hash::Shake256Hash>>>"],
   "alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>",
   .value,false,some "7f49f0af20bae4acd96af20289593526ae72f9555075e0eab167db29fac8c28f"⟩

def decl202 : Declaration :=
  ⟨"snarks::packed_pbs::canonical::classical::public_key::pq128_gate_count",
   "snarks::packed_pbs::canonical::classical::public_key::pq128_gate_count",
   ["usize", "bool"],
   "bool",
   .boolean,false,some "90952c32f7cea43af7a6ced63b3b4b9a03450c12a8f18b329a22b560d228816d"⟩

def atBlock : Nat → Nat → Option Link
  | 0 => fun -- v16
    | 0 => some ⟨1,decl0⟩
    | 2 => some ⟨2,decl1⟩
    | 12 => some ⟨3,decl0⟩
    | 19 => some ⟨5,decl2⟩
    | 23 => some ⟨6,decl2⟩
    | 30 => some ⟨7,decl3⟩
    | 35 => some ⟨8,decl0⟩
    | 44 => some ⟨10,decl4⟩
    | 48 => some ⟨11,decl5⟩
    | _ => none
  | 1 => fun -- batch16
    | 0 => some ⟨1,decl0⟩
    | 2 => some ⟨2,decl1⟩
    | 12 => some ⟨3,decl0⟩
    | 19 => some ⟨5,decl2⟩
    | 23 => some ⟨6,decl2⟩
    | 30 => some ⟨7,decl3⟩
    | 35 => some ⟨8,decl0⟩
    | 44 => some ⟨10,decl4⟩
    | 48 => some ⟨11,decl5⟩
    | _ => none
  | 2 => fun -- wired
    | 2 => some ⟨1,decl6⟩
    | _ => none
  | 3 => fun -- v17
    | 0 => some ⟨1,decl7⟩
    | _ => none
  | 4 => fun -- general
    | 0 => some ⟨1,decl0⟩
    | 2 => some ⟨2,decl1⟩
    | 12 => some ⟨3,decl0⟩
    | 19 => some ⟨5,decl2⟩
    | 23 => some ⟨6,decl2⟩
    | 30 => some ⟨7,decl3⟩
    | 35 => some ⟨8,decl0⟩
    | 44 => some ⟨10,decl4⟩
    | 48 => some ⟨11,decl5⟩
    | _ => none
  | 5 => fun -- direct
    | 26 => some ⟨4,decl8⟩
    | 36 => some ⟨5,decl9⟩
    | 42 => some ⟨6,decl10⟩
    | 52 => some ⟨28,decl11⟩
    | 60 => some ⟨29,decl12⟩
    | 75 => some ⟨7,decl13⟩
    | 76 => some ⟨8,decl14⟩
    | 78 => some ⟨9,decl15⟩
    | 99 => some ⟨11,decl16⟩
    | 141 => some ⟨25,decl17⟩
    | 157 => some ⟨24,decl18⟩
    | 175 => some ⟨27,decl19⟩
    | 231 => some ⟨17,decl20⟩
    | 244 => some ⟨18,decl21⟩
    | 254 => some ⟨26,decl22⟩
    | 276 => some ⟨23,decl23⟩
    | _ => none
  | 6 => fun -- fused
    | 50 => some ⟨18,decl9⟩
    | 56 => some ⟨19,decl10⟩
    | 66 => some ⟨26,decl11⟩
    | 74 => some ⟨27,decl12⟩
    | 87 => some ⟨23,decl24⟩
    | 104 => some ⟨5,decl25⟩
    | 132 => some ⟨4,decl8⟩
    | 193 => some ⟨8,decl17⟩
    | 195 => some ⟨4,decl8⟩
    | 221 => some ⟨10,decl26⟩
    | 229 => some ⟨4,decl8⟩
    | 244 => some ⟨25,decl19⟩
    | 274 => some ⟨22,decl27⟩
    | 286 => some ⟨24,decl28⟩
    | 307 => some ⟨20,decl29⟩
    | 325 => some ⟨21,decl30⟩
    | 378 => some ⟨17,decl23⟩
    | _ => none
  | 7 => fun -- prefixed
    | 34 => some ⟨25,decl9⟩
    | 40 => some ⟨26,decl10⟩
    | 50 => some ⟨32,decl11⟩
    | 58 => some ⟨33,decl12⟩
    | 63 => some ⟨31,decl19⟩
    | 112 => some ⟨29,decl31⟩
    | 115 => some ⟨4,decl8⟩
    | 117 => some ⟨5,decl32⟩
    | 149 => some ⟨6,decl33⟩
    | 217 => some ⟨9,decl17⟩
    | 219 => some ⟨4,decl8⟩
    | 245 => some ⟨11,decl26⟩
    | 253 => some ⟨4,decl8⟩
    | 302 => some ⟨22,decl34⟩
    | 310 => some ⟨15,decl35⟩
    | 329 => some ⟨16,decl36⟩
    | 360 => some ⟨34,decl37⟩
    | 364 => some ⟨30,decl38⟩
    | 395 => some ⟨27,decl29⟩
    | 428 => some ⟨28,decl30⟩
    | 440 => some ⟨23,decl34⟩
    | 450 => some ⟨17,decl35⟩
    | 529 => some ⟨24,decl23⟩
    | _ => none
  | 9 => fun -- relation
    | 17 => some ⟨7,decl39⟩
    | 92 => some ⟨2,decl40⟩
    | 114 => some ⟨6,decl41⟩
    | 120 => some ⟨8,decl42⟩
    | _ => none
  | 10 => fun -- accumulator
    | 0 => some ⟨1,decl43⟩
    | 13 => some ⟨3,decl44⟩
    | 26 => some ⟨4,decl45⟩
    | _ => none
  | 11 => fun -- monomial
    | 47 => some ⟨2,decl8⟩
    | 76 => some ⟨7,decl46⟩
    | 78 => some ⟨2,decl8⟩
    | 102 => some ⟨4,decl47⟩
    | 115 => some ⟨5,decl40⟩
    | 126 => some ⟨6,decl48⟩
    | _ => none
  | 12 => fun -- prefixMono
    | 39 => some ⟨1,decl49⟩
    | 107 => some ⟨2,decl8⟩
    | 138 => some ⟨2,decl8⟩
    | 139 => some ⟨3,decl50⟩
    | 147 => some ⟨9,decl46⟩
    | 170 => some ⟨5,decl51⟩
    | 183 => some ⟨6,decl40⟩
    | 194 => some ⟨7,decl52⟩
    | _ => none
  | 13 => fun -- pair
    | 6 => some ⟨2,decl10⟩
    | 20 => some ⟨3,decl53⟩
    | 32 => some ⟨4,decl54⟩
    | 37 => some ⟨5,decl55⟩
    | 49 => some ⟨7,decl56⟩
    | 51 => some ⟨8,decl57⟩
    | _ => none
  | 14 => fun -- batchPair
    | 13 => some ⟨10,decl10⟩
    | 21 => some ⟨4,decl53⟩
    | 62 => some ⟨1,decl58⟩
    | 73 => some ⟨5,decl59⟩
    | 91 => some ⟨6,decl57⟩
    | 144 => some ⟨7,decl60⟩
    | 152 => some ⟨8,decl61⟩
    | 178 => some ⟨9,decl62⟩
    | 189 => some ⟨3,decl63⟩
    | _ => none
  | 15 => fun -- single
    | 8 => some ⟨2,decl10⟩
    | 17 => some ⟨3,decl53⟩
    | 24 => some ⟨4,decl54⟩
    | 28 => some ⟨5,decl55⟩
    | 35 => some ⟨7,decl56⟩
    | 38 => some ⟨8,decl57⟩
    | _ => none
  | 16 => fun -- batchSingle
    | 13 => some ⟨10,decl10⟩
    | 21 => some ⟨4,decl53⟩
    | 44 => some ⟨1,decl64⟩
    | 55 => some ⟨5,decl59⟩
    | 73 => some ⟨6,decl57⟩
    | 126 => some ⟨7,decl60⟩
    | 134 => some ⟨8,decl61⟩
    | 160 => some ⟨9,decl62⟩
    | 171 => some ⟨3,decl63⟩
    | _ => none
  | 19 => fun -- key
    | 0 => some ⟨24,decl65⟩
    | 38 => some ⟨3,decl66⟩
    | 68 => some ⟨4,decl8⟩
    | 69 => some ⟨4,decl8⟩
    | 80 => some ⟨5,decl67⟩
    | 101 => some ⟨7,decl41⟩
    | 111 => some ⟨25,decl68⟩
    | 150 => some ⟨19,decl69⟩
    | 166 => some ⟨18,decl18⟩
    | 189 => some ⟨20,decl70⟩
    | 218 => some ⟨26,decl71⟩
    | 228 => some ⟨12,decl40⟩
    | 247 => some ⟨22,decl72⟩
    | 249 => some ⟨23,decl73⟩
    | 252 => some ⟨13,decl74⟩
    | 272 => some ⟨14,decl21⟩
    | 282 => some ⟨21,decl22⟩
    | 288 => some ⟨17,decl23⟩
    | _ => none
  | 20 => fun -- keyBatch
    | 40 => some ⟨18,decl66⟩
    | 49 => some ⟨19,decl67⟩
    | 73 => some ⟨24,decl75⟩
    | 107 => some ⟨5,decl76⟩
    | 135 => some ⟨7,decl63⟩
    | 154 => some ⟨25,decl77⟩
    | 199 => some ⟨4,decl8⟩
    | 202 => some ⟨4,decl8⟩
    | 244 => some ⟨9,decl69⟩
    | 246 => some ⟨4,decl8⟩
    | 272 => some ⟨11,decl26⟩
    | 280 => some ⟨4,decl8⟩
    | 295 => some ⟨13,decl70⟩
    | 322 => some ⟨22,decl78⟩
    | 331 => some ⟨23,decl79⟩
    | 347 => some ⟨20,decl29⟩
    | 365 => some ⟨21,decl30⟩
    | 378 => some ⟨17,decl23⟩
    | _ => none
  | 22 => fun -- stacked
    | 29 => some ⟨4,decl80⟩
    | _ => none
  | 23 => fun -- algebra
    | 7 => some ⟨1,decl81⟩
    | 45 => some ⟨20,decl82⟩
    | 57 => some ⟨19,decl83⟩
    | 82 => some ⟨3,decl84⟩
    | 130 => some ⟨7,decl85⟩
    | 135 => some ⟨8,decl86⟩
    | 165 => some ⟨12,decl61⟩
    | 167 => some ⟨11,decl8⟩
    | 190 => some ⟨13,decl87⟩
    | 219 => some ⟨14,decl88⟩
    | 221 => some ⟨15,decl89⟩
    | 246 => some ⟨18,decl90⟩
    | _ => none
  | 24 => fun -- stackedAlgebra
    | 7 => some ⟨1,decl91⟩
    | 45 => some ⟨20,decl82⟩
    | 57 => some ⟨19,decl83⟩
    | 82 => some ⟨3,decl84⟩
    | 130 => some ⟨7,decl85⟩
    | 135 => some ⟨8,decl86⟩
    | 165 => some ⟨12,decl61⟩
    | 167 => some ⟨11,decl92⟩
    | 190 => some ⟨13,decl87⟩
    | 219 => some ⟨14,decl88⟩
    | 221 => some ⟨15,decl89⟩
    | 246 => some ⟨18,decl93⟩
    | _ => none
  | 26 => fun -- packedRounds
    | 0 => some ⟨1,decl94⟩
    | 13 => some ⟨2,decl95⟩
    | _ => none
  | 27 => fun -- packedVisits
    | 23 => some ⟨2,decl96⟩
    | 26 => some ⟨3,decl34⟩
    | 34 => some ⟨4,decl97⟩
    | 39 => some ⟨5,decl35⟩
    | _ => none
  | 28 => fun -- round
    | 11 => some ⟨1,decl98⟩
    | _ => none
  | 29 => fun -- zeroRounds
    | 12 => some ⟨2,decl99⟩
    | 77 => some ⟨6,decl100⟩
    | _ => none
  | 30 => fun -- checks
    | 35 => some ⟨2,decl40⟩
    | _ => none
  | 31 => fun -- batchFold
    | 13 => some ⟨10,decl101⟩
    | 18 => some ⟨3,decl86⟩
    | 22 => some ⟨4,decl102⟩
    | 48 => some ⟨7,decl103⟩
    | 50 => some ⟨8,decl104⟩
    | _ => none
  | 32 => fun -- batchFoldPlain
    | 11 => some ⟨3,decl86⟩
    | 13 => some ⟨4,decl105⟩
    | 38 => some ⟨7,decl103⟩
    | 40 => some ⟨8,decl104⟩
    | _ => none
  | 35 => fun -- liftChecks
    | 45 => some ⟨34,decl106⟩
    | 69 => some ⟨1,decl107⟩
    | 108 => some ⟨12,decl108⟩
    | 117 => some ⟨14,decl109⟩
    | 124 => some ⟨16,decl109⟩
    | 134 => some ⟨17,decl110⟩
    | 154 => some ⟨20,decl111⟩
    | 163 => some ⟨21,decl112⟩
    | 166 => some ⟨22,decl113⟩
    | 169 => some ⟨23,decl86⟩
    | 171 => some ⟨24,decl86⟩
    | 175 => some ⟨25,decl112⟩
    | 190 => some ⟨26,decl86⟩
    | 193 => some ⟨35,decl114⟩
    | 203 => some ⟨36,decl115⟩
    | 228 => some ⟨28,decl112⟩
    | 249 => some ⟨6,decl116⟩
    | 266 => some ⟨29,decl117⟩
    | 284 => some ⟨37,decl118⟩
    | 360 => some ⟨39,decl119⟩
    | 410 => some ⟨32,decl120⟩
    | 454 => some ⟨8,decl121⟩
    | _ => none
  | 36 => fun -- plainChecks
    | 39 => some ⟨1,decl107⟩
    | 64 => some ⟨11,decl122⟩
    | 81 => some ⟨12,decl86⟩
    | 82 => some ⟨13,decl123⟩
    | 85 => some ⟨18,decl124⟩
    | 89 => some ⟨14,decl111⟩
    | 100 => some ⟨19,decl115⟩
    | 123 => some ⟨15,decl112⟩
    | 144 => some ⟨6,decl116⟩
    | 179 => some ⟨20,decl118⟩
    | 222 => some ⟨22,decl125⟩
    | _ => none
  | 39 => fun -- liftChecksOutsideFold
    | 45 => some ⟨34,decl106⟩
    | 69 => some ⟨1,decl107⟩
    | 108 => some ⟨12,decl108⟩
    | 117 => some ⟨14,decl109⟩
    | 124 => some ⟨16,decl109⟩
    | 134 => some ⟨17,decl110⟩
    | 154 => some ⟨20,decl111⟩
    | 163 => some ⟨21,decl112⟩
    | 166 => some ⟨22,decl113⟩
    | 169 => some ⟨23,decl86⟩
    | 171 => some ⟨24,decl86⟩
    | 175 => some ⟨25,decl112⟩
    | 190 => some ⟨26,decl86⟩
    | 193 => some ⟨35,decl126⟩
    | 203 => some ⟨36,decl115⟩
    | 228 => some ⟨28,decl112⟩
    | 249 => some ⟨6,decl116⟩
    | 266 => some ⟨29,decl127⟩
    | 284 => some ⟨37,decl118⟩
    | 360 => some ⟨38,decl119⟩
    | 410 => some ⟨32,decl120⟩
    | 454 => some ⟨8,decl121⟩
    | _ => none
  | 40 => fun -- plainChecksOutsideFold
    | 39 => some ⟨1,decl107⟩
    | 64 => some ⟨11,decl122⟩
    | 81 => some ⟨12,decl86⟩
    | 82 => some ⟨13,decl123⟩
    | 85 => some ⟨18,decl124⟩
    | 89 => some ⟨14,decl111⟩
    | 100 => some ⟨19,decl115⟩
    | 123 => some ⟨15,decl112⟩
    | 144 => some ⟨6,decl116⟩
    | 179 => some ⟨20,decl118⟩
    | 222 => some ⟨21,decl125⟩
    | _ => none
  | 43 => fun -- dispatch
    | 12 => some ⟨1,decl128⟩
    | 14 => some ⟨2,decl129⟩
    | 25 => some ⟨3,decl130⟩
    | 42 => some ⟨4,decl131⟩
    | 50 => some ⟨5,decl132⟩
    | 91 => some ⟨6,decl133⟩
    | 134 => some ⟨7,decl134⟩
    | 136 => some ⟨25,decl86⟩
    | 143 => some ⟨26,decl135⟩
    | 151 => some ⟨17,decl136⟩
    | 166 => some ⟨22,decl137⟩
    | 179 => some ⟨27,decl112⟩
    | 185 => some ⟨28,decl86⟩
    | 252 => some ⟨19,decl136⟩
    | 262 => some ⟨20,decl136⟩
    | 269 => some ⟨22,decl137⟩
    | 281 => some ⟨22,decl137⟩
    | 318 => some ⟨18,decl136⟩
    | 333 => some ⟨29,decl109⟩
    | 336 => some ⟨22,decl137⟩
    | 341 => some ⟨30,decl86⟩
    | 407 => some ⟨21,decl136⟩
    | 415 => some ⟨22,decl137⟩
    | _ => none
  | 50 => fun -- plainStep
    | 2 => some ⟨9,decl138⟩
    | 19 => some ⟨10,decl139⟩
    | 49 => some ⟨11,decl140⟩
    | 55 => some ⟨6,decl116⟩
    | 89 => some ⟨14,decl141⟩
    | 104 => some ⟨15,decl142⟩
    | 117 => some ⟨16,decl143⟩
    | _ => none
  | 51 => fun -- liftStep
    | 2 => some ⟨10,decl138⟩
    | 19 => some ⟨11,decl139⟩
    | 49 => some ⟨12,decl140⟩
    | 55 => some ⟨6,decl116⟩
    | 88 => some ⟨18,decl144⟩
    | 106 => some ⟨19,decl142⟩
    | 137 => some ⟨20,decl143⟩
    | 167 => some ⟨16,decl120⟩
    | 192 => some ⟨8,decl121⟩
    | _ => none
  | 52 => fun -- beep
    | 9 => some ⟨2,decl145⟩
    | 68 => some ⟨4,decl146⟩
    | 78 => some ⟨5,decl147⟩
    | 80 => some ⟨6,decl86⟩
    | _ => none
  | 53 => fun -- liftStepOutsideFold
    | 2 => some ⟨10,decl138⟩
    | 19 => some ⟨11,decl139⟩
    | 49 => some ⟨12,decl140⟩
    | 55 => some ⟨6,decl116⟩
    | 88 => some ⟨18,decl148⟩
    | 106 => some ⟨19,decl142⟩
    | 137 => some ⟨20,decl143⟩
    | 167 => some ⟨16,decl120⟩
    | 192 => some ⟨8,decl121⟩
    | _ => none
  | 54 => fun -- plainStepOutsideFold
    | 2 => some ⟨9,decl138⟩
    | 19 => some ⟨10,decl139⟩
    | 49 => some ⟨11,decl140⟩
    | 55 => some ⟨6,decl116⟩
    | 89 => some ⟨14,decl149⟩
    | 104 => some ⟨15,decl142⟩
    | 117 => some ⟨16,decl143⟩
    | _ => none
  | 55 => fun -- profileHash
    | 10 => some ⟨1,decl150⟩
    | 11 => some ⟨2,decl151⟩
    | 12 => some ⟨3,decl152⟩
    | 18 => some ⟨4,decl153⟩
    | 20 => some ⟨5,decl154⟩
    | 22 => some ⟨6,decl155⟩
    | 24 => some ⟨7,decl156⟩
    | _ => none
  | 56 => fun -- trustedParent
    | 14 => some ⟨2,decl157⟩
    | 20 => some ⟨4,decl158⟩
    | 23 => some ⟨6,decl159⟩
    | 27 => some ⟨7,decl160⟩
    | 36 => some ⟨10,decl161⟩
    | 38 => some ⟨11,decl162⟩
    | _ => none
  | 60 => fun -- mainOracles
    | 21 => some ⟨2,decl163⟩
    | _ => none
  | 61 => fun -- taus
    | 15 => some ⟨1,decl34⟩
    | 16 => some ⟨2,decl34⟩
    | _ => none
  | 66 => fun -- virtualBind
    | 160 => some ⟨4,decl164⟩
    | _ => none
  | 67 => fun -- accBind
    | 98 => some ⟨3,decl165⟩
    | _ => none
  | 68 => fun -- helper13
    | 109 => some ⟨5,decl166⟩
    | _ => none
  | 69 => fun -- rotationStep
    | 2 => some ⟨3,decl14⟩
    | 4 => some ⟨4,decl15⟩
    | _ => none
  | 70 => fun -- matrixPoint
    | 4 => some ⟨1,decl34⟩
    | _ => none
  | 71 => fun -- matrixDigest
    | 8 => some ⟨1,decl150⟩
    | 13 => some ⟨2,decl153⟩
    | 15 => some ⟨3,decl155⟩
    | _ => none
  | 75 => fun -- helper20
    | 36 => some ⟨1,decl167⟩
    | 54 => some ⟨2,decl168⟩
    | _ => none
  | 78 => fun -- inputBind
    | 34 => some ⟨3,decl169⟩
    | _ => none
  | 79 => fun -- knownPoint
    | 14 => some ⟨2,decl170⟩
    | _ => none
  | 80 => fun -- switchOracles
    | 21 => some ⟨2,decl163⟩
    | _ => none
  | 81 => fun -- stackDigest
    | 9 => some ⟨2,decl150⟩
    | 13 => some ⟨3,decl153⟩
    | 18 => some ⟨4,decl153⟩
    | 20 => some ⟨5,decl153⟩
    | 22 => some ⟨6,decl153⟩
    | 23 => some ⟨7,decl155⟩
    | _ => none
  | 82 => fun -- slotDigests
    | 10 => some ⟨1,decl150⟩
    | 12 => some ⟨2,decl153⟩
    | 16 => some ⟨3,decl153⟩
    | 18 => some ⟨4,decl153⟩
    | 19 => some ⟨5,decl155⟩
    | _ => none
  | 86 => fun -- directPreflight
    | 23 => some ⟨1,decl171⟩
    | _ => none
  | 87 => fun -- multChild
    | 0 => some ⟨1,decl172⟩
    | _ => none
  | 88 => fun -- topProducts
    | 10 => some ⟨1,decl173⟩
    | _ => none
  | 89 => fun -- startProducts
    | 0 => some ⟨1,decl174⟩
    | 2 => some ⟨2,decl86⟩
    | _ => none
  | 91 => fun -- lookupFinish
    | 0 => some ⟨1,decl136⟩
    | 3 => some ⟨2,decl137⟩
    | 4 => some ⟨3,decl175⟩
    | 8 => some ⟨4,decl176⟩
    | _ => none
  | 93 => fun -- helper38
    | 28 => some ⟨1,decl177⟩
    | _ => none
  | 94 => fun -- helper39
    | 10 => some ⟨1,decl34⟩
    | 24 => some ⟨2,decl34⟩
    | _ => none
  | 95 => fun -- helper40
    | 0 => some ⟨1,decl178⟩
    | _ => none
  | 96 => fun -- beginDeferred
    | 0 => some ⟨1,decl179⟩
    | 2 => some ⟨2,decl136⟩
    | 5 => some ⟨3,decl180⟩
    | 6 => some ⟨4,decl181⟩
    | 10 => some ⟨5,decl182⟩
    | 14 => some ⟨6,decl183⟩
    | _ => none
  | 97 => fun -- plainGamma
    | 0 => some ⟨3,decl184⟩
    | 3 => some ⟨1,decl135⟩
    | 11 => some ⟨2,decl86⟩
    | _ => none
  | 98 => fun -- liftGamma
    | 1 => some ⟨1,decl185⟩
    | 4 => some ⟨5,decl184⟩
    | 7 => some ⟨2,decl135⟩
    | 15 => some ⟨3,decl186⟩
    | 19 => some ⟨4,decl86⟩
    | _ => none
  | 99 => fun -- helper44
    | 22 => some ⟨1,decl86⟩
    | 28 => some ⟨2,decl187⟩
    | 31 => some ⟨3,decl86⟩
    | 56 => some ⟨5,decl111⟩
    | 59 => some ⟨6,decl86⟩
    | _ => none
  | 101 => fun -- stackedPreflight
    | 23 => some ⟨1,decl171⟩
    | _ => none
  | 104 => fun -- extractStep
    | 30 => some ⟨3,decl71⟩
    | 39 => some ⟨2,decl40⟩
    | _ => none
  | 106 => fun -- lookupChild
    | 0 => some ⟨1,decl188⟩
    | 2 => some ⟨2,decl136⟩
    | 5 => some ⟨3,decl180⟩
    | 6 => some ⟨4,decl181⟩
    | 10 => some ⟨5,decl182⟩
    | 16 => some ⟨6,decl189⟩
    | _ => none
  | 108 => fun -- productLayer
    | 16 => some ⟨1,decl86⟩
    | 56 => some ⟨3,decl190⟩
    | 58 => some ⟨4,decl86⟩
    | _ => none
  | 109 => fun -- helper54
    | 7 => some ⟨1,decl34⟩
    | 8 => some ⟨2,decl34⟩
    | 12 => some ⟨3,decl34⟩
    | 14 => some ⟨4,decl34⟩
    | 27 => some ⟨5,decl34⟩
    | 28 => some ⟨6,decl34⟩
    | _ => none
  | 110 => fun -- helper55
    | 4 => some ⟨1,decl177⟩
    | 8 => some ⟨2,decl188⟩
    | _ => none
  | 112 => fun -- stageWeights
    | 32 => some ⟨1,decl191⟩
    | 58 => some ⟨2,decl191⟩
    | _ => none
  | 113 => fun -- helper58
    | 14 => some ⟨2,decl192⟩
    | _ => none
  | 116 => fun -- directBind
    | 108 => some ⟨3,decl193⟩
    | _ => none
  | 117 => fun -- tupleDraw
    | 0 => some ⟨1,decl86⟩
    | 9 => some ⟨2,decl86⟩
    | 16 => some ⟨3,decl86⟩
    | _ => none
  | 118 => fun -- productCubics
    | 14 => some ⟨1,decl194⟩
    | 16 => some ⟨2,decl86⟩
    | _ => none
  | 119 => fun -- plainCube
    | 2 => some ⟨1,decl191⟩
    | _ => none
  | 120 => fun -- variableStep
    | 0 => some ⟨1,decl195⟩
    | 2 => some ⟨2,decl86⟩
    | _ => none
  | 121 => fun -- liftCube
    | 2 => some ⟨1,decl191⟩
    | _ => none
  | 122 => fun -- hiddenCube
    | 2 => some ⟨1,decl191⟩
    | _ => none
  | 125 => fun -- helper70
    | 45 => some ⟨30,decl106⟩
    | 108 => some ⟨3,decl108⟩
    | 117 => some ⟨5,decl109⟩
    | 124 => some ⟨7,decl109⟩
    | 134 => some ⟨8,decl110⟩
    | 154 => some ⟨11,decl111⟩
    | 163 => some ⟨12,decl112⟩
    | 166 => some ⟨13,decl113⟩
    | 169 => some ⟨14,decl86⟩
    | 171 => some ⟨15,decl86⟩
    | 175 => some ⟨16,decl112⟩
    | 190 => some ⟨17,decl86⟩
    | 193 => some ⟨31,decl196⟩
    | 203 => some ⟨32,decl115⟩
    | 228 => some ⟨21,decl112⟩
    | 266 => some ⟨25,decl197⟩
    | 284 => some ⟨33,decl118⟩
    | 360 => some ⟨35,decl119⟩
    | 410 => some ⟨28,decl120⟩
    | _ => none
  | 127 => fun -- quadraticSteps
    | 21 => some ⟨1,decl147⟩
    | 23 => some ⟨2,decl86⟩
    | _ => none
  | 129 => fun -- proofOfWork
    | 2 => some ⟨1,decl175⟩
    | 6 => some ⟨2,decl150⟩
    | 9 => some ⟨3,decl153⟩
    | 11 => some ⟨4,decl153⟩
    | 15 => some ⟨5,decl153⟩
    | 16 => some ⟨6,decl155⟩
    | 20 => some ⟨7,decl198⟩
    | _ => none
  | 130 => fun -- indices
    | 10 => some ⟨1,decl175⟩
    | _ => none
  | 132 => fun -- tablePaths
    | 4 => some ⟨1,decl199⟩
    | _ => none
  | 134 => fun -- extensionCoin
    | 0 => some ⟨1,decl86⟩
    | _ => none
  | 135 => fun -- drawRows
    | 4 => some ⟨1,decl86⟩
    | _ => none
  | 139 => fun -- stackedBind
    | 108 => some ⟨3,decl193⟩
    | _ => none
  | 142 => fun -- plainDigest
    | 0 => some ⟨1,decl150⟩
    | 11 => some ⟨2,decl153⟩
    | 18 => some ⟨3,decl155⟩
    | 22 => some ⟨4,decl153⟩
    | _ => none
  | 143 => fun -- helper88
    | 64 => some ⟨3,decl122⟩
    | 81 => some ⟨4,decl86⟩
    | 82 => some ⟨5,decl123⟩
    | 85 => some ⟨15,decl124⟩
    | 89 => some ⟨6,decl111⟩
    | 100 => some ⟨16,decl115⟩
    | 123 => some ⟨9,decl112⟩
    | 179 => some ⟨17,decl118⟩
    | 222 => some ⟨18,decl125⟩
    | _ => none
  | 150 => fun -- liftDigest
    | 0 => some ⟨1,decl150⟩
    | 12 => some ⟨2,decl153⟩
    | 19 => some ⟨3,decl155⟩
    | 21 => some ⟨4,decl153⟩
    | _ => none
  | 151 => fun -- internalNode
    | 0 => some ⟨1,decl150⟩
    | 10 => some ⟨2,decl153⟩
    | 12 => some ⟨3,decl153⟩
    | 14 => some ⟨4,decl153⟩
    | 15 => some ⟨5,decl155⟩
    | _ => none
  | 152 => fun -- helper97
    | 0 => some ⟨1,decl150⟩
    | 12 => some ⟨2,decl153⟩
    | 19 => some ⟨3,decl155⟩
    | 21 => some ⟨4,decl153⟩
    | _ => none
  | 157 => fun -- helper102
    | 2 => some ⟨1,decl138⟩
    | 19 => some ⟨3,decl139⟩
    | 49 => some ⟨7,decl140⟩
    | 88 => some ⟨16,decl200⟩
    | 106 => some ⟨17,decl142⟩
    | 137 => some ⟨18,decl143⟩
    | 167 => some ⟨14,decl120⟩
    | _ => none
  | 159 => fun -- helper104
    | 49 => some ⟨3,decl150⟩
    | 54 => some ⟨4,decl153⟩
    | 57 => some ⟨5,decl155⟩
    | _ => none
  | 161 => fun -- helper106
    | 0 => some ⟨1,decl150⟩
    | 12 => some ⟨2,decl153⟩
    | 19 => some ⟨3,decl155⟩
    | 21 => some ⟨4,decl153⟩
    | _ => none
  | 162 => fun -- extensionFixed
    | 0 => some ⟨1,decl150⟩
    | 12 => some ⟨2,decl153⟩
    | 19 => some ⟨3,decl155⟩
    | 21 => some ⟨4,decl153⟩
    | _ => none
  | 165 => fun -- helper110
    | 2 => some ⟨1,decl138⟩
    | 19 => some ⟨3,decl139⟩
    | 49 => some ⟨7,decl140⟩
    | 89 => some ⟨13,decl201⟩
    | 104 => some ⟨14,decl142⟩
    | 117 => some ⟨15,decl143⟩
    | _ => none
  | 167 => fun -- helper112
    | 0 => some ⟨1,decl150⟩
    | 12 => some ⟨2,decl153⟩
    | 19 => some ⟨3,decl155⟩
    | 21 => some ⟨4,decl153⟩
    | _ => none
  | 171 => fun -- helper116
    | 0 => some ⟨1,decl150⟩
    | 12 => some ⟨2,decl153⟩
    | 19 => some ⟨3,decl155⟩
    | 21 => some ⟨4,decl153⟩
    | _ => none
  | 172 => fun -- helper117
    | 0 => some ⟨1,decl150⟩
    | 12 => some ⟨2,decl153⟩
    | 19 => some ⟨3,decl155⟩
    | 21 => some ⟨4,decl153⟩
    | _ => none
  | 180 => fun -- serveBatch
    | 2 => some ⟨1,decl202⟩
    | _ => none
  | 181 => fun -- servePrefix
    | 2 => some ⟨1,decl202⟩
    | _ => none
  | 182 => fun -- serveWired
    | 2 => some ⟨1,decl202⟩
    | _ => none
  | _ => fun _ => none

end FormalProof4FHE.HasteBoots.HayateRustSource.External
