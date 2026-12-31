module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBlocks

@[expose] public section
-- Generated from monomorphized declarations by scripts/check-hayate-joint-surface.py.
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller.External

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
  functionId : Nat
  decl : Declaration

def decl0 : Declaration :=
  ⟨"pcs::classical_profile::impl::profile",
   "pcs::classical_profile::impl::profile<pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&pcs::classical_profile::ProfileParameters<pcs::matrix_weighted::whir::batchfold::projected::Parameters>"],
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
   "snarks::packed_pbs::canonical::classical::parameters<pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&pcs::classical_profile::ProfileParameters<pcs::matrix_weighted::whir::batchfold::projected::Parameters>"],
   "snarks::packed_pbs::canonical::Parameters<pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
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
   "pcs::matrix_weighted::backend::CanonicalPcs::validate_values<pcs::matrix_weighted::whir::batchfold::projected::Parameters,algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash>",
   ["&pcs::matrix_weighted::whir::batchfold::projected::Parameters", "&[algebra::goldilocks::Goldilocks]"],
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
   "snarks::packed_pbs::canonical::statement<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&pcs::matrix_weighted::whir::batchfold::projected::Parameters", "&snarks::packed_pbs::Statement<algebra::goldilocks::Goldilocks>"],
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
   "snarks::packed_decomposition::canonical::gkr::registry::digit_oracles<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&pcs::matrix_weighted::whir::batchfold::projected::Parameters", "&[pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>]", "usize", "bool"],
   "(alloc::vec::Vec<snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::batchfold::projected::Parameters>,alloc::alloc::Global>,alloc::vec::Vec<snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::batchfold::projected::Parameters>,alloc::alloc::Global>)",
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
  ⟨"pcs::matrix_weighted::whir::batchfold::projected::impl::deferred_witness_group",
   "pcs::matrix_weighted::whir::batchfold::projected::impl::deferred_witness_group",
   ["&pcs::matrix_weighted::whir::batchfold::projected::Parameters", "&pcs::matrix_weighted::whir::batchfold::projected::Proof", "usize", "usize", "usize"],
   "bool",
   .boolean,false,some "15a943b30a38bdaa3536f49ee0aef1eb88ae95863780bf8a46120e97c2462f41"⟩

def decl22 : Declaration :=
  ⟨"snarks::virtual_schedule::direct_roots",
   "snarks::virtual_schedule::direct_roots<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&[pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>]", "core::option::Option<&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>>", "&[snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::batchfold::projected::Parameters>]", "&[pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>]"],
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
   "snarks::packed_pbs::canonical::handoff::collect_statements<pcs::matrix_weighted::whir::batchfold::projected::Parameters,snarks::packed_pbs::Statement<algebra::goldilocks::Goldilocks>,snarks::packed_pbs::canonical::PublicStatement<algebra::goldilocks::Goldilocks>,fn snarks::packed_pbs::canonical::statement<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::projected::Parameters>>",
   ["&pcs::matrix_weighted::whir::batchfold::projected::Parameters", "&[snarks::packed_pbs::Statement<algebra::goldilocks::Goldilocks>]", "fn snarks::packed_pbs::canonical::statement<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::projected::Parameters>"],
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
   "snarks::virtual_schedule::batch_roots<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["usize", "usize", "&[alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>]", "core::option::Option<&[pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>]>", "&[alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>]", "&[snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::batchfold::projected::Parameters>]"],
   "core::result::Result<alloc::vec::Vec<&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,()>",
   .result,false,some "6b676acaa3fce73bfd6e115f50c17d81ab767bf1866b744ca07403a2d5269b98"⟩

def decl31 : Declaration :=
  ⟨"snarks::packed_pbs::canonical::handoff::collect_statements",
   "snarks::packed_pbs::canonical::handoff::collect_statements<pcs::matrix_weighted::whir::batchfold::projected::Parameters,snarks::packed_pbs::canonical::GeneralPbsStatement<algebra::goldilocks::Goldilocks>,snarks::packed_pbs::canonical::GeneralPbsStatement<algebra::goldilocks::Goldilocks>,fn snarks::packed_pbs::canonical::normalize_general_statement<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::projected::Parameters>>",
   ["&pcs::matrix_weighted::whir::batchfold::projected::Parameters", "&[snarks::packed_pbs::canonical::GeneralPbsStatement<algebra::goldilocks::Goldilocks>]", "fn snarks::packed_pbs::canonical::normalize_general_statement<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::projected::Parameters>"],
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
   "snarks::packed_pbs::canonical::prefix_checks::final_answers<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&snarks::packed_accumulator::Shape", "&pcs::matrix_weighted::whir::batchfold::projected::Parameters", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]", "alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>", "algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>"],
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
  ⟨"pcs::matrix_weighted::whir::batchfold::projected::impl::context",
   "pcs::matrix_weighted::whir::batchfold::projected::impl::context",
   ["&pcs::matrix_weighted::whir::batchfold::projected::Parameters"],
   "core::result::Result<pcs::utils::hash::Digest512,pcs::whir::Error>",
   .result,false,some "a776f4217cf79958f7ae687cae5ab766b7256e07273f664bcc8b0f44614569ae"⟩

def decl40 : Declaration :=
  ⟨"snarks::packed_relation::canonical_shape",
   "snarks::packed_relation::canonical_shape<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>", "&pcs::matrix_weighted::whir::batchfold::projected::Parameters"],
   "sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>",
   .value,false,some "bc55f9dfaf46d44a7ad2b5decca9a9eac391dc6fc55842c928254096cde71ed7"⟩

def decl41 : Declaration :=
  ⟨"sumcheck::packed_zero::impl::check",
   "sumcheck::packed_zero::impl::check<algebra::goldilocks::Goldilocks>",
   ["&sumcheck::packed_zero::ZeroSubclaim<algebra::goldilocks::Goldilocks>", "&sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "core::result::Result<(),sumcheck::error::Error>",
   .result,true,some "0d15603c16a8dd7a771b314f7c3376cec1a7e71f6e8bca5e8b90c072438adf31"⟩

def decl42 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl43 : Declaration :=
  ⟨"snarks::packed_relation::single_claim",
   "snarks::packed_relation::single_claim<algebra::goldilocks::Goldilocks>",
   ["alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>)",
   .value,false,some "5ed15e011b944bf49021d7bc1a1ffa62108606a4190a9d4af852e8ad024c62be"⟩

def decl44 : Declaration :=
  ⟨"snarks::packed_accumulator::cmux_public",
   "snarks::packed_accumulator::cmux_public<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&[snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::batchfold::projected::Parameters>;2]", "&[algebra::goldilocks::Goldilocks]", "&[algebra::goldilocks::Goldilocks]"],
   "(usize,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>)",
   .value,false,some "c22f598f38e3b29700bf06313e9dd2f533941f45af1b7b79ab23e75f0f123f24"⟩

def decl45 : Declaration :=
  ⟨"snarks::packed_accumulator::accepted_cmux",
   "snarks::packed_accumulator::accepted_cmux<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&snarks::packed_accumulator::Shape", "&(usize,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>)", "alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>", "&snarks::packed_accumulator::VirtualCmuxProof<algebra::goldilocks::Goldilocks>", "&[snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::batchfold::projected::Parameters>;2]"],
   "core::result::Result<((alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>),snarks::packed_accumulator::Error>",
   .result,false,some "5fbfb2a9abebc74a2fc31b03dccd4103284584238383a19fb403580d8139de32"⟩

def decl46 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>;2])>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>;2])"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl47 : Declaration :=
  ⟨"snarks::packed_monomial::product_shape",
   "snarks::packed_monomial::product_shape<algebra::goldilocks::Goldilocks>",
   ["usize", "usize"],
   "sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>",
   .value,false,some "a0bbbce47fbf30a9c994bd471afe39dd43380d459caf19f45ef5776266ddfdeb"⟩

def decl48 : Declaration :=
  ⟨"snarks::packed_monomial::canonical::fused_terminal",
   "snarks::packed_monomial::canonical::fused_terminal<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&snarks::packed_monomial::Plan", "&pcs::matrix_weighted::whir::batchfold::projected::Parameters", "algebra::goldilocks::Goldilocks", "&[algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>]", "&snarks::packed_monomial::canonical::VirtualCmuxDeferredProof<algebra::goldilocks::Goldilocks>"],
   "core::result::Result<(alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,((alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>))),snarks::packed_monomial::Error>",
   .result,false,some "012cba33c4476c1b50a63380247c1dc9f2da2f5a6000a7b393e157cacb782d33"⟩

def decl49 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl50 : Declaration :=
  ⟨"snarks::packed_monomial::canonical::prefix::checked_groups",
   "snarks::packed_monomial::canonical::prefix::checked_groups<algebra::goldilocks::Goldilocks>",
   ["&snarks::packed_monomial::canonical::FusedPrefixMonomialProof<algebra::goldilocks::Goldilocks>", "usize", "usize", "usize", "usize"],
   "core::result::Result<(),snarks::packed_monomial::Error>",
   .result,true,some "c5c45d0b1a576fc287a57d771b8432e9ea01d9a6399e3e0ba71fbf4a29d4f9a1"⟩

def decl51 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(u64,u64,&[snarks::packed_monomial::Plan],pcs::utils::hash::Digest512)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(u64,u64,&[snarks::packed_monomial::Plan],pcs::utils::hash::Digest512)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl52 : Declaration :=
  ⟨"snarks::packed_monomial::canonical::prefix::terminal",
   "snarks::packed_monomial::canonical::prefix::terminal<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::projected::Parameters,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>>",
   ["&[snarks::packed_monomial::Plan]", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]", "&pcs::matrix_weighted::whir::batchfold::projected::Parameters", "algebra::goldilocks::Goldilocks", "&[algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>]", "&snarks::packed_monomial::canonical::FusedPrefixMonomialProof<algebra::goldilocks::Goldilocks>", "usize"],
   "core::result::Result<(alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>)),snarks::packed_monomial::Error>",
   .result,false,some "28aa4630ad8d9eb98b9b4e4ba328d45247bcf740faf29913db8494777b1675fe"⟩

def decl53 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl54 : Declaration :=
  ⟨"snarks::packed_decomposition::canonical::gkr::is_goldilocks_radix8",
   "snarks::packed_decomposition::canonical::gkr::is_goldilocks_radix8<algebra::goldilocks::Goldilocks>",
   ["&snarks::packed_decomposition::Config"],
   "bool",
   .boolean,false,some "d94c5a2b641612cddda760479d01de9c0af0b46776f33312835f5ceccedbdb0f"⟩

def decl55 : Declaration :=
  ⟨"snarks::packed_decomposition::canonical::gkr::virtual_borrow_count",
   "snarks::packed_decomposition::canonical::gkr::virtual_borrow_count",
   ["usize", "bool", "bool", "usize"],
   "bool",
   .boolean,false,some "fadc219b553086a28dc710aa710917b9d627cb955157d59835910430c10cfe9a"⟩

def decl56 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl57 : Declaration :=
  ⟨"snarks::packed_decomposition::canonical::gkr::registry::ordered_sources",
   "snarks::packed_decomposition::canonical::gkr::registry::ordered_sources<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&[snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::batchfold::projected::Parameters>]", "&[snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::batchfold::projected::Parameters>]", "&pcs::matrix_weighted::whir::batchfold::projected::Parameters", "&[pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>]"],
   "alloc::vec::Vec<snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::batchfold::projected::Parameters>,alloc::alloc::Global>",
   .value,false,some "794c0b9a5a867f7e7ebd4e0fb1efe351b657df9bf75a65c81a2167c2ef30b060"⟩

def decl58 : Declaration :=
  ⟨"snarks::packed_decomposition::canonical::gkr::registry::virtual_requests",
   "snarks::packed_decomposition::canonical::gkr::registry::virtual_requests<algebra::goldilocks::Goldilocks>",
   ["&snarks::packed_decomposition::Config", "bool", "bool"],
   "core::result::Result<(alloc::vec::Vec<snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::vec::Vec<core::option::Option<snarks::packed_extension_lookup::canonical::gkr::VirtualLinear<algebra::goldilocks::Goldilocks>>,alloc::alloc::Global>),snarks::packed_decomposition::Error>",
   .result,false,some "c92d91eaa8705128cb251d7e066a0177b1e17a29551f2ac8986b562183bb65cf"⟩

def decl59 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(u64,u64,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(u64,u64,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl60 : Declaration :=
  ⟨"snarks::packed_decomposition::impl::new",
   "snarks::packed_decomposition::impl::new<algebra::goldilocks::Goldilocks>",
   ["u32", "usize", "usize"],
   "core::result::Result<snarks::packed_decomposition::Config,snarks::packed_decomposition::Error>",
   .result,false,some "e36e3967b7cbc370fd365850f19598ed2b7202c62db5ec938fbf07a9a9213657"⟩

def decl61 : Declaration :=
  ⟨"snarks::packed_decomposition::canonical::gkr::projection::split_point",
   "snarks::packed_decomposition::canonical::gkr::projection::split_point<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "usize", "usize"],
   "(alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>)",
   .value,false,some "71b1fb9473ec1a700343e418a565181e5da959ffbd3e0458542903a12ff12cf4"⟩

def decl62 : Declaration :=
  ⟨"snarks::packed_extension::scalar_query",
   "snarks::packed_extension::scalar_query<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["usize", "usize", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]"],
   "core::result::Result<algebra::matrix_weighted::BroadcastQuery<algebra::goldilocks::Goldilocks>,algebra::matrix_weighted::ShapeError>",
   .result,false,some "cb356fb11d8293d4418895844779d0878941c1714726408e43130e4f58351efa"⟩

def decl63 : Declaration :=
  ⟨"snarks::packed_decomposition::canonical::gkr::projection::matches",
   "snarks::packed_decomposition::canonical::gkr::projection::matches<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&algebra::matrix_weighted::BroadcastQuery<algebra::goldilocks::Goldilocks>", "usize", "usize", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "&[alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>]", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "core::result::Result<bool,algebra::matrix_weighted::ShapeError>",
   .result,false,some "994c2d681348310cee303a7f70d0aa3625433db91beafd857483fa5f63d28cd0"⟩

def decl64 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl65 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(u64,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(u64,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl66 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::checked::endpoint",
   "snarks::packed_key_switch::canonical::protocol::checked::endpoint<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&snarks::packed_key_switch::canonical::protocol::Parameters<pcs::matrix_weighted::whir::batchfold::projected::Parameters>", "&snarks::packed_key_switch::Config", "&[algebra::goldilocks::Goldilocks]", "&[algebra::goldilocks::Goldilocks]", "algebra::goldilocks::Goldilocks"],
   "core::result::Result<(alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,algebra::goldilocks::Goldilocks,algebra::matrix_weighted::PackedTable<algebra::goldilocks::Goldilocks>),snarks::packed_key_switch::Error>",
   .result,false,some "6e9f555504cd3a8c93bd6f90908be5996660234a69f013dcd196d265d513f1b0"⟩

def decl67 : Declaration :=
  ⟨"snarks::packed_key_switch::impl::digits",
   "snarks::packed_key_switch::impl::digits<algebra::goldilocks::Goldilocks>",
   ["&snarks::packed_key_switch::Config"],
   "core::result::Result<usize,snarks::packed_key_switch::Error>",
   .result,false,some "c1c824134073634dbfa2634d601c494d3bb69aa7f216086c45b6a4aaad25c989"⟩

def decl68 : Declaration :=
  ⟨"snarks::packed_key_switch::impl::decomposition",
   "snarks::packed_key_switch::impl::decomposition<algebra::goldilocks::Goldilocks>",
   ["&snarks::packed_key_switch::Config"],
   "core::result::Result<snarks::packed_decomposition::Config,snarks::packed_key_switch::Error>",
   .result,false,some "cca149f0f00e9abe528ab8f69ea9e39bb42b4a8e560a44001bf96e8bee31901b"⟩

def decl69 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::checked::known",
   "snarks::packed_key_switch::canonical::protocol::checked::known<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&pcs::matrix_weighted::whir::batchfold::projected::Parameters", "u32", "&algebra::matrix_weighted::PackedTable<algebra::goldilocks::Goldilocks>", "&[algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>]", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "core::result::Result<(),snarks::packed_key_switch::Error>",
   .result,true,some "91b3d29412552723931326555fd7a27939697ec61292a88b346f065a7c53cfb8"⟩

def decl70 : Declaration :=
  ⟨"snarks::packed_key_switch::product_shape_dimensions",
   "snarks::packed_key_switch::product_shape_dimensions<algebra::goldilocks::Goldilocks>",
   ["usize", "usize", "usize"],
   "sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>",
   .value,false,some "e4f1c193993d67045afb8446312b2699b1483ccb2bee3c1c58476f604da748c0"⟩

def decl71 : Declaration :=
  ⟨"snarks::packed_key_switch::extraction_shape_dimensions",
   "snarks::packed_key_switch::extraction_shape_dimensions<algebra::goldilocks::Goldilocks>",
   ["usize", "usize"],
   "sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>",
   .value,false,some "4dafbc8bdec4dfbbdd384cdd20d9277f810eea77a075833157288f6f8776dd8a"⟩

def decl72 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::checked::factors",
   "snarks::packed_key_switch::canonical::protocol::checked::factors<algebra::goldilocks::Goldilocks>",
   ["&snarks::packed_key_switch::Config", "usize", "usize", "&[algebra::goldilocks::Goldilocks]", "&[algebra::goldilocks::Goldilocks]", "algebra::goldilocks::Goldilocks", "&[algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>]", "&[algebra::goldilocks::Goldilocks]"],
   "core::result::Result<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,snarks::packed_key_switch::Error>",
   .result,false,some "817eaeb853ad91c2f972dff19aaa34a544ac041663e8a896e6896bd1cf005839"⟩

def decl73 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::query_values",
   "snarks::packed_key_switch::canonical::protocol::query_values<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>>",
   ["alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>", "&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>"],
   "(alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>)",
   .value,false,some "c5f94861bc2ecf91c5993824aac5d2c2ef49a1cfb98374c89806e67154e238e7"⟩

def decl74 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::query_values",
   "snarks::packed_key_switch::canonical::protocol::query_values<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>>",
   ["alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>", "&alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>"],
   "(alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>)",
   .value,false,some "c5f94861bc2ecf91c5993824aac5d2c2ef49a1cfb98374c89806e67154e238e7"⟩

def decl75 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::build_role2_virtual_stage_claims",
   "snarks::packed_key_switch::canonical::protocol::build_role2_virtual_stage_claims<algebra::goldilocks::Goldilocks>",
   ["usize", "usize", "usize", "(alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>)", "(alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>)", "(alloc::vec::Vec<usize,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>)", "(alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>)"],
   "core::result::Result<alloc::vec::Vec<pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,snarks::packed_key_switch::Error>",
   .result,false,some "5c5f3bb7b5936884660384f604c3832ab45ec529199797bfeb7c0d9f64250520"⟩

def decl76 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::checked::batch",
   "snarks::packed_key_switch::canonical::protocol::checked::batch<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&snarks::packed_key_switch::canonical::protocol::Parameters<pcs::matrix_weighted::whir::batchfold::projected::Parameters>", "&snarks::packed_key_switch::Config", "&[&[algebra::goldilocks::Goldilocks]]", "&[&[algebra::goldilocks::Goldilocks]]", "&[algebra::goldilocks::Goldilocks]"],
   "core::result::Result<(alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::vec::Vec<algebra::matrix_weighted::PackedTable<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>),snarks::packed_key_switch::Error>",
   .result,false,some "6a12d0cc2976403b4b0382ace6442b67b567142e682622e33d0540e1635dedcf"⟩

def decl77 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(u64,&snarks::packed_key_switch::ExpectedKey<pcs::utils::hash::Digest512>,usize,alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(u64,&snarks::packed_key_switch::ExpectedKey<pcs::utils::hash::Digest512>,usize,alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>,&alloc::vec::Vec<alloc::vec::Vec<pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl78 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::checked::all_known",
   "snarks::packed_key_switch::canonical::protocol::checked::all_known<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&pcs::matrix_weighted::whir::batchfold::projected::Parameters", "u32", "&[algebra::matrix_weighted::PackedTable<algebra::goldilocks::Goldilocks>]", "&[alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>]", "&[alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>]"],
   "core::result::Result<(),snarks::packed_key_switch::Error>",
   .result,true,some "3ebc116c77a7c2d21196c6e4a4060fc45426e72b3839eb01f5094264512d51b1"⟩

def decl79 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::key_inputs",
   "snarks::packed_key_switch::canonical::protocol::key_inputs<algebra::goldilocks::Goldilocks>",
   ["usize", "usize", "alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>", "&[alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>]"],
   "alloc::vec::Vec<pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>",
   .value,false,some "db846e2b006048ca40355118326f5337b21879c336df84ea86d0bc5305580023"⟩

def decl80 : Declaration :=
  ⟨"snarks::packed_key_switch::canonical::protocol::key_outputs",
   "snarks::packed_key_switch::canonical::protocol::key_outputs<algebra::goldilocks::Goldilocks,()>",
   ["usize", "usize", "alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>", "&[snarks::packed_key_switch::canonical::protocol::Extraction<algebra::goldilocks::Goldilocks,()>]"],
   "alloc::vec::Vec<pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>",
   .value,false,some "d5b2aac7464146b32f9611d19830968bc5bf9609c4f55a85e9c6fd456acc19c4"⟩

def decl81 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::stacked_oracles",
   "snarks::packed_extension_lookup::canonical::mult_gkr::stacked_oracles<pcs::utils::hash::Digest512,snarks::packed_extension_lookup::canonical::mult_gkr::StackedVirtualPcs<pcs::matrix_weighted::whir::batchfold::projected::Parameters>>",
   ["&snarks::packed_extension_lookup::canonical::mult_gkr::StackedVirtualPcs<pcs::matrix_weighted::whir::batchfold::projected::Parameters>", "&[pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>]"],
   "alloc::vec::Vec<snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,snarks::packed_extension_lookup::canonical::mult_gkr::StackedVirtualPcs<pcs::matrix_weighted::whir::batchfold::projected::Parameters>>,alloc::alloc::Global>",
   .value,false,some "65a53378c1ac4636333b3a1b5c13b925d42cb2c9d06ea2ea2186606093da0839"⟩

def decl82 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::canonical_requests",
   "snarks::packed_extension_lookup::canonical::mult_gkr::canonical_requests<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&[snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>]", "&pcs::matrix_weighted::whir::batchfold::projected::Parameters"],
   "core::result::Result<alloc::vec::Vec<snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,snarks::packed_extension_lookup::Error>",
   .result,false,some "fe11d27342b68b5354820d437db10240691c61412e3490f851e61e278fc5ad35"⟩

def decl83 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::used_slots",
   "snarks::packed_extension_lookup::canonical::mult_gkr::used_slots<algebra::goldilocks::Goldilocks>",
   ["usize", "&[snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>]", "&[core::option::Option<snarks::packed_extension_lookup::canonical::gkr::VirtualLinear<algebra::goldilocks::Goldilocks>>]"],
   "alloc::vec::Vec<bool,alloc::alloc::Global>",
   .value,false,some "658a6df5c7a808fc7109c2e3eea5b26bfadf9da8491f4232bc34b1a62f6dac61"⟩

def decl84 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,&[core::option::Option<snarks::packed_extension_lookup::canonical::gkr::VirtualLinear<algebra::goldilocks::Goldilocks>>]>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&&[core::option::Option<snarks::packed_extension_lookup::canonical::gkr::VirtualLinear<algebra::goldilocks::Goldilocks>>]"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl85 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::verifier::correct_totals",
   "snarks::packed_extension_lookup::canonical::mult_gkr::verifier::correct_totals<algebra::goldilocks::Goldilocks>",
   ["&[snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>]", "&[alloc::vec::Vec<u32,alloc::alloc::Global>]", "u64"],
   "bool",
   .boolean,false,some "6eaebecd7388882f8e9623df959cc487e1357b354d661b741f2f6fe0c8c53d67"⟩

def decl86 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(pcs::utils::hash::Digest512,&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>])>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(pcs::utils::hash::Digest512,&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>])"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl87 : Declaration :=
  ⟨"helper::transcript::impl::get_challenge",
   "helper::transcript::impl::get_challenge<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]"],
   "algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>",
   .value,false,some "0baa4a38ea2630481244353b02b89149b123e9e0ec597e928da02f87d7c0b97b"⟩

def decl88 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::verifier::project_terminal",
   "snarks::packed_extension_lookup::canonical::mult_gkr::verifier::project_terminal<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&algebra::matrix_weighted::BroadcastQuery<algebra::goldilocks::Goldilocks>", "usize", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "core::result::Result<alloc::vec::Vec<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::alloc::Global>,algebra::matrix_weighted::ShapeError>",
   .result,false,some "7b072e881cf002f4b37c170ae8913d61f7656081425546d28c5c5902516ef000"⟩

def decl89 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::verifier::terminal",
   "snarks::packed_extension_lookup::canonical::mult_gkr::verifier::terminal<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&[snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>]", "&[core::option::Option<snarks::packed_extension_lookup::canonical::gkr::VirtualLinear<algebra::goldilocks::Goldilocks>>]", "&[(usize,snarks::packed_extension_lookup::canonical::mult_gkr::verifier::Coin<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>)]", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]", "&[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>]"],
   "bool",
   .boolean,false,some "48c370916a82770ff49824392ad1789c8793fc51d8496eb01fdaed85e8409188"⟩

def decl90 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl91 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::selected_claims",
   "snarks::packed_extension_lookup::canonical::mult_gkr::selected_claims<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&pcs::matrix_weighted::whir::batchfold::projected::Parameters", "alloc::vec::Vec<usize,alloc::alloc::Global>", "&[algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>]", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "core::result::Result<(alloc::vec::Vec<usize,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),snarks::packed_extension_lookup::Error>",
   .result,false,some "4d4d8a18c50581c0a01a6c949e1caeb0ced2b4d70221fa902c4c8a1f93747a1b"⟩

def decl92 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::canonical_requests",
   "snarks::packed_extension_lookup::canonical::mult_gkr::canonical_requests<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,snarks::packed_extension_lookup::canonical::mult_gkr::StackedVirtualPcs<pcs::matrix_weighted::whir::batchfold::projected::Parameters>>",
   ["&[snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>]", "&snarks::packed_extension_lookup::canonical::mult_gkr::StackedVirtualPcs<pcs::matrix_weighted::whir::batchfold::projected::Parameters>"],
   "core::result::Result<alloc::vec::Vec<snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,snarks::packed_extension_lookup::Error>",
   .result,false,some "fe11d27342b68b5354820d437db10240691c61412e3490f851e61e278fc5ad35"⟩

def decl93 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::impl::validate_values",
   "snarks::packed_extension_lookup::canonical::mult_gkr::impl::validate_values<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&snarks::packed_extension_lookup::canonical::mult_gkr::StackedVirtualPcs<pcs::matrix_weighted::whir::batchfold::projected::Parameters>", "&[algebra::goldilocks::Goldilocks]"],
   "core::result::Result<(),snarks::packed_extension_lookup::Error>",
   .result,true,some "bf347001ab76bb8e6b0935052d50394cac775952d3cc3bb20f8b82440ff044fc"⟩

def decl94 : Declaration :=
  ⟨"snarks::packed_extension_lookup::canonical::mult_gkr::selected_claims",
   "snarks::packed_extension_lookup::canonical::mult_gkr::selected_claims<algebra::goldilocks::Goldilocks,pcs::utils::hash::Shake256Hash,snarks::packed_extension_lookup::canonical::mult_gkr::StackedVirtualPcs<pcs::matrix_weighted::whir::batchfold::projected::Parameters>>",
   ["&snarks::packed_extension_lookup::canonical::mult_gkr::StackedVirtualPcs<pcs::matrix_weighted::whir::batchfold::projected::Parameters>", "alloc::vec::Vec<usize,alloc::alloc::Global>", "&[algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>]", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "core::result::Result<(alloc::vec::Vec<usize,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>,alloc::alloc::Global>,alloc::alloc::Global>,alloc::vec::Vec<alloc::vec::Vec<alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>,alloc::alloc::Global>,alloc::alloc::Global>),snarks::packed_extension_lookup::Error>",
   .result,false,some "4d4d8a18c50581c0a01a6c949e1caeb0ced2b4d70221fa902c4c8a1f93747a1b"⟩

def decl95 : Declaration :=
  ⟨"sumcheck::packed::impl::validate",
   "sumcheck::packed::impl::validate<algebra::goldilocks::Goldilocks>",
   ["&sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>"],
   "core::result::Result<usize,sumcheck::error::Error>",
   .result,false,some "c8c6713ee8fd2964ce2a38d7a80377fad03fd355758d735b493b74cbba5a3280"⟩

def decl96 : Declaration :=
  ⟨"sumcheck::packed::proof_dimensions",
   "sumcheck::packed::proof_dimensions<algebra::goldilocks::Goldilocks>",
   ["usize", "usize", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "bool",
   .boolean,false,some "6fc01dc07b665eb96dd10c39cad81b4c2504c32ab56dca6b470f312dd01ad887"⟩

def decl97 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl98 : Declaration :=
  ⟨"sumcheck::packed::round_values",
   "sumcheck::packed::round_values<algebra::goldilocks::Goldilocks>",
   ["&[algebra::goldilocks::Goldilocks]", "&[algebra::goldilocks::Goldilocks]"],
   "alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>",
   .value,false,some "d02e90e02ac33392327eb0ab8f51329d5e82df07ab32d16e2c9fab3fbd89760e"⟩

def decl99 : Declaration :=
  ⟨"algebra::goldilocks::impl::eq",
   "algebra::goldilocks::impl::eq",
   ["&algebra::goldilocks::Goldilocks", "&algebra::goldilocks::Goldilocks"],
   "bool",
   .boolean,false,none⟩

def decl100 : Declaration :=
  ⟨"sumcheck::packed_zero::check_first",
   "sumcheck::packed_zero::check_first<algebra::goldilocks::Goldilocks>",
   ["&sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>", "usize", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "core::result::Result<(),sumcheck::error::Error>",
   .result,true,some "f0dbac95b8c8fd37fd49485f1b19dd11e5771b2444eda4d4d3e4b0e7ca629a43"⟩

def decl101 : Declaration :=
  ⟨"sumcheck::packed_zero::evaluate_public_equality",
   "sumcheck::packed_zero::evaluate_public_equality<algebra::goldilocks::Goldilocks>",
   ["usize", "&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]", "&[algebra::goldilocks::Goldilocks]", "&[algebra::matrix_weighted::MatrixPair<algebra::goldilocks::Goldilocks>]"],
   "alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>",
   .value,false,some "ebeefa986c618dd72c39e4c423542a8e2fb4fb19b7fb4399bb8e1e6d44c53000"⟩

def decl102 : Declaration :=
  ⟨"pcs::matrix_weighted::whir::batchfold::projected::impl::verify_deferred",
   "pcs::matrix_weighted::whir::batchfold::projected::impl::verify_deferred",
   ["&pcs::matrix_weighted::whir::batchfold::projected::Parameters", "&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>]", "&[pcs::matrix_weighted::backend::DeferredStageClaim<algebra::goldilocks::Goldilocks>]", "core::option::Option<&[pcs::whir::LiftRowLayout]>", "&pcs::matrix_weighted::whir::batchfold::projected::Proof"],
   "core::result::Result<(),pcs::whir::Error>",
   .result,true,some "6f1bc083a4639995bec5572202aeb9675f2827a6f224b03c2fccd1b462ee6678"⟩

def decl103 : Declaration :=
  ⟨"pcs::utils::hash::Hash::new",
   "pcs::utils::hash::Hash::new<pcs::utils::hash::Shake256Hash>",
   [],
   "pcs::utils::hash::Shake256Hash",
   .value,false,some "7c4c5d09ed8053e5a87e91fed6082de67e18a98bfebdb38cb89b74f82eb70c82"⟩

def decl104 : Declaration :=
  ⟨"pcs::utils::hash::Hash::new<Blake3Hash>",
   "pcs::utils::hash::Hash::new<pcs::utils::hash::Blake3Hash>",
   [],
   "pcs::utils::hash::Blake3Hash",
   .value,false,some "7c4c5d09ed8053e5a87e91fed6082de67e18a98bfebdb38cb89b74f82eb70c82"⟩

def decl105 : Declaration :=
  ⟨"digest::digest::impl::digest",
   "digest::digest::impl::digest<digest::core_api::wrapper::CoreWrapper<digest::core_api::ct_variable::CtVariableCoreWrapper<sha2::core_api::Sha512VarCore,typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UTerm,typenum::bit::B1>,typenum::bit::B0>,typenum::bit::B0>,typenum::bit::B0>,typenum::bit::B0>,typenum::bit::B0>,typenum::bit::B0>,sha2::OidSha512>>,alloc::vec::Vec<u8,alloc::alloc::Global>>",
   ["alloc::vec::Vec<u8,alloc::alloc::Global>"],
   "generic_array::GenericArray<u8,typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UInt<typenum::uint::UTerm,typenum::bit::B1>,typenum::bit::B0>,typenum::bit::B0>,typenum::bit::B0>,typenum::bit::B0>,typenum::bit::B0>,typenum::bit::B0>>",
   .value,false,none⟩

def decl106 : Declaration :=
  ⟨"pcs::utils::hash::impl::update_hash_value",
   "pcs::utils::hash::impl::update_hash_value",
   ["&mut pcs::utils::hash::Shake256Hash", "&[u8]"],
   "()",
   .value,true,some "c5b6cabd79efb9ceb4828c35f5d7fc59451241922ff336de7b98eea31b52054f"⟩

def decl107 : Declaration :=
  ⟨"pcs::utils::hash::impl::update_hash_value<Blake3Hash>",
   "pcs::utils::hash::impl::update_hash_value",
   ["&mut pcs::utils::hash::Blake3Hash", "&[u8]"],
   "()",
   .value,true,some "d5d229dca9d375f987e3242a284cf32c7feaa0ea8b1857c57ff5e2a472e7bf21"⟩

def decl108 : Declaration :=
  ⟨"pcs::utils::hash::impl::output_reset",
   "pcs::utils::hash::impl::output_reset",
   ["&mut pcs::utils::hash::Shake256Hash"],
   "pcs::utils::hash::Digest512",
   .value,false,some "7fe442bd0722a70033b9b5f22cc88d3dc6df21ca8355c8e4b1462e022e784a50"⟩

def decl109 : Declaration :=
  ⟨"pcs::utils::hash::impl::output_reset<Blake3Hash>",
   "pcs::utils::hash::impl::output_reset",
   ["&mut pcs::utils::hash::Blake3Hash"],
   "pcs::utils::hash::Digest512",
   .value,false,some "4ed91ff4b5e4449d9acd58bf269b92272e8076752c0656f2b57edffdf78e98b2"⟩

def decl110 : Declaration :=
  ⟨"helper::transcript::impl::new_classical_atomic_columns",
   "helper::transcript::impl::new_classical_atomic_columns<algebra::goldilocks::Goldilocks>",
   ["&[u8;64]"],
   "helper::transcript::Transcript<algebra::goldilocks::Goldilocks>",
   .value,false,some "61e918012cdf1f7bf69fa68b14ff6720d4286e0966fe9450fce61930e3645a32"⟩

def decl111 : Declaration :=
  ⟨"helper::transcript::impl::new_classical_atomic_zerocheck",
   "helper::transcript::impl::new_classical_atomic_zerocheck<algebra::goldilocks::Goldilocks>",
   ["&[u8;64]"],
   "helper::transcript::Transcript<algebra::goldilocks::Goldilocks>",
   .value,false,some "7654a38cd64c46bb0a01a9234ba05e7634865080be49e6ef7471ca5b608e0334"⟩

def decl112 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,pcs::classical_profile::ClassicalProfile>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&pcs::classical_profile::ClassicalProfile"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl113 : Declaration :=
  ⟨"helper::transcript::impl::new_classical_atomic_phases",
   "helper::transcript::impl::new_classical_atomic_phases<algebra::goldilocks::Goldilocks>",
   ["&[u8;64]"],
   "helper::transcript::Transcript<algebra::goldilocks::Goldilocks>",
   .value,false,some "6cb8ed76c6b3efbf6dee201a32fb103d8ccb0e539195d57dd0b867f73337cf79"⟩

def decl114 : Declaration :=
  ⟨"helper::transcript::impl::new_classical_atomic_ntt",
   "helper::transcript::impl::new_classical_atomic_ntt<algebra::goldilocks::Goldilocks>",
   ["&[u8;64]"],
   "helper::transcript::Transcript<algebra::goldilocks::Goldilocks>",
   .value,false,some "b351f793eda890cdeae2bddda9b6911f4dcb8cf52fddc55f89e5f28c1f5b3bab"⟩

def decl115 : Declaration :=
  ⟨"helper::transcript::impl::new_classical",
   "helper::transcript::impl::new_classical<algebra::goldilocks::Goldilocks>",
   ["&[u8;64]"],
   "helper::transcript::Transcript<algebra::goldilocks::Goldilocks>",
   .value,false,some "d6255d62ab887999a28d75f4e5824227947b7fb58f05a677715d41ad33cb5a0f"⟩

def decl116 : Declaration :=
  ⟨"snarks::packed_oracle::key_columns",
   "snarks::packed_oracle::key_columns<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::batchfold::projected::Parameters>",
   ["&pcs::matrix_weighted::whir::batchfold::projected::Parameters", "&[pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>]"],
   "alloc::vec::Vec<snarks::packed_oracle::CanonicalVerifierOracle<pcs::utils::hash::Digest512,pcs::matrix_weighted::whir::batchfold::projected::Parameters>,alloc::alloc::Global>",
   .value,false,some "14434eafbe8c71fbe6869515e02dfb23f641103c36b98208aa0cfe765e081604"⟩

def decl117 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&snarks::packed_decomposition::Config,alloc::string::String,usize,pcs::utils::hash::Digest512,pcs::utils::hash::Digest512,alloc::vec::Vec<(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&snarks::packed_decomposition::Config,alloc::string::String,usize,pcs::utils::hash::Digest512,pcs::utils::hash::Digest512,alloc::vec::Vec<(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl118 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&[u8],&snarks::packed_accumulator::Shape,&[algebra::goldilocks::Goldilocks],&[algebra::goldilocks::Goldilocks],[(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>);2])>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&[u8],&snarks::packed_accumulator::Shape,&[algebra::goldilocks::Goldilocks],&[algebra::goldilocks::Goldilocks],[(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>);2])"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl119 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&snarks::packed_monomial::Plan,algebra::goldilocks::Goldilocks,algebra::goldilocks::Goldilocks,pcs::utils::hash::Digest512,(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::vec::Vec<(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::alloc::Global>,alloc::vec::Vec<(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&snarks::packed_monomial::Plan,algebra::goldilocks::Goldilocks,algebra::goldilocks::Goldilocks,pcs::utils::hash::Digest512,(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::vec::Vec<(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::alloc::Global>,alloc::vec::Vec<(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl120 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>,alloc::vec::Vec<&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>,alloc::vec::Vec<&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl121 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>,alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,alloc::vec::Vec<&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>,alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,alloc::vec::Vec<&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl122 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&snarks::packed_key_switch::ExpectedKey<pcs::utils::hash::Digest512>,usize,alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&[algebra::goldilocks::Goldilocks],&[algebra::goldilocks::Goldilocks],algebra::goldilocks::Goldilocks,&[pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>])>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&snarks::packed_key_switch::ExpectedKey<pcs::utils::hash::Digest512>,usize,alloc::vec::Vec<pcs::utils::hash::Digest512,alloc::alloc::Global>,&[algebra::goldilocks::Goldilocks],&[algebra::goldilocks::Goldilocks],algebra::goldilocks::Goldilocks,&[pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>])"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl123 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(pcs::utils::hash::Digest512,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(pcs::utils::hash::Digest512,alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl124 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,&[snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>]>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&&[snarks::packed_extension_lookup::deferred::Request<algebra::goldilocks::Goldilocks>]"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl125 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,&[alloc::vec::Vec<u32,alloc::alloc::Global>]>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&&[alloc::vec::Vec<u32,alloc::alloc::Global>]"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl126 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,usize>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&usize"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl127 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,&[[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>;2]]>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&&[[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>;2]]"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl128 : Declaration :=
  ⟨"helper::transcript::impl::is_classical",
   "helper::transcript::impl::is_classical<algebra::goldilocks::Goldilocks>",
   ["&helper::transcript::Transcript<algebra::goldilocks::Goldilocks>"],
   "bool",
   .boolean,false,some "ad80383c7f95f33855505129ce759e01adae49731f0be9eb05dd4b6834fdd855"⟩

def decl129 : Declaration :=
  ⟨"helper::transcript::impl::finish_classical_child",
   "helper::transcript::impl::finish_classical_child<algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>"],
   "core::result::Result<(),&str>",
   .result,true,some "67d4ae2ce3309f40397068b6e45037a9ae26267e651a41104ea89b9b078fb046"⟩

def decl130 : Declaration :=
  ⟨"helper::transcript::impl::get_challenge_bytes",
   "helper::transcript::impl::get_challenge_bytes<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&mut [u8]"],
   "()",
   .value,true,some "8191e664e64681dd4c6123a253e0e72cd8ef277beeecaef4fede916793ab28c6"⟩

def decl131 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,[u8;32]>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&[u8;32]"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl132 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&sumcheck::packed::PackedShape<algebra::goldilocks::Goldilocks>"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl133 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&&[alloc::vec::Vec<algebra::goldilocks::Goldilocks,alloc::alloc::Global>]"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl134 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,&[algebra::goldilocks::Goldilocks]>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&&[algebra::goldilocks::Goldilocks]"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl135 : Declaration :=
  ⟨"helper::transcript::impl::fork_classical_extension",
   "helper::transcript::impl::fork_classical_extension<algebra::goldilocks::Goldilocks,algebra::goldilocks::Goldilocks,algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&[u8]"],
   "core::result::Result<helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>,&str>",
   .result,false,some "115f626879aa7809eba1015e3d6f5b6e215d6a975429afb53afe92552a499f1f"⟩

def decl136 : Declaration :=
  ⟨"helper::transcript::impl::get_challenge_bytes",
   "helper::transcript::impl::get_challenge_bytes<algebra::goldilocks::Goldilocks>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&mut [u8]"],
   "()",
   .value,true,some "8191e664e64681dd4c6123a253e0e72cd8ef277beeecaef4fede916793ab28c6"⟩

def decl137 : Declaration :=
  ⟨"helper::transcript::impl::new_direct_extension",
   "helper::transcript::impl::new_direct_extension<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,algebra::goldilocks::Goldilocks>",
   [],
   "helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>",
   .value,false,some "5515fbe343dae15dfded94305ba87ec3a8c2101a3c042ce0492a5d844808df85"⟩

def decl138 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,&[u8]>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&&[u8]"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl139 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(u64,&alloc::vec::Vec<[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>;2],alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(u64,&alloc::vec::Vec<[algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>;2],alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl140 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::goldilocks::Goldilocks,(&snarks::packed_tuple_lookup::Config<algebra::goldilocks::Goldilocks>,usize,pcs::utils::hash::Digest512,alloc::vec::Vec<(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::alloc::Global>)>",
   ["&mut helper::transcript::Transcript<algebra::goldilocks::Goldilocks>", "&[u8]", "&(&snarks::packed_tuple_lookup::Config<algebra::goldilocks::Goldilocks>,usize,pcs::utils::hash::Digest512,alloc::vec::Vec<(pcs::utils::hash::Digest512,&pcs::matrix_weighted::Commitment<pcs::utils::hash::Digest512>),alloc::alloc::Global>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def decl141 : Declaration :=
  ⟨"helper::transcript::impl::append_message",
   "helper::transcript::impl::append_message<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>,(u64,u64,&snarks::packed_extension_lookup::canonical::gkr::CubicPoly<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>)>",
   ["&mut helper::transcript::Transcript<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>", "&[u8]", "&(u64,u64,&snarks::packed_extension_lookup::canonical::gkr::CubicPoly<algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>>)"],
   "()",
   .value,true,some "7c3e51e5463d94aa488eb81283d7df506cc12f4e38880fd25d60e88efb2a9934"⟩

def atBlock : Nat → Nat → Option Link
  | 0 => fun -- v16
    | 0 => some ⟨1,8,decl0⟩
    | 2 => some ⟨2,9,decl1⟩
    | 12 => some ⟨3,8,decl0⟩
    | 19 => some ⟨5,15,decl2⟩
    | 23 => some ⟨6,15,decl2⟩
    | 30 => some ⟨7,17,decl3⟩
    | 35 => some ⟨8,8,decl0⟩
    | 44 => some ⟨10,21,decl4⟩
    | 48 => some ⟨11,22,decl5⟩
    | _ => none
  | 1 => fun -- batch16
    | 0 => some ⟨1,8,decl0⟩
    | 2 => some ⟨2,9,decl1⟩
    | 12 => some ⟨3,8,decl0⟩
    | 19 => some ⟨5,15,decl2⟩
    | 23 => some ⟨6,15,decl2⟩
    | 30 => some ⟨7,17,decl3⟩
    | 35 => some ⟨8,8,decl0⟩
    | 44 => some ⟨10,21,decl4⟩
    | 48 => some ⟨11,22,decl5⟩
    | _ => none
  | 2 => fun -- wired
    | 2 => some ⟨1,31,decl6⟩
    | _ => none
  | 3 => fun -- v17
    | 0 => some ⟨1,25,decl7⟩
    | _ => none
  | 4 => fun -- general
    | 0 => some ⟨1,8,decl0⟩
    | 2 => some ⟨2,9,decl1⟩
    | 12 => some ⟨3,8,decl0⟩
    | 19 => some ⟨5,15,decl2⟩
    | 23 => some ⟨6,15,decl2⟩
    | 30 => some ⟨7,17,decl3⟩
    | 35 => some ⟨8,8,decl0⟩
    | 44 => some ⟨10,21,decl4⟩
    | 48 => some ⟨11,22,decl5⟩
    | _ => none
  | 5 => fun -- direct
    | 26 => some ⟨4,74,decl8⟩
    | 36 => some ⟨5,78,decl9⟩
    | 42 => some ⟨6,80,decl10⟩
    | 52 => some ⟨28,84,decl11⟩
    | 60 => some ⟨29,85,decl12⟩
    | 75 => some ⟨7,88,decl13⟩
    | 76 => some ⟨8,89,decl14⟩
    | 78 => some ⟨9,90,decl15⟩
    | 99 => some ⟨11,96,decl16⟩
    | 141 => some ⟨25,110,decl17⟩
    | 157 => some ⟨24,114,decl18⟩
    | 175 => some ⟨27,118,decl19⟩
    | 231 => some ⟨17,131,decl20⟩
    | 244 => some ⟨18,134,decl21⟩
    | 254 => some ⟨26,135,decl22⟩
    | 276 => some ⟨23,142,decl23⟩
    | _ => none
  | 6 => fun -- fused
    | 50 => some ⟨18,78,decl9⟩
    | 56 => some ⟨19,80,decl10⟩
    | 66 => some ⟨26,84,decl11⟩
    | 74 => some ⟨27,85,decl12⟩
    | 87 => some ⟨23,159,decl24⟩
    | 104 => some ⟨5,161,decl25⟩
    | 132 => some ⟨4,74,decl8⟩
    | 193 => some ⟨8,110,decl17⟩
    | 195 => some ⟨4,74,decl8⟩
    | 221 => some ⟨10,183,decl26⟩
    | 229 => some ⟨4,74,decl8⟩
    | 244 => some ⟨25,118,decl19⟩
    | 274 => some ⟨22,189,decl27⟩
    | 286 => some ⟨24,190,decl28⟩
    | 307 => some ⟨20,192,decl29⟩
    | 325 => some ⟨21,195,decl30⟩
    | 378 => some ⟨17,142,decl23⟩
    | _ => none
  | 7 => fun -- prefixed
    | 34 => some ⟨25,78,decl9⟩
    | 40 => some ⟨26,80,decl10⟩
    | 50 => some ⟨32,84,decl11⟩
    | 58 => some ⟨33,85,decl12⟩
    | 63 => some ⟨31,118,decl19⟩
    | 112 => some ⟨29,572,decl31⟩
    | 115 => some ⟨4,74,decl8⟩
    | 117 => some ⟨5,574,decl32⟩
    | 149 => some ⟨6,577,decl33⟩
    | 217 => some ⟨9,110,decl17⟩
    | 219 => some ⟨4,74,decl8⟩
    | 245 => some ⟨11,183,decl26⟩
    | 253 => some ⟨4,74,decl8⟩
    | 302 => some ⟨22,486,decl34⟩
    | 310 => some ⟨15,587,decl35⟩
    | 329 => some ⟨16,590,decl36⟩
    | 360 => some ⟨34,594,decl37⟩
    | 364 => some ⟨30,595,decl38⟩
    | 395 => some ⟨27,192,decl29⟩
    | 428 => some ⟨28,195,decl30⟩
    | 440 => some ⟨23,486,decl34⟩
    | 450 => some ⟨17,587,decl35⟩
    | 529 => some ⟨24,142,decl23⟩
    | _ => none
  | 9 => fun -- relation
    | 8 => some ⟨3,287,decl39⟩
    | 17 => some ⟨7,740,decl40⟩
    | 56 => some ⟨5,287,decl39⟩
    | 92 => some ⟨2,416,decl41⟩
    | 114 => some ⟨6,756,decl42⟩
    | 120 => some ⟨8,757,decl43⟩
    | _ => none
  | 10 => fun -- accumulator
    | 0 => some ⟨1,388,decl44⟩
    | 13 => some ⟨3,392,decl45⟩
    | 26 => some ⟨4,394,decl46⟩
    | _ => none
  | 11 => fun -- monomial
    | 47 => some ⟨2,74,decl8⟩
    | 76 => some ⟨7,408,decl47⟩
    | 78 => some ⟨2,74,decl8⟩
    | 102 => some ⟨4,414,decl48⟩
    | 115 => some ⟨5,416,decl41⟩
    | 126 => some ⟨6,418,decl49⟩
    | _ => none
  | 12 => fun -- prefixMono
    | 39 => some ⟨1,1145,decl50⟩
    | 107 => some ⟨2,74,decl8⟩
    | 121 => some ⟨8,287,decl39⟩
    | 138 => some ⟨2,74,decl8⟩
    | 139 => some ⟨3,1150,decl51⟩
    | 147 => some ⟨9,408,decl47⟩
    | 170 => some ⟨5,1151,decl52⟩
    | 183 => some ⟨6,416,decl41⟩
    | 194 => some ⟨7,1153,decl53⟩
    | _ => none
  | 13 => fun -- pair
    | 6 => some ⟨2,80,decl10⟩
    | 20 => some ⟨3,366,decl54⟩
    | 32 => some ⟨4,367,decl55⟩
    | 37 => some ⟨5,368,decl56⟩
    | 49 => some ⟨7,369,decl57⟩
    | 51 => some ⟨8,370,decl58⟩
    | _ => none
  | 14 => fun -- batchPair
    | 13 => some ⟨10,80,decl10⟩
    | 21 => some ⟨4,366,decl54⟩
    | 62 => some ⟨1,502,decl59⟩
    | 73 => some ⟨5,308,decl60⟩
    | 91 => some ⟨6,370,decl58⟩
    | 144 => some ⟨7,512,decl61⟩
    | 152 => some ⟨8,513,decl62⟩
    | 178 => some ⟨9,517,decl63⟩
    | 189 => some ⟨3,520,decl64⟩
    | _ => none
  | 15 => fun -- single
    | 8 => some ⟨2,80,decl10⟩
    | 17 => some ⟨3,366,decl54⟩
    | 24 => some ⟨4,367,decl55⟩
    | 28 => some ⟨5,368,decl56⟩
    | 35 => some ⟨7,369,decl57⟩
    | 38 => some ⟨8,370,decl58⟩
    | _ => none
  | 16 => fun -- batchSingle
    | 13 => some ⟨10,80,decl10⟩
    | 21 => some ⟨4,366,decl54⟩
    | 44 => some ⟨1,1770,decl65⟩
    | 55 => some ⟨5,308,decl60⟩
    | 73 => some ⟨6,370,decl58⟩
    | 126 => some ⟨7,512,decl61⟩
    | 134 => some ⟨8,513,decl62⟩
    | 160 => some ⟨9,517,decl63⟩
    | 171 => some ⟨3,520,decl64⟩
    | _ => none
  | 19 => fun -- key
    | 0 => some ⟨24,941,decl66⟩
    | 38 => some ⟨3,947,decl67⟩
    | 68 => some ⟨4,74,decl8⟩
    | 69 => some ⟨4,74,decl8⟩
    | 80 => some ⟨5,953,decl68⟩
    | 101 => some ⟨7,756,decl42⟩
    | 111 => some ⟨25,957,decl69⟩
    | 150 => some ⟨19,965,decl70⟩
    | 166 => some ⟨18,114,decl18⟩
    | 189 => some ⟨20,973,decl71⟩
    | 218 => some ⟨26,977,decl72⟩
    | 228 => some ⟨12,416,decl41⟩
    | 247 => some ⟨22,980,decl73⟩
    | 249 => some ⟨23,981,decl74⟩
    | 252 => some ⟨13,982,decl75⟩
    | 272 => some ⟨14,134,decl21⟩
    | 282 => some ⟨21,135,decl22⟩
    | 288 => some ⟨17,142,decl23⟩
    | _ => none
  | 20 => fun -- keyBatch
    | 40 => some ⟨18,947,decl67⟩
    | 49 => some ⟨19,953,decl68⟩
    | 73 => some ⟨24,1075,decl76⟩
    | 107 => some ⟨5,1080,decl77⟩
    | 135 => some ⟨7,520,decl64⟩
    | 154 => some ⟨25,1085,decl78⟩
    | 199 => some ⟨4,74,decl8⟩
    | 202 => some ⟨4,74,decl8⟩
    | 244 => some ⟨9,965,decl70⟩
    | 246 => some ⟨4,74,decl8⟩
    | 272 => some ⟨11,183,decl26⟩
    | 280 => some ⟨4,74,decl8⟩
    | 295 => some ⟨13,973,decl71⟩
    | 322 => some ⟨22,1094,decl79⟩
    | 331 => some ⟨23,1096,decl80⟩
    | 347 => some ⟨20,192,decl29⟩
    | 365 => some ⟨21,195,decl30⟩
    | 378 => some ⟨17,142,decl23⟩
    | _ => none
  | 22 => fun -- stacked
    | 29 => some ⟨4,1040,decl81⟩
    | _ => none
  | 23 => fun -- algebra
    | 7 => some ⟨1,1328,decl82⟩
    | 45 => some ⟨20,1341,decl83⟩
    | 57 => some ⟨19,1344,decl84⟩
    | 82 => some ⟨3,1350,decl85⟩
    | 130 => some ⟨7,1360,decl86⟩
    | 135 => some ⟨8,906,decl87⟩
    | 165 => some ⟨12,513,decl62⟩
    | 167 => some ⟨11,74,decl8⟩
    | 190 => some ⟨13,1372,decl88⟩
    | 219 => some ⟨14,1377,decl89⟩
    | 221 => some ⟨15,1378,decl90⟩
    | 246 => some ⟨18,1383,decl91⟩
    | _ => none
  | 24 => fun -- stackedAlgebra
    | 7 => some ⟨1,1711,decl92⟩
    | 45 => some ⟨20,1341,decl83⟩
    | 57 => some ⟨19,1344,decl84⟩
    | 82 => some ⟨3,1350,decl85⟩
    | 130 => some ⟨7,1360,decl86⟩
    | 135 => some ⟨8,906,decl87⟩
    | 165 => some ⟨12,513,decl62⟩
    | 167 => some ⟨11,1722,decl93⟩
    | 190 => some ⟨13,1372,decl88⟩
    | 219 => some ⟨14,1377,decl89⟩
    | 221 => some ⟨15,1378,decl90⟩
    | 246 => some ⟨18,1727,decl94⟩
    | _ => none
  | 26 => fun -- packedRounds
    | 0 => some ⟨1,741,decl95⟩
    | 13 => some ⟨2,2043,decl96⟩
    | _ => none
  | 27 => fun -- packedVisits
    | 23 => some ⟨2,2590,decl97⟩
    | 26 => some ⟨3,486,decl34⟩
    | 34 => some ⟨4,2591,decl98⟩
    | 39 => some ⟨5,587,decl35⟩
    | _ => none
  | 28 => fun -- round
    | 11 => some ⟨1,1178,decl99⟩
    | _ => none
  | 29 => fun -- zeroRounds
    | 12 => some ⟨2,1440,decl100⟩
    | 77 => some ⟨6,1447,decl101⟩
    | _ => none
  | 30 => fun -- checks
    | 35 => some ⟨2,416,decl41⟩
    | _ => none
  | 35 => fun -- plainEntry
    | 0 => some ⟨1,454,decl102⟩
    | _ => none
  | 36 => fun -- liftEntry
    | 0 => some ⟨1,454,decl102⟩
    | _ => none
  | 37 => fun -- profileHash
    | 10 => some ⟨1,46,decl103⟩
    | 11 => some ⟨2,47,decl104⟩
    | 12 => some ⟨3,48,decl105⟩
    | 18 => some ⟨4,51,decl106⟩
    | 20 => some ⟨5,52,decl107⟩
    | 22 => some ⟨6,53,decl108⟩
    | 24 => some ⟨7,54,decl109⟩
    | _ => none
  | 38 => fun -- trustedParent
    | 14 => some ⟨2,57,decl110⟩
    | 20 => some ⟨4,58,decl111⟩
    | 23 => some ⟨6,59,decl112⟩
    | 27 => some ⟨7,60,decl113⟩
    | 36 => some ⟨10,61,decl114⟩
    | 38 => some ⟨11,62,decl115⟩
    | _ => none
  | 39 => fun -- helper2
    | 48 => some ⟨1,287,decl39⟩
    | 83 => some ⟨2,287,decl39⟩
    | 154 => some ⟨4,287,decl39⟩
    | _ => none
  | 40 => fun -- helper3
    | 0 => some ⟨1,287,decl39⟩
    | 29 => some ⟨2,287,decl39⟩
    | _ => none
  | 42 => fun -- mainOracles
    | 0 => some ⟨1,287,decl39⟩
    | 21 => some ⟨2,353,decl116⟩
    | _ => none
  | 43 => fun -- taus
    | 15 => some ⟨1,486,decl34⟩
    | 16 => some ⟨2,486,decl34⟩
    | _ => none
  | 46 => fun -- paramContexts
    | 12 => some ⟨1,287,decl39⟩
    | _ => none
  | 47 => fun -- virtualBind
    | 139 => some ⟨2,287,decl39⟩
    | 149 => some ⟨3,287,decl39⟩
    | 160 => some ⟨4,775,decl117⟩
    | _ => none
  | 48 => fun -- accBind
    | 75 => some ⟨1,287,decl39⟩
    | 85 => some ⟨2,287,decl39⟩
    | 98 => some ⟨3,812,decl118⟩
    | _ => none
  | 49 => fun -- helper12
    | 67 => some ⟨1,287,decl39⟩
    | 98 => some ⟨4,287,decl39⟩
    | 109 => some ⟨5,843,decl119⟩
    | _ => none
  | 50 => fun -- rotationStep
    | 2 => some ⟨3,89,decl14⟩
    | 4 => some ⟨4,90,decl15⟩
    | _ => none
  | 51 => fun -- matrixPoint
    | 4 => some ⟨1,486,decl34⟩
    | _ => none
  | 52 => fun -- helper15
    | 42 => some ⟨1,287,decl39⟩
    | _ => none
  | 55 => fun -- helper18
    | 36 => some ⟨1,1264,decl120⟩
    | 54 => some ⟨2,1267,decl121⟩
    | 55 => some ⟨3,287,decl39⟩
    | _ => none
  | 56 => fun -- helper19
    | 12 => some ⟨1,287,decl39⟩
    | _ => none
  | 57 => fun -- helper20
    | 0 => some ⟨1,287,decl39⟩
    | 21 => some ⟨2,287,decl39⟩
    | _ => none
  | 58 => fun -- inputBind
    | 34 => some ⟨3,1646,decl122⟩
    | _ => none
  | 59 => fun -- knownPoint
    | 0 => some ⟨1,287,decl39⟩
    | 14 => some ⟨2,1652,decl123⟩
    | _ => none
  | 60 => fun -- switchOracles
    | 0 => some ⟨1,287,decl39⟩
    | 21 => some ⟨2,353,decl116⟩
    | _ => none
  | 61 => fun -- stackDigest
    | 0 => some ⟨1,287,decl39⟩
    | 9 => some ⟨2,46,decl103⟩
    | 13 => some ⟨3,51,decl106⟩
    | 18 => some ⟨4,51,decl106⟩
    | 20 => some ⟨5,51,decl106⟩
    | 22 => some ⟨6,51,decl106⟩
    | 23 => some ⟨7,53,decl108⟩
    | _ => none
  | 62 => fun -- slotDigests
    | 10 => some ⟨1,46,decl103⟩
    | 12 => some ⟨2,51,decl106⟩
    | 16 => some ⟨3,51,decl106⟩
    | 18 => some ⟨4,51,decl106⟩
    | 19 => some ⟨5,53,decl108⟩
    | _ => none
  | 63 => fun -- helper26
    | 47 => some ⟨1,287,decl39⟩
    | 94 => some ⟨3,287,decl39⟩
    | _ => none
  | 66 => fun -- directPreflight
    | 23 => some ⟨1,1949,decl124⟩
    | _ => none
  | 67 => fun -- multChild
    | 0 => some ⟨1,1968,decl125⟩
    | _ => none
  | 68 => fun -- topProducts
    | 10 => some ⟨1,1975,decl126⟩
    | _ => none
  | 69 => fun -- startProducts
    | 0 => some ⟨1,1980,decl127⟩
    | 2 => some ⟨2,906,decl87⟩
    | _ => none
  | 71 => fun -- lookupFinish
    | 0 => some ⟨1,1484,decl128⟩
    | 3 => some ⟨2,1623,decl129⟩
    | 4 => some ⟨3,1566,decl130⟩
    | 8 => some ⟨4,1998,decl131⟩
    | _ => none
  | 72 => fun -- directUsed
    | 18 => some ⟨1,287,decl39⟩
    | _ => none
  | 73 => fun -- helper36
    | 28 => some ⟨1,2042,decl132⟩
    | _ => none
  | 74 => fun -- helper37
    | 10 => some ⟨1,486,decl34⟩
    | 24 => some ⟨2,486,decl34⟩
    | _ => none
  | 75 => fun -- helper38
    | 0 => some ⟨1,2048,decl133⟩
    | _ => none
  | 76 => fun -- stackedPreflight
    | 23 => some ⟨1,1949,decl124⟩
    | _ => none
  | 79 => fun -- extractStep
    | 30 => some ⟨3,977,decl72⟩
    | 39 => some ⟨2,416,decl41⟩
    | _ => none
  | 81 => fun -- lookupChild
    | 0 => some ⟨1,2538,decl134⟩
    | 2 => some ⟨2,1484,decl128⟩
    | 5 => some ⟨3,2111,decl135⟩
    | 6 => some ⟨4,2112,decl136⟩
    | 10 => some ⟨5,2114,decl137⟩
    | 16 => some ⟨6,2540,decl138⟩
    | _ => none
  | 83 => fun -- productLayer
    | 16 => some ⟨1,906,decl87⟩
    | 56 => some ⟨3,2560,decl139⟩
    | 58 => some ⟨4,906,decl87⟩
    | _ => none
  | 84 => fun -- helper47
    | 7 => some ⟨1,486,decl34⟩
    | 8 => some ⟨2,486,decl34⟩
    | 12 => some ⟨3,486,decl34⟩
    | 14 => some ⟨4,486,decl34⟩
    | 27 => some ⟨5,486,decl34⟩
    | 28 => some ⟨6,486,decl34⟩
    | _ => none
  | 85 => fun -- helper48
    | 4 => some ⟨1,2042,decl132⟩
    | 8 => some ⟨2,2538,decl134⟩
    | _ => none
  | 87 => fun -- directBind
    | 97 => some ⟨2,287,decl39⟩
    | 108 => some ⟨3,2912,decl140⟩
    | _ => none
  | 88 => fun -- tupleDraw
    | 0 => some ⟨1,906,decl87⟩
    | 9 => some ⟨2,906,decl87⟩
    | 16 => some ⟨3,906,decl87⟩
    | _ => none
  | 89 => fun -- productCubics
    | 14 => some ⟨1,2930,decl141⟩
    | 16 => some ⟨2,906,decl87⟩
    | _ => none
  | 90 => fun -- stackedBind
    | 108 => some ⟨3,2912,decl140⟩
    | _ => none
  | _ => fun _ => none

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller.External
