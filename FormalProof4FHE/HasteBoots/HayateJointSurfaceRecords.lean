module
public import FormalProof4FHE.HasteBoots.HayateRustRepresentation

@[expose] public section
/-!
# Monomorphized verifier proof types

Generated from the four Rust proof arguments by scripts/check-hayate-joint-surface.py.
Fields follow declaration order. The carrier is instantiated with the
concrete Goldilocks, sextic, digest, integer, array and vector types.
Every encoder includes a kernel-checked proof of injectivity.
-/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller.Records
open HayateRustRepresentation HayateRustCalls
noncomputable section
set_option maxHeartbeats 2400000
variable {α : Type} {c : Carrier}

-- pcs::matrix_weighted::Commitment
structure Commitment (c : Carrier) where
  root : c.digest

def Commitment.encode (e : Encoding α c) : Encoder α (Commitment c) where
  emit x := .fields [
    (e.digest).emit x.root]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      Commitment.mk.injEq] using h

-- sumcheck::packed::PackedProof
structure PackedProof (c : Carrier) where
  rounds : c.vec (c.vec (c.gold))

def PackedProof.encode (e : Encoding α c) : Encoder α (PackedProof c) where
  emit x := .fields [
    (e.vec (e.vec (e.gold))).emit x.rounds]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      PackedProof.mk.injEq] using h

-- sumcheck::packed_zero::ZeroProof
structure ZeroProof (c : Carrier) where
  first : c.vec (c.vec (c.gold))
  rest : PackedProof c

def ZeroProof.encode (e : Encoding α c) : Encoder α (ZeroProof c) where
  emit x := .fields [
    (e.vec (e.vec (e.gold))).emit x.first,
    (PackedProof.encode e).emit x.rest]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      ZeroProof.mk.injEq] using h

-- snarks::packed_relation::BatchedCanonicalRelationProof
structure BatchedCanonicalRelationProof (c : Carrier) where
  zero : ZeroProof c
  values : c.vec (c.vec (c.gold))
  opening : Unit

def BatchedCanonicalRelationProof.encode (e : Encoding α c) : Encoder α (BatchedCanonicalRelationProof c) where
  emit x := .fields [
    (ZeroProof.encode e).emit x.zero,
    (e.vec (e.vec (e.gold))).emit x.values,
    (unit).emit x.opening]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      BatchedCanonicalRelationProof.mk.injEq] using h

-- snarks::packed_extension_lookup::canonical::gkr::CubicPoly
structure CubicPoly (c : Carrier) where
  c0 : c.extension
  c1 : c.extension
  c2 : c.extension
  c3 : c.extension

def CubicPoly.encode (e : Encoding α c) : Encoder α (CubicPoly c) where
  emit x := .fields [
    (e.extension).emit x.c0,
    (e.extension).emit x.c1,
    (e.extension).emit x.c2,
    (e.extension).emit x.c3]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      CubicPoly.mk.injEq] using h

-- snarks::packed_extension_lookup::canonical::mult_gkr::LayerProof
structure LayerProof (c : Carrier) where
  sumcheck : c.vec (CubicPoly c)
  child_evals : c.vec (c.array2 (c.extension))

def LayerProof.encode (e : Encoding α c) : Encoder α (LayerProof c) where
  emit x := .fields [
    (e.vec (CubicPoly.encode e)).emit x.sumcheck,
    (e.vec (e.array2 (e.extension))).emit x.child_evals]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      LayerProof.mk.injEq] using h

-- snarks::packed_extension_lookup::canonical::mult_gkr::Proof
structure LookupProof (c : Carrier) where
  multiplicities : c.vec (c.vec (c.uint32))
  top_evals : c.vec (c.array2 (c.extension))
  layers : c.vec (LayerProof c)
  source_values : c.vec (c.vec (c.gold))
  source_opening : Unit

def LookupProof.encode (e : Encoding α c) : Encoder α (LookupProof c) where
  emit x := .fields [
    (e.vec (e.vec (e.uint32))).emit x.multiplicities,
    (e.vec (e.array2 (e.extension))).emit x.top_evals,
    (e.vec (LayerProof.encode e)).emit x.layers,
    (e.vec (e.vec (e.gold))).emit x.source_values,
    (unit).emit x.source_opening]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      LookupProof.mk.injEq] using h

-- snarks::packed_decomposition::canonical::gkr::VirtualMultProof
structure VirtualMultProof (c : Carrier) where
  borrow_commitments : c.vec (Commitment c)
  comparisons : LookupProof c

def VirtualMultProof.encode (e : Encoding α c) : Encoder α (VirtualMultProof c) where
  emit x := .fields [
    (e.vec (Commitment.encode e)).emit x.borrow_commitments,
    (LookupProof.encode e).emit x.comparisons]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      VirtualMultProof.mk.injEq] using h

-- snarks::packed_accumulator::VirtualCmuxProof
structure VirtualCmuxProof (c : Carrier) where
  input_acc_values : c.vec (c.vec (c.gold))
  sum_product_values : c.array2 (c.vec (c.gold))

def VirtualCmuxProof.encode (e : Encoding α c) : Encoder α (VirtualCmuxProof c) where
  emit x := .fields [
    (e.vec (e.vec (e.gold))).emit x.input_acc_values,
    (e.array2 (e.vec (e.gold))).emit x.sum_product_values]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      VirtualCmuxProof.mk.injEq] using h

-- snarks::packed_monomial::canonical::VirtualCmuxDeferredProof
structure VirtualCmuxDeferredProof (c : Carrier) where
  product : ZeroProof c
  input_acc_ntt_value : c.vec (c.gold)
  digit_a_ntt_values : c.vec (c.vec (c.gold))
  digit_b_ntt_values : c.vec (c.vec (c.gold))

def VirtualCmuxDeferredProof.encode (e : Encoding α c) : Encoder α (VirtualCmuxDeferredProof c) where
  emit x := .fields [
    (ZeroProof.encode e).emit x.product,
    (e.vec (e.gold)).emit x.input_acc_ntt_value,
    (e.vec (e.vec (e.gold))).emit x.digit_a_ntt_values,
    (e.vec (e.vec (e.gold))).emit x.digit_b_ntt_values]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      VirtualCmuxDeferredProof.mk.injEq] using h

-- pcs::matrix_weighted::whir::batchfold::projected::Directory
structure Directory (c : Carrier) where
  trees : c.vec (c.digest)
  slots : c.vec (c.uint32)
  sizes : c.vec (c.uint32)

def Directory.encode (e : Encoding α c) : Encoder α (Directory c) where
  emit x := .fields [
    (e.vec (e.digest)).emit x.trees,
    (e.vec (e.uint32)).emit x.slots,
    (e.vec (e.uint32)).emit x.sizes]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      Directory.mk.injEq] using h

-- pcs::utils::merkle_tree::MerkleMultiProof
structure MerkleMultiProof (c : Carrier) where
  aux_hashes : c.vec (c.digest)

def MerkleMultiProof.encode (e : Encoding α c) : Encoder α (MerkleMultiProof c) where
  emit x := .fields [
    (e.vec (e.digest)).emit x.aux_hashes]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      MerkleMultiProof.mk.injEq] using h

-- pcs::projected::Opening
structure Opening (c : Carrier) where
  symbols : c.vec (c.gold)
  path : MerkleMultiProof c

def Opening.encode (e : Encoding α c) : Encoder α (Opening c) where
  emit x := .fields [
    (e.vec (e.gold)).emit x.symbols,
    (MerkleMultiProof.encode e).emit x.path]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      Opening.mk.injEq] using h

-- pcs::projected::Round
structure Round (c : Carrier) where
  answers : c.vec (c.extension)
  polys : c.vec (c.array2 (c.extension))
  opening : Opening c

def Round.encode (e : Encoding α c) : Encoder α (Round c) where
  emit x := .fields [
    (e.vec (e.extension)).emit x.answers,
    (e.vec (e.array2 (e.extension))).emit x.polys,
    (Opening.encode e).emit x.opening]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      Round.mk.injEq] using h

-- pcs::projected::joint::Authentication
structure Authentication (c : Carrier) where
  answers : c.vec (c.extension)
  base : c.vec (Opening c)
  roots : c.vec (c.digest)
  extensions : c.vec (Round c)
  final_table : c.vec (c.extension)

def Authentication.encode (e : Encoding α c) : Encoder α (Authentication c) where
  emit x := .fields [
    (e.vec (e.extension)).emit x.answers,
    (e.vec (Opening.encode e)).emit x.base,
    (e.vec (e.digest)).emit x.roots,
    (e.vec (Round.encode e)).emit x.extensions,
    (e.vec (e.extension)).emit x.final_table]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      Authentication.mk.injEq] using h

-- pcs::matrix_weighted::whir::batchfold::projected::Proof
structure Proof (c : Carrier) where
  directory : Directory c
  physical : c.vec (c.vec (c.vec (c.vec (c.gold))))
  rounds : c.vec (c.array2 (c.extension))
  targets : c.vec (c.extension)
  authentication : Authentication c

def Proof.encode (e : Encoding α c) : Encoder α (Proof c) where
  emit x := .fields [
    (Directory.encode e).emit x.directory,
    (e.vec (e.vec (e.vec (e.vec (e.gold))))).emit x.physical,
    (e.vec (e.array2 (e.extension))).emit x.rounds,
    (e.vec (e.extension)).emit x.targets,
    (Authentication.encode e).emit x.authentication]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      Proof.mk.injEq] using h

-- snarks::packed_key_switch::canonical::protocol::Extraction
structure Extraction (c : Carrier) where
  zero : ZeroProof c
  value : c.vec (c.gold)
  opening : Unit

def Extraction.encode (e : Encoding α c) : Encoder α (Extraction c) where
  emit x := .fields [
    (ZeroProof.encode e).emit x.zero,
    (e.vec (e.gold)).emit x.value,
    (unit).emit x.opening]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      Extraction.mk.injEq] using h

-- snarks::packed_key_switch::canonical::protocol::VirtualDeferredBackendProof
structure VirtualDeferredBackendProof (c : Carrier) where
  coefficients : c.vec (Commitment c)
  input_digit_evals : c.vec (c.vec (c.gold))
  product : BatchedCanonicalRelationProof c
  decomposition : VirtualMultProof c
  extraction : Extraction c
  role2_opening : Proof c

def VirtualDeferredBackendProof.encode (e : Encoding α c) : Encoder α (VirtualDeferredBackendProof c) where
  emit x := .fields [
    (e.vec (Commitment.encode e)).emit x.coefficients,
    (e.vec (e.vec (e.gold))).emit x.input_digit_evals,
    (BatchedCanonicalRelationProof.encode e).emit x.product,
    (VirtualMultProof.encode e).emit x.decomposition,
    (Extraction.encode e).emit x.extraction,
    (Proof.encode e).emit x.role2_opening]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      VirtualDeferredBackendProof.mk.injEq] using h

-- snarks::packed_pbs::canonical::VirtualGkrPayload
structure VirtualGkrPayload (c : Carrier) where
  protocol_version : c.uint32
  coefficients : c.vec (Commitment c)
  input_accumulator : Commitment c
  final_accumulator : c.vec (c.gold)
  hadamard : BatchedCanonicalRelationProof c
  decomposition : VirtualMultProof c
  accumulator : VirtualCmuxProof c
  monomial : VirtualCmuxDeferredProof c
  role0_opening : Proof c
  key_switch : VirtualDeferredBackendProof c

def VirtualGkrPayload.encode (e : Encoding α c) : Encoder α (VirtualGkrPayload c) where
  emit x := .fields [
    (e.uint32).emit x.protocol_version,
    (e.vec (Commitment.encode e)).emit x.coefficients,
    (Commitment.encode e).emit x.input_accumulator,
    (e.vec (e.gold)).emit x.final_accumulator,
    (BatchedCanonicalRelationProof.encode e).emit x.hadamard,
    (VirtualMultProof.encode e).emit x.decomposition,
    (VirtualCmuxProof.encode e).emit x.accumulator,
    (VirtualCmuxDeferredProof.encode e).emit x.monomial,
    (Proof.encode e).emit x.role0_opening,
    (VirtualDeferredBackendProof.encode e).emit x.key_switch]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      VirtualGkrPayload.mk.injEq] using h

-- snarks::packed_pbs::canonical::classical::VirtualGkrProof
structure VirtualGkrProof (c : Carrier) where
  profile_id : c.digest
  payload : VirtualGkrPayload c
  _marker : Unit

def VirtualGkrProof.encode (e : Encoding α c) : Encoder α (VirtualGkrProof c) where
  emit x := .fields [
    (wrapped e.digest).emit x.profile_id,
    (VirtualGkrPayload.encode e).emit x.payload,
    (unit).emit x._marker]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      VirtualGkrProof.mk.injEq] using h

-- snarks::packed_key_switch::canonical::protocol::SharedKeyFoldedRelationProof
structure SharedKeyFoldedRelationProof (c : Carrier) where
  checks : c.vec (ZeroProof c)
  key_values : c.vec (c.vec (c.vec (c.gold)))
  gate_coeff_ntt_values : c.vec (c.vec (c.vec (c.vec (c.gold))))

def SharedKeyFoldedRelationProof.encode (e : Encoding α c) : Encoder α (SharedKeyFoldedRelationProof c) where
  emit x := .fields [
    (e.vec (ZeroProof.encode e)).emit x.checks,
    (e.vec (e.vec (e.vec (e.gold)))).emit x.key_values,
    (e.vec (e.vec (e.vec (e.vec (e.gold))))).emit x.gate_coeff_ntt_values]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      SharedKeyFoldedRelationProof.mk.injEq] using h

-- snarks::packed_decomposition::canonical::gkr::FusedBatchVirtualMultProof
structure FusedBatchVirtualMultProof (c : Carrier) where
  borrow_commitments_per_gate : c.vec (c.vec (Commitment c))
  comparisons : LookupProof c
  per_gate_evals : c.vec (c.vec (c.vec (c.gold)))

def FusedBatchVirtualMultProof.encode (e : Encoding α c) : Encoder α (FusedBatchVirtualMultProof c) where
  emit x := .fields [
    (e.vec (e.vec (Commitment.encode e))).emit x.borrow_commitments_per_gate,
    (LookupProof.encode e).emit x.comparisons,
    (e.vec (e.vec (e.vec (e.gold)))).emit x.per_gate_evals]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      FusedBatchVirtualMultProof.mk.injEq] using h

-- snarks::packed_key_switch::canonical::protocol::BatchedVirtualFusedBackendProof
structure BatchedVirtualFusedBackendProof (c : Carrier) where
  coefficients_per_gate : c.vec (c.vec (Commitment c))
  input_digit_evals_per_gate : c.vec (c.vec (c.vec (c.gold)))
  fused_product : SharedKeyFoldedRelationProof c
  fused_decomposition : FusedBatchVirtualMultProof c
  extractions_per_gate : c.vec (Extraction c)
  role2_opening : Proof c

def BatchedVirtualFusedBackendProof.encode (e : Encoding α c) : Encoder α (BatchedVirtualFusedBackendProof c) where
  emit x := .fields [
    (e.vec (e.vec (Commitment.encode e))).emit x.coefficients_per_gate,
    (e.vec (e.vec (e.vec (e.gold)))).emit x.input_digit_evals_per_gate,
    (SharedKeyFoldedRelationProof.encode e).emit x.fused_product,
    (FusedBatchVirtualMultProof.encode e).emit x.fused_decomposition,
    (e.vec (Extraction.encode e)).emit x.extractions_per_gate,
    (Proof.encode e).emit x.role2_opening]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      BatchedVirtualFusedBackendProof.mk.injEq] using h

-- snarks::packed_pbs::canonical::BatchedVirtualGkrPayload
structure BatchedVirtualGkrPayload (c : Carrier) where
  protocol_version : c.uint32
  coefficients_per_gate : c.vec (c.vec (Commitment c))
  input_accumulators_per_gate : c.vec (Commitment c)
  final_accumulators_per_gate : c.vec (c.vec (c.gold))
  fused_hadamard : SharedKeyFoldedRelationProof c
  fused_decomposition : FusedBatchVirtualMultProof c
  accumulators_per_gate : c.vec (VirtualCmuxProof c)
  monomials_per_gate : c.vec (VirtualCmuxDeferredProof c)
  role0_opening : Proof c
  key_switches : BatchedVirtualFusedBackendProof c

def BatchedVirtualGkrPayload.encode (e : Encoding α c) : Encoder α (BatchedVirtualGkrPayload c) where
  emit x := .fields [
    (e.uint32).emit x.protocol_version,
    (e.vec (e.vec (Commitment.encode e))).emit x.coefficients_per_gate,
    (e.vec (Commitment.encode e)).emit x.input_accumulators_per_gate,
    (e.vec (e.vec (e.gold))).emit x.final_accumulators_per_gate,
    (SharedKeyFoldedRelationProof.encode e).emit x.fused_hadamard,
    (FusedBatchVirtualMultProof.encode e).emit x.fused_decomposition,
    (e.vec (VirtualCmuxProof.encode e)).emit x.accumulators_per_gate,
    (e.vec (VirtualCmuxDeferredProof.encode e)).emit x.monomials_per_gate,
    (Proof.encode e).emit x.role0_opening,
    (BatchedVirtualFusedBackendProof.encode e).emit x.key_switches]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      BatchedVirtualGkrPayload.mk.injEq] using h

-- snarks::packed_pbs::canonical::classical::BatchedVirtualGkrProof
structure BatchedVirtualGkrProof (c : Carrier) where
  profile_id : c.digest
  payload : BatchedVirtualGkrPayload c
  _marker : Unit

def BatchedVirtualGkrProof.encode (e : Encoding α c) : Encoder α (BatchedVirtualGkrProof c) where
  emit x := .fields [
    (wrapped e.digest).emit x.profile_id,
    (BatchedVirtualGkrPayload.encode e).emit x.payload,
    (unit).emit x._marker]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      BatchedVirtualGkrProof.mk.injEq] using h

-- snarks::packed_monomial::canonical::FusedPrefixMonomialProof
structure FusedPrefixMonomialProof (c : Carrier) where
  product : ZeroProof c
  co2d_gt_ntt_values : c.vec (c.vec (c.vec (c.gold)))
  digit_a_ntt_values : c.vec (c.vec (c.vec (c.gold)))
  digit_b_ntt_values : c.vec (c.vec (c.vec (c.gold)))

def FusedPrefixMonomialProof.encode (e : Encoding α c) : Encoder α (FusedPrefixMonomialProof c) where
  emit x := .fields [
    (ZeroProof.encode e).emit x.product,
    (e.vec (e.vec (e.vec (e.gold)))).emit x.co2d_gt_ntt_values,
    (e.vec (e.vec (e.vec (e.gold)))).emit x.digit_a_ntt_values,
    (e.vec (e.vec (e.vec (e.gold)))).emit x.digit_b_ntt_values]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      FusedPrefixMonomialProof.mk.injEq] using h

-- snarks::packed_pbs::canonical::PrefixVirtualGkrPayload
structure PrefixVirtualGkrPayload (c : Carrier) where
  protocol_version : c.uint32
  num_gates : c.uint32
  coefficients_per_gate : c.vec (c.vec (Commitment c))
  final_accumulators_per_gate : c.vec (c.vec (c.gold))
  fused_hadamard : SharedKeyFoldedRelationProof c
  fused_decomposition : FusedBatchVirtualMultProof c
  fused_monomial : FusedPrefixMonomialProof c
  role0_opening : Proof c
  key_switches : BatchedVirtualFusedBackendProof c

def PrefixVirtualGkrPayload.encode (e : Encoding α c) : Encoder α (PrefixVirtualGkrPayload c) where
  emit x := .fields [
    (e.uint32).emit x.protocol_version,
    (e.uint32).emit x.num_gates,
    (e.vec (e.vec (Commitment.encode e))).emit x.coefficients_per_gate,
    (e.vec (e.vec (e.gold))).emit x.final_accumulators_per_gate,
    (SharedKeyFoldedRelationProof.encode e).emit x.fused_hadamard,
    (FusedBatchVirtualMultProof.encode e).emit x.fused_decomposition,
    (FusedPrefixMonomialProof.encode e).emit x.fused_monomial,
    (Proof.encode e).emit x.role0_opening,
    (BatchedVirtualFusedBackendProof.encode e).emit x.key_switches]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      PrefixVirtualGkrPayload.mk.injEq] using h

-- snarks::packed_pbs::canonical::classical::PrefixVirtualGkrProof
structure PrefixVirtualGkrProof (c : Carrier) where
  profile_id : c.digest
  payload : PrefixVirtualGkrPayload c
  _marker : Unit

def PrefixVirtualGkrProof.encode (e : Encoding α c) : Encoder α (PrefixVirtualGkrProof c) where
  emit x := .fields [
    (wrapped e.digest).emit x.profile_id,
    (PrefixVirtualGkrPayload.encode e).emit x.payload,
    (unit).emit x._marker]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      PrefixVirtualGkrProof.mk.injEq] using h

-- snarks::packed_pbs::canonical::classical::WiredPrefixVirtualGkrProof
structure WiredPrefixVirtualGkrProof (c : Carrier) where
  gate_outputs : c.vec ((c.vec c.gold × c.gold))
  v17_proof : PrefixVirtualGkrProof c

def WiredPrefixVirtualGkrProof.encode (e : Encoding α c) : Encoder α (WiredPrefixVirtualGkrProof c) where
  emit x := .fields [
    (e.vec (e.ciphertext)).emit x.gate_outputs,
    (PrefixVirtualGkrProof.encode e).emit x.v17_proof]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      WiredPrefixVirtualGkrProof.mk.injEq] using h

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller.Records
