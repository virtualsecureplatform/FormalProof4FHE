module
public import FormalProof4FHE.HasteBoots.HayateRustRepresentation

@[expose] public section
/-!
# Monomorphized verifier proof types

Generated from the four Rust proof arguments by scripts/check-hayate-source.py.
Fields follow declaration order. The carrier is instantiated with the
concrete Goldilocks, sextic, digest, integer, array and vector types.
Every encoder includes a kernel-checked proof of injectivity.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSource.Proofs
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

-- pcs::whir::SharedZkMaskOpening
structure SharedZkMaskOpening (c : Carrier) where
  mask_tree_root : c.digest
  mask_claim : c.extension
  mask_blocks : c.vec (c.vec (c.gold))
  mask_multiproof : MerkleMultiProof c

def SharedZkMaskOpening.encode (e : Encoding α c) : Encoder α (SharedZkMaskOpening c) where
  emit x := .fields [
    (e.digest).emit x.mask_tree_root,
    (e.extension).emit x.mask_claim,
    (e.vec (e.vec (e.gold))).emit x.mask_blocks,
    (MerkleMultiProof.encode e).emit x.mask_multiproof]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      SharedZkMaskOpening.mk.injEq] using h

-- pcs::whir::SumcheckPoly
structure SumcheckPoly (c : Carrier) where
  c0 : c.extension
  c1 : c.extension
  c2 : c.extension

def SumcheckPoly.encode (e : Encoding α c) : Encoder α (SumcheckPoly c) where
  emit x := .fields [
    (e.extension).emit x.c0,
    (e.extension).emit x.c1,
    (e.extension).emit x.c2]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      SumcheckPoly.mk.injEq] using h

-- pcs::whir::LiftExtMultiOpening
structure LiftExtMultiOpening (c : Carrier) where
  blocks : c.vec (c.vec (c.extension))
  multiproof : MerkleMultiProof c

def LiftExtMultiOpening.encode (e : Encoding α c) : Encoder α (LiftExtMultiOpening c) where
  emit x := .fields [
    (e.vec (e.vec (e.extension))).emit x.blocks,
    (MerkleMultiProof.encode e).emit x.multiproof]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      LiftExtMultiOpening.mk.injEq] using h

-- pcs::whir::LiftRoundProof
structure LiftRoundProof (c : Carrier) where
  root : c.digest
  ood_eval : c.extension
  beep_extra_ood_evals : c.vec (c.extension)
  beep_fold_halves : c.vec (c.vec (c.extension))
  ext_opening : Option (LiftExtMultiOpening c)
  sumcheck : c.vec (SumcheckPoly c)
  pow_nonce : c.uint64

def LiftRoundProof.encode (e : Encoding α c) : Encoder α (LiftRoundProof c) where
  emit x := .fields [
    (e.digest).emit x.root,
    (e.extension).emit x.ood_eval,
    (e.vec (e.extension)).emit x.beep_extra_ood_evals,
    (e.vec (e.vec (e.extension))).emit x.beep_fold_halves,
    (optional (LiftExtMultiOpening.encode e)).emit x.ext_opening,
    (e.vec (SumcheckPoly.encode e)).emit x.sumcheck,
    (e.uint64).emit x.pow_nonce]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      LiftRoundProof.mk.injEq] using h

-- pcs::whir::SharedMultiRootProof
structure SharedMultiRootProof (c : Carrier) where
  tree_roots : c.vec (c.digest)
  group_indices : c.vec (c.uint32)
  group_sizes : c.vec (c.uint32)
  zk_mask : Option (SharedZkMaskOpening c)
  initial_sumcheck : c.vec (SumcheckPoly c)
  base_blocks : c.vec (c.vec (c.vec (c.gold)))
  base_multiproofs : c.vec (MerkleMultiProof c)
  rounds : c.vec (LiftRoundProof c)
  final_poly : c.vec (c.extension)
  final_ext_opening : Option (LiftExtMultiOpening c)
  pow_nonce : c.uint64

def SharedMultiRootProof.encode (e : Encoding α c) : Encoder α (SharedMultiRootProof c) where
  emit x := .fields [
    (e.vec (e.digest)).emit x.tree_roots,
    (e.vec (e.uint32)).emit x.group_indices,
    (e.vec (e.uint32)).emit x.group_sizes,
    (optional (SharedZkMaskOpening.encode e)).emit x.zk_mask,
    (e.vec (SumcheckPoly.encode e)).emit x.initial_sumcheck,
    (e.vec (e.vec (e.vec (e.gold)))).emit x.base_blocks,
    (e.vec (MerkleMultiProof.encode e)).emit x.base_multiproofs,
    (e.vec (LiftRoundProof.encode e)).emit x.rounds,
    (e.vec (e.extension)).emit x.final_poly,
    (optional (LiftExtMultiOpening.encode e)).emit x.final_ext_opening,
    (e.uint64).emit x.pow_nonce]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      SharedMultiRootProof.mk.injEq] using h

-- pcs::whir::LiftZkOpening
structure LiftZkOpening (c : Carrier) where
  mask_tree_root : c.digest
  mask_eval_claim : c.extension
  mask_deep_eval : c.extension
  mask_deep_eval_2 : c.extension
  mask_extra_deep_evals : c.vec (c.extension)
  combined_tail : c.vec (c.extension)
  mask_column_values : c.vec (c.vec (c.gold))
  mask_multiproof : MerkleMultiProof c
  tail_evals : c.vec (c.extension)
  tail_batch_quotient : c.vec (c.extension)

def LiftZkOpening.encode (e : Encoding α c) : Encoder α (LiftZkOpening c) where
  emit x := .fields [
    (e.digest).emit x.mask_tree_root,
    (e.extension).emit x.mask_eval_claim,
    (e.extension).emit x.mask_deep_eval,
    (e.extension).emit x.mask_deep_eval_2,
    (e.vec (e.extension)).emit x.mask_extra_deep_evals,
    (e.vec (e.extension)).emit x.combined_tail,
    (e.vec (e.vec (e.gold))).emit x.mask_column_values,
    (MerkleMultiProof.encode e).emit x.mask_multiproof,
    (e.vec (e.extension)).emit x.tail_evals,
    (e.vec (e.extension)).emit x.tail_batch_quotient]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      LiftZkOpening.mk.injEq] using h

-- pcs::whir::LiftMultiRootProof
structure LiftMultiRootProof (c : Carrier) where
  tree_roots : c.vec (c.digest)
  group_indices : c.vec (c.uint32)
  group_sizes : c.vec (c.uint32)
  batch_deep_evals : c.vec (c.vec (c.extension))
  batch_deep_evals_2 : c.vec (c.vec (c.extension))
  beep_extra_deep_evals : c.vec (c.vec (c.vec (c.extension)))
  initial_sumcheck : c.vec (SumcheckPoly c)
  column_values : c.vec (c.vec (c.vec (c.gold)))
  column_multiproofs : c.vec (MerkleMultiProof c)
  rounds : c.vec (LiftRoundProof c)
  final_poly : c.vec (c.extension)
  final_ext_opening : Option (LiftExtMultiOpening c)
  pow_nonce : c.uint64
  zk_opening : Option (LiftZkOpening c)

def LiftMultiRootProof.encode (e : Encoding α c) : Encoder α (LiftMultiRootProof c) where
  emit x := .fields [
    (e.vec (e.digest)).emit x.tree_roots,
    (e.vec (e.uint32)).emit x.group_indices,
    (e.vec (e.uint32)).emit x.group_sizes,
    (e.vec (e.vec (e.extension))).emit x.batch_deep_evals,
    (e.vec (e.vec (e.extension))).emit x.batch_deep_evals_2,
    (e.vec (e.vec (e.vec (e.extension)))).emit x.beep_extra_deep_evals,
    (e.vec (SumcheckPoly.encode e)).emit x.initial_sumcheck,
    (e.vec (e.vec (e.vec (e.gold)))).emit x.column_values,
    (e.vec (MerkleMultiProof.encode e)).emit x.column_multiproofs,
    (e.vec (LiftRoundProof.encode e)).emit x.rounds,
    (e.vec (e.extension)).emit x.final_poly,
    (optional (LiftExtMultiOpening.encode e)).emit x.final_ext_opening,
    (e.uint64).emit x.pow_nonce,
    (optional (LiftZkOpening.encode e)).emit x.zk_opening]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      LiftMultiRootProof.mk.injEq] using h

-- pcs::matrix_weighted::whir::LiftMultiMatrixProof
structure LiftMultiMatrixProof (c : Carrier) where
  row_evals : c.vec (c.vec (c.vec (c.gold)))
  lift_proof : LiftMultiRootProof c

def LiftMultiMatrixProof.encode (e : Encoding α c) : Encoder α (LiftMultiMatrixProof c) where
  emit x := .fields [
    (e.vec (e.vec (e.vec (e.gold)))).emit x.row_evals,
    (LiftMultiRootProof.encode e).emit x.lift_proof]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      LiftMultiMatrixProof.mk.injEq] using h

-- pcs::matrix_weighted::whir::DeferredPlainMultiMatrixProof
structure DeferredPlainMultiMatrixProof (c : Carrier) where
  cross_evals : c.vec (c.extension)
  shared_proof : SharedMultiRootProof c

def DeferredPlainMultiMatrixProof.encode (e : Encoding α c) : Encoder α (DeferredPlainMultiMatrixProof c) where
  emit x := .fields [
    (e.vec (e.extension)).emit x.cross_evals,
    (SharedMultiRootProof.encode e).emit x.shared_proof]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      DeferredPlainMultiMatrixProof.mk.injEq] using h

-- pcs::matrix_weighted::whir::DeferredLiftMultiMatrixProof
structure DeferredLiftMultiMatrixProof (c : Carrier) where
  row_evals : c.vec (c.vec (c.vec (c.vec (c.gold))))
  cross_evals : c.vec (c.vec (c.extension))
  lift_proof : LiftMultiRootProof c

def DeferredLiftMultiMatrixProof.encode (e : Encoding α c) : Encoder α (DeferredLiftMultiMatrixProof c) where
  emit x := .fields [
    (e.vec (e.vec (e.vec (e.vec (e.gold))))).emit x.row_evals,
    (e.vec (e.vec (e.extension))).emit x.cross_evals,
    (LiftMultiRootProof.encode e).emit x.lift_proof]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      DeferredLiftMultiMatrixProof.mk.injEq] using h

-- pcs::matrix_weighted::whir::DeferredPlainBlindedMultiMatrixProof
structure DeferredPlainBlindedMultiMatrixProof (c : Carrier) where
  masked_cross_evals : c.vec (c.extension)
  sigma_otp : c.extension
  shared_proof : SharedMultiRootProof c

def DeferredPlainBlindedMultiMatrixProof.encode (e : Encoding α c) : Encoder α (DeferredPlainBlindedMultiMatrixProof c) where
  emit x := .fields [
    (e.vec (e.extension)).emit x.masked_cross_evals,
    (e.extension).emit x.sigma_otp,
    (SharedMultiRootProof.encode e).emit x.shared_proof]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      DeferredPlainBlindedMultiMatrixProof.mk.injEq] using h

-- pcs::matrix_weighted::whir::DeferredLiftBlindedMultiMatrixProof
structure DeferredLiftBlindedMultiMatrixProof (c : Carrier) where
  masked_row_evals : c.vec (c.vec (c.vec (c.vec (c.gold))))
  masked_cross_evals : c.vec (c.vec (c.extension))
  y_eval_otp : c.extension
  lift_proof : LiftMultiRootProof c

def DeferredLiftBlindedMultiMatrixProof.encode (e : Encoding α c) : Encoder α (DeferredLiftBlindedMultiMatrixProof c) where
  emit x := .fields [
    (e.vec (e.vec (e.vec (e.vec (e.gold))))).emit x.masked_row_evals,
    (e.vec (e.vec (e.extension))).emit x.masked_cross_evals,
    (e.extension).emit x.y_eval_otp,
    (LiftMultiRootProof.encode e).emit x.lift_proof]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      DeferredLiftBlindedMultiMatrixProof.mk.injEq] using h

-- pcs::matrix_weighted::whir::batchfold::BatchFoldProof
structure BatchFoldProof (c : Carrier) where
  row_evals : c.vec (c.vec (c.vec (c.vec (c.gold))))
  rounds : c.vec (c.array2 (c.extension))
  openings : c.vec (c.vec (c.extension))
  lift_proof : LiftMultiRootProof c

def BatchFoldProof.encode (e : Encoding α c) : Encoder α (BatchFoldProof c) where
  emit x := .fields [
    (e.vec (e.vec (e.vec (e.vec (e.gold))))).emit x.row_evals,
    (e.vec (e.array2 (e.extension))).emit x.rounds,
    (e.vec (e.vec (e.extension))).emit x.openings,
    (LiftMultiRootProof.encode e).emit x.lift_proof]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      BatchFoldProof.mk.injEq] using h

-- pcs::whir::ZkProof
structure ZkProof (c : Carrier) where
  logical_vars : c.uint32
  whir_proof : SharedMultiRootProof c

def ZkProof.encode (e : Encoding α c) : Encoder α (ZkProof c) where
  emit x := .fields [
    (e.uint32).emit x.logical_vars,
    (SharedMultiRootProof.encode e).emit x.whir_proof]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      ZkProof.mk.injEq] using h

-- pcs::matrix_weighted::whir::batchfold::ZkBatchFoldProof
structure ZkBatchFoldProof (c : Carrier) where
  row_evals : c.vec (c.vec (c.vec (c.vec (c.gold))))
  mask_commitment : c.digest
  mask_sum : c.extension
  rounds : c.vec (c.array2 (c.extension))
  mask_eval : c.extension
  mask_opening : ZkProof c
  openings : c.vec (c.vec (c.extension))
  lift_proof : LiftMultiRootProof c

def ZkBatchFoldProof.encode (e : Encoding α c) : Encoder α (ZkBatchFoldProof c) where
  emit x := .fields [
    (e.vec (e.vec (e.vec (e.vec (e.gold))))).emit x.row_evals,
    (e.digest).emit x.mask_commitment,
    (e.extension).emit x.mask_sum,
    (e.vec (e.array2 (e.extension))).emit x.rounds,
    (e.extension).emit x.mask_eval,
    (ZkProof.encode e).emit x.mask_opening,
    (e.vec (e.vec (e.extension))).emit x.openings,
    (LiftMultiRootProof.encode e).emit x.lift_proof]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      ZkBatchFoldProof.mk.injEq] using h

-- pcs::matrix_weighted::whir::batchfold::PlainBatchFoldProof
structure PlainBatchFoldProof (c : Carrier) where
  rounds : c.vec (c.array2 (c.extension))
  openings : c.vec (c.extension)
  shared_proof : SharedMultiRootProof c

def PlainBatchFoldProof.encode (e : Encoding α c) : Encoder α (PlainBatchFoldProof c) where
  emit x := .fields [
    (e.vec (e.array2 (e.extension))).emit x.rounds,
    (e.vec (e.extension)).emit x.openings,
    (SharedMultiRootProof.encode e).emit x.shared_proof]
  unique := by
    intro x y h
    cases x; cases y
    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,
      PlainBatchFoldProof.mk.injEq] using h

-- pcs::matrix_weighted::whir::MultiRootProof
inductive MultiRootProof (c : Carrier)
  | Plain (x : SharedMultiRootProof c)
  | Lifted (x : LiftMultiMatrixProof c)
  | DeferredPlain (x : DeferredPlainMultiMatrixProof c)
  | DeferredLifted (x : DeferredLiftMultiMatrixProof c)
  | DeferredPlainBlinded (x : DeferredPlainBlindedMultiMatrixProof c)
  | DeferredLiftedBlinded (x : DeferredLiftBlindedMultiMatrixProof c)
  | BatchFold (x : BatchFoldProof c)
  | ZkBatchFold (x : ZkBatchFoldProof c)
  | PlainBatchFold (x : PlainBatchFoldProof c)

def MultiRootProof.encode (e : Encoding α c) : Encoder α (MultiRootProof c) where
  emit
    | .Plain x => .variant 0 [(SharedMultiRootProof.encode e).emit x]
    | .Lifted x => .variant 1 [(LiftMultiMatrixProof.encode e).emit x]
    | .DeferredPlain x => .variant 2 [(DeferredPlainMultiMatrixProof.encode e).emit x]
    | .DeferredLifted x => .variant 3 [(DeferredLiftMultiMatrixProof.encode e).emit x]
    | .DeferredPlainBlinded x => .variant 4 [(DeferredPlainBlindedMultiMatrixProof.encode e).emit x]
    | .DeferredLiftedBlinded x => .variant 5 [(DeferredLiftBlindedMultiMatrixProof.encode e).emit x]
    | .BatchFold x => .variant 6 [(BatchFoldProof.encode e).emit x]
    | .ZkBatchFold x => .variant 7 [(ZkBatchFoldProof.encode e).emit x]
    | .PlainBatchFold x => .variant 8 [(PlainBatchFoldProof.encode e).emit x]
  unique := by
    intro x y h
    cases x <;> cases y <;>
      simp [Encoder.same] at h ⊢ <;> exact h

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
  role2_opening : MultiRootProof c

def VirtualDeferredBackendProof.encode (e : Encoding α c) : Encoder α (VirtualDeferredBackendProof c) where
  emit x := .fields [
    (e.vec (Commitment.encode e)).emit x.coefficients,
    (e.vec (e.vec (e.gold))).emit x.input_digit_evals,
    (BatchedCanonicalRelationProof.encode e).emit x.product,
    (VirtualMultProof.encode e).emit x.decomposition,
    (Extraction.encode e).emit x.extraction,
    (MultiRootProof.encode e).emit x.role2_opening]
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
  role0_opening : MultiRootProof c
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
    (MultiRootProof.encode e).emit x.role0_opening,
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
  role2_opening : MultiRootProof c

def BatchedVirtualFusedBackendProof.encode (e : Encoding α c) : Encoder α (BatchedVirtualFusedBackendProof c) where
  emit x := .fields [
    (e.vec (e.vec (Commitment.encode e))).emit x.coefficients_per_gate,
    (e.vec (e.vec (e.vec (e.gold)))).emit x.input_digit_evals_per_gate,
    (SharedKeyFoldedRelationProof.encode e).emit x.fused_product,
    (FusedBatchVirtualMultProof.encode e).emit x.fused_decomposition,
    (e.vec (Extraction.encode e)).emit x.extractions_per_gate,
    (MultiRootProof.encode e).emit x.role2_opening]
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
  role0_opening : MultiRootProof c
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
    (MultiRootProof.encode e).emit x.role0_opening,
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
  role0_opening : MultiRootProof c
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
    (MultiRootProof.encode e).emit x.role0_opening,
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
end FormalProof4FHE.HasteBoots.HayateRustSource.Proofs
