module
public import FormalProof4FHE.HasteBoots.HayateStatementReader

@[expose] public section
/-!
# What the two public frame comparisons certify

A successful comparison fixes the public key, the stride, both outputs
and exactly the operands specified by each layout. For direct v16 the
early header is independent of all bytes of the borrow trailer.
-/
namespace FormalProof4FHE.HasteBoots.HayateStatementMatch

open NativeRootMessage (Digest)
open HayateLocations (Version)
open HayateSetupBytes (Roots)
open HayateStatementWords (Key inputs Matches sent)
open HayateStatementReader (mainHeader keyHeader)
open HayateParentBytes (Primary Secondary)
open HayatePublicClaim (normal pair recorded validated)
open HayateCircuit (Claim)
open HayateNativeReader (header)
open HayateDelayedSupply (visible)
open HayateDelayed (rotation switching)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

variable {v : Version} {k : ℕ} (key : Key) (x : Primary v k) (c : Claim k)

theorem operands (ok : validated x) (agree : recorded key x = normal v c) (i : Fin k) :
    sent v (x.2.2.1 i).1 (c.statement.inputs i) := by
  have h : inputs v (x.2.2.1 i).1 = pair v (c.statement.inputs i) :=
    congrArg (fun t : Claim k => t.statement.inputs i) agree
  cases v
  · exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  exact ⟨congrArg Prod.fst h,ok.2 i⟩

theorem exact_match (ok : validated x) :
    recorded key x = normal v c ↔ Matches v key x.2.2.1 x.2.2.2.2.2.2 c := by
  refine ⟨fun agree => ?_,HayatePublicClaim.sent key x c⟩
  refine ⟨congrArg (fun t : Claim k => t.statement.stride) agree.symm,
    congrArg (fun t : Claim k => t.statement.key) agree.symm,fun i => ?_⟩
  exact ⟨operands key x c ok agree i,
    congrArg (fun t : Claim k => t.handoff i) agree,
    congrArg (fun t : Claim k => t.outputs i) agree⟩

theorem main_early (a : Primary .fused 1) (d d' : Roots 2) (u u' : Digest) :
    visible rotation (header (HayateGeometryPlans.rotation .fused 1 (by decide)
      (mainHeader a d u).header)) =
    visible rotation (header (HayateGeometryPlans.rotation .fused 1 (by decide)
      (mainHeader a d' u').header)) := by
  exact HayateJointOrder.hidden rotation
    (HayatePublicLayout.shape
      (HayateGeometryPlans.rotation .fused 1 (by decide) (mainHeader a d u).header).layout)
    (HayateParentRoots.mainRoots a d') (by decide) (HayateParentRoots.early_main a d d')

theorem key_early (a : Secondary .fused 1) (d d' : Roots 12) (u u' : Digest) :
    visible switching (header (HayateGeometryPlans.switching 1 (by decide)
      (keyHeader a d u).header)) =
    visible switching (header (HayateGeometryPlans.switching 1 (by decide)
      (keyHeader a d' u').header)) := by
  exact HayateJointOrder.hidden switching
    (HayatePublicLayout.shape
      (HayateGeometryPlans.switching 1 (by decide) (keyHeader a d u).header).layout)
    (HayateParentRoots.keyRoots a d') (by decide) (HayateParentRoots.early_key a d d')

end
end FormalProof4FHE.HasteBoots.HayateStatementMatch
