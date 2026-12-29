module
public import FormalProof4FHE.HasteBoots.HayateRustHashOrder
public import FormalProof4FHE.HasteBoots.HayateRustReservedLabels

@[expose] public section
/-!
# Identify every first hash update and the callers of the fixed serializers
-/
namespace FormalProof4FHE.HasteBoots.HayateRustHeaderSites

open HayateRustFlow hiding update
open HayateRustCalls HayateRustSource
open HayateRustReservedLabels (letters occurs)
open HayateRustHashReceivers (update)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i l : Nat}
/-- All sites that can start a hash, including both bincode paths. -/
def Writer (i l : Nat) : Prop :=
  i = stackDigest.id ∧ l = 3 ∨ i = slotDigests.id ∧ l = 2 ∨
  i = proofOfWork.id ∧ l = 3 ∨ i = internalNode.id ∧ l = 2 ∨
  i = matrixDigest.id ∨ i = profileHash.id ∨ i = plainDigest.id ∨
  i = liftDigest.id ∨ i = extensionFixed.id ∨ i = helper104.id ∨
  i = helper97.id ∨ i = helper106.id ∨ i = helper112.id ∨
  i = helper116.id ∨ i = helper117.id

instance (i l : Nat) : Decidable (Writer i l) := by unfold Writer; infer_instance

/-- The callers of the parameter, leaf and root encoders. -/
def origin (i l j : Nat) : Bool :=
  if j = plainDigest.id then i == plainContext.id && l == 1 else
  if j = liftDigest.id then i == liftContext.id && l == 1 else
  if j = extensionFixed.id then i == extensionHash.id && l == 1 else
  if j = helper97.id then i == helper83.id && l == 1 || i == tableBlock.id && l == 3 else
  if j = helper106.id then i == helper92.id && l == 1 || i == helper114.id && l == 1 else
  if j = helper112.id then i == helper104.id && l == 2 else
  if j = helper116.id then i == helper111.id && l == 1 else
  if j = helper117.id then i == helper113.id && l == 1 else
  if j = helper113.id then i == helper105.id && l == 1 else
  if j = helper114.id then i == helper105.id && l == 2 else
  true
def check (i l : Nat) :=
  match ((library i).sites l).target with
  | .body j => origin i l j
  | .foreign name =>
    if name = update ∧ HayateRustHashOrder.first i l = true
    then decide (Writer i l) else true

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 70000 in
private theorem all : (List.range 183).all (fun i =>
    (letters (library i).plan).all (check i)) = true := by decide +kernel

theorem checked {D : Type} {es : List (Event D)} {e : Event D} (top : i < 183)
    (order : Follows (library i).plan es) (used : e ∈ es) : check i e.letter = true :=
  List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_range.mpr top)) _ (occurs order _ used)

theorem writer (ok : check i l = true) (fn : ((library i).sites l).target = .foreign update)
    (first : HayateRustHashOrder.first i l = true) : Writer i l := by
  simpa only [check,fn,first,and_self,ite_true,decide_eq_true_eq] using ok
theorem plainDigestFrom (ok : check i l = true)
    (fn : ((library i).sites l).target = .body plainDigest.id) :
    i = plainContext.id ∧ l = 1 := by
  rw [check,fn] at ok
  change (i == plainContext.id && l == 1) = true at ok
  simpa only [Bool.and_eq_true_iff,beq_iff_eq] using ok

theorem liftDigestFrom (ok : check i l = true)
    (fn : ((library i).sites l).target = .body liftDigest.id) :
    i = liftContext.id ∧ l = 1 := by
  rw [check,fn] at ok
  change (i == liftContext.id && l == 1) = true at ok
  simpa only [Bool.and_eq_true_iff,beq_iff_eq] using ok

theorem extensionFixedFrom (ok : check i l = true)
    (fn : ((library i).sites l).target = .body extensionFixed.id) :
    i = extensionHash.id ∧ l = 1 := by
  rw [check,fn] at ok
  change (i == extensionHash.id && l == 1) = true at ok
  simpa only [Bool.and_eq_true_iff,beq_iff_eq] using ok

theorem helper97From (ok : check i l = true)
    (fn : ((library i).sites l).target = .body helper97.id) :
    i = helper83.id ∧ l = 1 ∨ i = tableBlock.id ∧ l = 3 := by
  rw [check,fn] at ok
  change (i == helper83.id && l == 1 || i == tableBlock.id && l == 3) = true at ok
  simpa only [Bool.or_eq_true,Bool.and_eq_true_iff,beq_iff_eq] using ok

theorem helper106From (ok : check i l = true)
    (fn : ((library i).sites l).target = .body helper106.id) :
    i = helper92.id ∧ l = 1 ∨ i = helper114.id ∧ l = 1 := by
  rw [check,fn] at ok
  change (i == helper92.id && l == 1 || i == helper114.id && l == 1) = true at ok
  simpa only [Bool.or_eq_true,Bool.and_eq_true_iff,beq_iff_eq] using ok

theorem helper112From (ok : check i l = true)
    (fn : ((library i).sites l).target = .body helper112.id) :
    i = helper104.id ∧ l = 2 := by
  rw [check,fn] at ok
  change (i == helper104.id && l == 2) = true at ok
  simpa only [Bool.and_eq_true_iff,beq_iff_eq] using ok

theorem helper116From (ok : check i l = true)
    (fn : ((library i).sites l).target = .body helper116.id) :
    i = helper111.id ∧ l = 1 := by
  rw [check,fn] at ok
  change (i == helper111.id && l == 1) = true at ok
  simpa only [Bool.and_eq_true_iff,beq_iff_eq] using ok

theorem helper117From (ok : check i l = true)
    (fn : ((library i).sites l).target = .body helper117.id) :
    i = helper113.id ∧ l = 1 := by
  rw [check,fn] at ok
  change (i == helper113.id && l == 1) = true at ok
  simpa only [Bool.and_eq_true_iff,beq_iff_eq] using ok

theorem helper113From (ok : check i l = true)
    (fn : ((library i).sites l).target = .body helper113.id) :
    i = helper105.id ∧ l = 1 := by
  rw [check,fn] at ok
  change (i == helper105.id && l == 1) = true at ok
  simpa only [Bool.and_eq_true_iff,beq_iff_eq] using ok

theorem helper114From (ok : check i l = true)
    (fn : ((library i).sites l).target = .body helper114.id) :
    i = helper105.id ∧ l = 2 := by
  rw [check,fn] at ok
  change (i == helper105.id && l == 2) = true at ok
  simpa only [Bool.and_eq_true_iff,beq_iff_eq] using ok
end
end FormalProof4FHE.HasteBoots.HayateRustHeaderSites
