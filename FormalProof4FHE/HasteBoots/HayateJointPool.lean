module
public import FormalProof4FHE.HasteBoots.HayateJointBatchPrefix
public import FormalProof4FHE.HasteBoots.HayatePublic

@[expose] public section
/-! Projected candidates supply the base-field pool consumed by
the packed products, equality tests and lookup circuit. Repeated
addresses are interchangeable only after using the common agreement
set. Public key rows need no assumption on the witness columns. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open HayateGoldSix (K)
open HayateSparse (Trace)
open HayateBundles (Tuple)
open HayateReadOpening (Entry)
open HayateCubic (Pool)
open HayateChecks (Log Safe)
open HayateScript (Script Runs)
open HayateRouting (native)
open HayateBase (up phi)
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

namespace Circuit

open WhirParameters
open Joint.Batch (tuple coefficient)
open WhirBooleanRows (encode)

variable {i : Fin 6} {a : Setup} {r : ℕ}

def pool (a : Setup) (i : Fin 6) (y : Word i r) : Pool (Tuple r) where
  list := (Batch.book a i y).image tuple
  bound := card_image_le.trans ((Batch.book_bound _ _ _).trans (by decide))

theorem fixed_encoding (d : ℕ) (x : ℕ → K) (ok : ∀ j, phi (x j) = x j) :
    ∀ j, phi (encode d x j) = encode d x j := by
  induction d generalizing x with
  | zero => exact ok
  | succ d ih =>
    intro j
    simp only [WhirBooleanRows.encode,WhirBooleanRows.join,Pi.sub_apply]
    split
    · exact ih x ok j
    · rw [map_sub,ih x ok,ih _ (fun _ => ok _)]

theorem native_tuple (u : Matrix i r) : HayateRouting.native (stage i).K.log2 (tuple u) := by
  intro j l
  apply HayateBase.cast_read
  apply WhirEtaBase.fixed_decode
  intro k
  by_cases lt : k < 2^(stage i).K.log2
  · have coeff := WhirAuxLinear.coeff
      (WhirCosetEvaluation.coeffs (stage i).K.log2 (Batch.row u j)) ⟨k,lt⟩
    rw [show (tuple u j).coeff k = encode (stage i).K.log2 (Batch.row u j) k from coeff]
    apply fixed_encoding
    intro h
    unfold Batch.row
    split
    · exact HayateBase.base_fixed _
    · exact map_zero _
  · have small := (HayateCandidates.degree (stage i).K.log2 (Batch.row u j)).trans_le
      (Nat.le_of_not_gt lt)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := tuple u j) small,map_zero]

theorem native_pool {y : Word i r} {u : Tuple r} (mem : u ∈ (pool a i y).list) :
    HayateRouting.native (stage i).K.log2 u := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp mem
  exact native_tuple v

theorem book_subset (a : Setup) (i : Fin 6) (y : Word i r) :
    Batch.book a i y ⊆ candidatesAt liveRoots a i y := by
  unfold Batch.book
  dsimp only
  split
  · exact Subset.rfl
  · exact empty_subset _

def pinned (a : Setup) (i : Fin 6) (y : Word i r) (pub : HayateAffine.Public r) :=
  ∀ j x, pub j = some x → ∀ k, y k j = baseCode liveRoots a i k (fun l => x l.val)

theorem public_rows {y : Word i r} {u : Tuple r} {pub : HayateAffine.Public r}
    (good : Good liveRoots a) (key : pinned a i y pub) (mem : u ∈ (pool a i y).list) :
    HayateAffine.agrees (stage i).K.log2 u pub := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp mem
  intro j x fixed l
  have eq := known_row good (book_subset a i y hv) j _ (key j x fixed)
  let k : Input i := ⟨l.val,l.isLt.trans_eq (all_samples i).1⟩
  change HayateBase.read (HayateCandidates.row _ (tuple v j) k.val) = x k.val
  rw [coefficient,includeBase,HayateBase.read_cast]
  exact congrFun eq k

theorem aliases {y : Word i r} {u : Tuple r} (good : Good liveRoots a)
    (mem : u ∈ (pool a i y).list) {j k : Fin r} (same : ∀ l, y l j = y l k) :
    u j = u k := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp mem
  have small : (stage i).w < Fintype.card Goldilocks := by
    rw [goldilocks_card]
    exact lt_of_le_of_lt (params i).2.2.2.1 (by decide +kernel)
  have eq : (fun l => v l j) = fun l => v l k := by
    refine list_distance (C := baseCode liveRoots a i) (good i).2 small _ (subset_univ _)
      (mem_filter.mp (book_subset a i y hv)).2 ?_
    intro l hl
    have h : encoded liveRoots a i v l = y l :=
      ((@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hl).2
    exact (congrFun h j).trans ((same l).trans (congrFun h k).symm)
  have rows : Batch.row v j = Batch.row v k := by
    funext l
    unfold Batch.row
    split
    · exact congrArg up (congrFun eq _)
    · rfl
  exact congrArg (HayateCandidates.polynomial _) rows

end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
