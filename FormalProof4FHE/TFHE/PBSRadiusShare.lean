module
public import FormalProof4FHE.TFHE.PBSRadiusDecode
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Radius
open Double Triple.Dormant Coupled

set_option exponentiation.threshold 1024
variable {n : ℕ} {d c : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

open Cone
variable (v : Batch (n+1))

theorem accurate_eq (os : List Op) (i : ℕ) :
    accurate d bits t v (Cone.distinct n os) ((compress n os).index i) ↔
      accurate d bits t v os i := by
  have hc : ∀ a b, Gate.nand.truth a b = Gate.nand.truth b a :=
    fun a b => by simp [Gate.truth,Bool.and_comm]
  have hh : ∀ j, Shared.Circuit.source bits (j%(n+1)) = Shared.Circuit.source bits j :=
    fun j => congrArg bits (Cone.reduce_mod j)
  have hf : ∀ j, Circuit.inputs bits v.1 v.2.1 (j%(n+1)) = Circuit.inputs bits v.1 v.2.1 j := by
    intro j
    simp only [Circuit.inputs,Shared.Circuit.source,Cone.reduce_mod]
  have hl := compressed _ _ hc n hh os i
  have hm := compressed _ _ (Layer.commute (withRing (secret v.1) v.2.2.1)
    v.2.2.2.1 t v.2.2.2.2) n hf os i
  simp only [eval_logic] at hl
  simp only [eval_wires (secret v.1) t (Circuit.inputs bits v.1 v.2.1) v.2.2] at hm
  rw [accurate,accurate,hl,hm]


theorem lookup_lt (os : List Op) (o : Op) (i : ℕ) (h : Cone.find os o = some i) :
    i < os.length := by
  induction os generalizing i o with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨a,b⟩ := o
    cases a with
    | zero => contradiction
    | succ a =>
      cases b with
      | zero => contradiction
      | succ b =>
        rw [Cone.find] at h
        split at h
        · cases h; simp
        obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
        exact Nat.succ_lt_succ (ih (a,b) j hj)

theorem index_lt (n : ℕ) (os : List Op) (i : ℕ) (hi : i < os.length) :
    (compress n os).index i < (Cone.distinct n os).length := by
  rw [Cone.distinct]
  induction os generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons o os ih =>
    rw [compress,includeGate]
    split
    next j hj =>
      cases i with
      | zero => exact lookup_lt _ _ j hj
      | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)
    next =>
      cases i with
      | zero => exact Nat.zero_lt_succ _
      | succ i => exact Nat.succ_lt_succ (ih i (Nat.lt_of_succ_lt_succ hi))

theorem compact (os : List Op) (hv : outputFailure bits t os v) :
    outputFailure bits t (Cone.distinct n os) v := by
  obtain ⟨i,hi,hn⟩ := hv
  refine ⟨_,index_lt n os i hi,fun hg => hn ?_⟩
  exact (word_iff _ _ _).mpr ((accurate_eq (d := 55) bits t v os i).mp ((word_iff _ _ _).mp hg))

theorem share55 (os : List Op) (hc : Radius.accepts n (Cone.distinct n os)) :
    (stockLaw rows (n+1)).real (Set.ofPred (outputFailure bits t os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  (measureReal_mono fun v hv => compact bits t v os hv).trans (output55 bits rows t _ hc)

theorem fan55 (b : Fin 1 → Bool) (l k : ℕ) (hl : l < 11) :
    (stockLaw rows 1).real (Set.ofPred (outputFailure b t (Cone.fan l k))) ≤ 1/2^40 := by
  have h1 : (stockLaw rows 1).real (Set.ofPred (outputFailure b t (Cone.fan l k))) ≤
      (stockLaw rows 1).real (Set.ofPred (missed b t 55 · (Cone.distinct 0 (Cone.fan l k)))) :=
    measureReal_mono fun v hv => output_missed b t _ v (compact b t v (Cone.fan l k) hv)
  refine h1.trans ?_
  rw [Cone.distinct,(cache_fan l k).1]
  exact eleven b rows t _ (Slide.linked_check 0 _ (Fiber.self_linked (l+1)))
    (by rw [chain,List.length_replicate];exact hl)

end Circuit.Radius
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
