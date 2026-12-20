module
public import FormalProof4FHE.TFHE.PBSExpansionCheck
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Expansion
open Double Triple.Dormant
open Term
variable {n : ℕ} (bits : Fin (n+1) → Bool) (w : Twiddles) (d : ℕ)
variable (os : List Op) (o : Op)
local notation "T" => expr n (o::os) 0

variable (rows : RowLaws stock)
variable {p q k g m e : ℕ}
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun ps => Set.ofPred (Tilt.failure bits w d ps)
local notation "G" => List.toFinset (Chronology.graph n os)

local notation "D" => Cone.distinct n os

theorem cached (n : ℕ) (i : ℕ) :
    expr n (Cone.distinct n os) ((Cone.compress n os).index i) = expr n os i :=
  Cone.compressed _ _ commute n (fun j => congrArg Term.wireIn (Cone.reduce_mod j)) os i

theorem actual (n : ℕ) (i : ℕ) (hi : i < (Cone.distinct n os).length) :
    ∃ j < os.length, expr n (Cone.distinct n os) i = expr n os j := by
  induction os generalizing i with
  | nil => contradiction
  | cons a ps ih =>
    have hz := cached (a::ps) n 0
    rw [Cone.distinct,Cone.compress,Cone.includeGate] at hi ⊢
    rw [Cone.distinct,Cone.compress,Cone.includeGate] at hz
    cases hf : Cone.find (Cone.compress n ps).code (Cone.rename (Cone.compress n ps) a) with
    | some k =>
      rw [hf] at hi
      obtain ⟨j,hj,he⟩ := ih i hi
      exact ⟨j+1,Nat.succ_lt_succ hj,he⟩
    | none =>
      rw [hf] at hi hz
      cases i with
      | zero => exact ⟨0,Nat.zero_lt_succ _,hz⟩
      | succ i =>
        obtain ⟨j,hj,he⟩ := ih i (Nat.lt_of_succ_lt_succ hi)
        exact ⟨j+1,Nat.succ_lt_succ hj,he⟩

theorem reduce (hn : covers n k g os) : covers n k g D := by
  intro i hi
  obtain ⟨j,hj,he⟩ := actual os n i hi
  rw [he]
  exact hn j hj

theorem compressed {u : ℕ} (H : Hybrid.Budget d p q) (hc : FanIn.fits k e m)
    (hn : covers n k g os) (hg : g ≤ 5517) (h : costBound k g e p ≤ 1/2^u) :
    (P).real (F os) ≤ (D).length * (1/2^u) :=
  (measureReal_mono (Profile.compact bits w H.low os)).trans
    (check bits w d _ rows H hc (reduce os hn) hg h)
end Circuit.Expansion
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
