module
public import FormalProof4FHE.TFHE.PBSBalancedRank
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Balanced
open Double Triple.Dormant Fiber Exposure Expansion Expansion.Term
variable {n : ℕ} (bits : Fin (n+1) → Bool) (w : Twiddles) (d : ℕ)
variable (os : List Op) (o : Op)
local notation "T" => expr n (o::os) 0

variable (rows : RowLaws stock)
variable {p q k K g m e b r : ℕ}
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun ps => Set.ofPred (Tilt.failure bits w d ps)
local notation "U" => Cone.distinct n os

/-- Count all internal occurrences, including repeated subtrees. -/
def bounds (n g : ℕ) (os : List Op) :=
  ∀ i < os.length, (nodes (expr n os i)).length ≤ g

theorem bound_failureWith {c : ℝ} (H : Charge.Fee d c) (hc : fits g k K e m b r)
    (hn : bounds n g os) :
    (P).real (F os) ≤ os.length * (c + (K*(1/2^e) + Leaf.balance g)) := by
  induction os with
  | nil => simp [Rooted.base bits w d rows]
  | cons o ps ih =>
    have hs := ih (fun i hi => hn (i+1) (Nat.succ_lt_succ hi))
    have hx := rank bits w rows _ (shape n (o::ps) 0).1 hc (hn 0 (Nat.zero_lt_succ _))
    refine (Expansion.incrementWith bits w d ps o rows H hx).trans ?_
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_assoc]
    exact add_le_add hs le_rfl

theorem bound_failure (H : Hybrid.Budget d p q) (hc : fits g k K e m b r)
    (hn : bounds n g os) :
    (P).real (F os) ≤ os.length * (1/2^p + (K*(1/2^e) + Leaf.balance g)) :=
  bound_failureWith bits w d os rows (Charge.hybrid H) hc hn

theorem reduce (hn : bounds n g os) : bounds n g U := by
  intro i hi
  obtain ⟨j,hj,he⟩ := actual os n i hi
  rw [he]
  exact hn j hj

theorem check {u : ℕ} (H : Hybrid.Budget d p q) (hc : fits g k K e m b r)
    (hn : bounds n g os) (h : costBound K g e p ≤ 1/2^u) :
    (P).real (F os) ≤ (U).length * (1/2^u) := by
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  unfold costBound at hr
  push_cast at hr
  exact (measureReal_mono (Profile.compact bits w H.low os)).trans
    ((bound_failure bits w d _ rows H hc (reduce os hn)).trans
      (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)))

theorem shallow (n : ℕ) (hh : ∀ i, Layer.depth os i ≤ 12)
    (hg : 4095 ≤ g) : bounds n g os := by
  intro i _
  let v := expr n os i
  have h₁ := Expansion.size v
  have h₂ : Expansion.depth v ≤ 12 := (shape n os i).2.trans_le (hh i)
  have h₃ := h₁.trans (Nat.pow_le_pow_right (by decide) h₂)
  change (nodes v).length ≤ g
  norm_num at h₃
  omega
end Circuit.Balanced
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
