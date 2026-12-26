module
public import FormalProof4FHE.TFHE.PBSRoutePin
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Route
open Double Triple.Dormant Fiber Slide Coupled

set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def wireCost (n : ℕ) : List Op → ℕ → ℕ
  | [],_ => 0
  | p::os,0 => seek n (os.length+1) os p
  | _::os,i+1 => wireCost n os i

def missing (os : List Op) (i : ℕ) (v : Batch (n+1)) :=
  ¬ pin (secret v.1) t (Circuit.inputs bits v.1 v.2.1) v.2.2 os i

theorem wire_bound (os : List Op) (i : ℕ)
    (hn : os.length ≤ 847) (hc : wireCost n os i < 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (missing bits t os i)) ≤ (wireCost n os i : ℝ)/2^50 := by
  induction os generalizing i with
  | nil =>
    have he : Set.ofPred (missing bits t [] i) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => h trivial
    simp [he,wireCost]
  | cons p os ih =>
    rw [List.length_cons] at hn
    cases i with
    | zero => exact seek_bound bits rows t _ os p (by omega) hc
    | succ i => exact ih i (by omega) hc

def headCost (n : ℕ) (os : List Op) (o : Op) :=
  if o.2 = 0 ∧ os ≠ [] then 1 else seek n (os.length+1) os o

def newLoss (os : List Op) (o : Op) (v : Batch (n+1)) :=
  ¬ missing bits t os o.2 v ∧ stuck bits t os o v

theorem head_bound (os : List Op) (o : Op)
    (hn : os.length ≤ 846) (hc : headCost n os o < 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (newLoss bits t os o)) ≤ (headCost n os o : ℝ)/2^50 := by
  rw [headCost] at hc ⊢
  split
  next hh =>
    rcases os with _|⟨p,os⟩
    · exact False.elim (hh.2 rfl)
    rw [Nat.cast_one]
    refine (measureReal_mono ?_).trans (Fiber.step_bound bits rows t os p o (.inr hh.1) hn)
    intro v hv
    obtain ⟨hp,ht⟩ := hv
    rw [hh.1] at hp
    exact ⟨not_not.mp hp,ht⟩
  next hh =>
    simp only [hh,↓reduceIte] at hc
    refine (measureReal_mono ?_).trans (seek_bound bits rows t _ os o hn hc)
    exact fun _ h => h.2

def pairCost (n : ℕ) (os : List Op) (o : Op) :=
  wireCost n os o.2 + if o.1 = o.2 then 0 else wireCost n os o.1

def either (os : List Op) (o : Op) (v : Batch (n+1)) :=
  missing bits t os o.2 v ∨ missing bits t os o.1 v

theorem pair_bound (os : List Op) (o : Op)
    (hn : os.length ≤ 847) (hc : pairCost n os o < 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (either bits t os o)) ≤ (pairCost n os o : ℝ)/2^50 := by
  rw [pairCost] at hc ⊢
  have hr := wire_bound bits rows t os o.2 hn (by omega)
  split
  next he =>
    rw [Nat.add_zero (wireCost n os o.2)]
    refine (measureReal_mono ?_).trans hr
    exact fun _ hv => hv.elim id fun h => he ▸ h
  next he =>
    simp only [he,↓reduceIte] at hc
    rw [Nat.cast_add,add_div]
    exact (measureReal_union_le _ _).trans
      (add_le_add hr (wire_bound bits rows t os o.1 hn (by omega)))

end Circuit.Route
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
